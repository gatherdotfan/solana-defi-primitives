"""Executable model of DESIGN-V2.md, written while the design was made (refund is its own action). One process, stdlib only.
prog(state,call,env)=the program exactly as written. The checker keeps its own history (ghost)
and derives permission and exact money from that history only.
ENVIRONMENT = (rent level, mask of wallets with a broken USDC account, U frozen). A failed call
changes nothing, so the environment is not stored: every call is tried in every state under every
environment (= environment may change arbitrarily between any two steps)."""
import time,resource,collections,itertools
A,B,T,X=0,1,2,3
OPEN,ACTIVE,REPAID,DEFAULTED,CANCELLED=1,2,3,4,5
BOR,LEN=0,1; KS,KU=0,1                       # kind 0 = SOL borrowed, 1 = USDC borrowed (as in the text)
RENT=[(2,3,1),(4,5,2),(9,10,4)]              # (L,U,empty wallet) minimum at three rent levels
AMTS=[(2,5,4,1),(150,40,160,0),(0,0,0,1),(100,1,1,1)]
TERMS=[(s,k)+a for s in(0,1) for k in(0,1) for a in AMTS]
class Fail(Exception): pass
class Bug(Exception): pass
D=collections.namedtuple('D','ph ti dl end bo le so up')
S=collections.namedtuple('S','t L D Ul Ua ws wu g ns nu nr')     # Ul=0: U does not exist
# ghost: m0 rent min at create, maker, term, taker, tacc, outcome, tend, payer, L0,U0,madeU,sL,sU,rU(SOL put in by re-creating U), paidS, paidU, ucol(USDC collected by payouts)
G=collections.namedtuple('G','m0 mk ti tk ta out te py L0 U0 madeU sL sU rU pS pU byM')
BUG=None
def fee(P): return P//100 if BUG=='fee_floor' else P//100+(1 if P%100 else 0)
def add(v,i,x): v=list(v); v[i]+=x; return tuple(v)
def need(c):
    if not c: raise Fail()
def prog(s,c,env):
    m,ata,Uf=env; RL,RU,_=RENT[m]; op=c[0]; d=s.D
    L,Ul,Ua,ws,wu=s.L,s.Ul,s.Ua,s.ws,s.wu
    bad=lambda w: ata>>w&1
    if op=='create':
        _,mk,ti,derived=c; side,kind,P,C,R,TT=TERMS[ti]
        need(derived or BUG=='create_no_compare')
        need(d is None or (BUG=='create_over_cancelled' and d.ph==CANCELLED))
        if Ul==0: ws=add(ws,mk,-RU); Ul=RU; Ua=0            # app: CreateIdempotent in the same tx
        top=max(0,RL-L)
        if BUG=='topup_ignores_prefund_side' and L>0: top=0
        ws=add(ws,mk,-top); L+=top
        issol=(side==BOR)==(kind==KU); amt=C if side==BOR else P+fee(P)
        if BUG=='prefund_counts_as_side' and issol:          # "in full" ignored
            pre=max(0,s.L-RL); ws=add(ws,mk,-max(0,amt-pre)); L+=max(0,amt-pre)
        elif issol: ws=add(ws,mk,-amt); L+=amt
        else: need(not Uf); wu=add(wu,mk,-amt); Ua+=amt
        return s._replace(L=L,Ul=Ul,Ua=Ua,ws=ws,wu=wu,D=D(OPEN,ti,0,0,mk,mk,amt if issol else 0,0))
    need(d is not None)
    ph,ti,dl,end,bo,le,so,up=d; side,kind,P,C,R,TT=TERMS[ti]
    mk=bo if side==BOR else le
    if op=='cancel':
        need(c[1]==mk); need(ph==OPEN or (BUG=='cancel_after_end' and ph>=REPAID))
        return s._replace(D=d._replace(ph=CANCELLED,end=s.t))
    if op=='accept':
        _,tk,cti=c; need(ph==OPEN or (BUG=='accept_cancelled' and ph==CANCELLED)); need(cti==ti)
        if BUG=='pay_before_writing_taker': rcv=bo
        if side==BOR: le=tk
        else: bo=tk
        if BUG!='pay_before_writing_taker': rcv=bo
        F=fee(P); issol=(side==LEN)==(kind==KU); amt=C if side==LEN else P+F
        if issol: ws=add(ws,tk,-amt); L+=amt
        else: need(not Uf); wu=add(wu,tk,-amt); Ua+=amt
        if kind==KS: need(L>=P+F); L-=P+F; ws=add(add(ws,rcv,P),T,F)
        else: need(not Uf and not bad(rcv) and not bad(T) and Ua>=P+F); Ua-=P+F; wu=add(add(wu,rcv,P),T,F)
        so=C if kind==KU else (so if BUG=='accept_keeps_sol_owed' else 0)
        return s._replace(L=L,Ua=Ua,ws=ws,wu=wu,D=D(ACTIVE,ti,s.t+TT,0,bo,le,so,up))
    if op=='repay':
        _,py,cti,cbo=c; need(ph==ACTIVE or (BUG=='repay_after_default' and ph==DEFAULTED))
        need(cti==ti or BUG=='repay_no_terms'); need(cbo==bo or BUG=='repay_no_borrower')
        if BUG=='repay_refuses_late': need(s.t<dl)
        nd=d._replace(ph=REPAID,end=dl if BUG=='ended_at_deadline' else s.t)
        if kind==KS: return s._replace(L=L+R,ws=add(ws,py,-R),D=nd._replace(so=R))
        if BUG=='repay_clears_sol_owed': nd=nd._replace(so=0)
        need(not Uf); return s._replace(Ua=Ua+R,wu=add(wu,py,-R),D=nd)
    if op=='claim':
        need(ph==ACTIVE and c[1]==le and s.t>=dl)
        return s._replace(D=d._replace(ph=DEFAULTED,end=s.t))
    if op=='pay':
        coin=c[1]; need(ph>=REPAID or (BUG=='pay_open' and ph==OPEN))
        prin='U' if kind==KU else 'S'; rcv=le if coin==prin else bo
        if ph==DEFAULTED and not (BUG=='late_usdc_unswapped' and up): rcv=bo if coin==prin else le
        if BUG=='cancel_swaps_roles' and ph==CANCELLED and coin=='U' and side==BOR: rcv=T
        if coin=='U':
            if BUG=='repeat_refused': need(not up)
            need(Ul>0)
            if Ua>0: need(not Uf and not bad(rcv)); wu=add(wu,rcv,Ua)
            elif BUG=='zero_needs_ata': need(not bad(rcv))
            if BUG=='u_rent_kept': ws=add(ws,rcv,Ul)
            else: L+=Ul
            Ul=0; Ua=0; up=0 if BUG=='usdc_paid_unset' else 1
        else:
            amt=so
            if BUG=='sol_from_balance': amt=max(0,L-RL)
            need(L>=amt); L-=amt; ws=add(ws,rcv,amt)
            if BUG!='sol_owed_not_cleared': so=0
        if BUG=='refund_in_payout' and so==0 and up: x=max(0,L-RL); L-=x; ws=add(ws,mk,x)
        return s._replace(L=L,Ul=Ul,Ua=Ua,ws=ws,wu=wu,D=d._replace(so=so,up=up))
    if op=='refund':
        need(ph>=REPAID or BUG=='refund_open'); need(so==0 or BUG=='refund_ignores_sol_owed')
        need(up or BUG in('refund_ignores_usdc','refund_open'))
        mn=0 if BUG=='refund_takes_all' else RENT[0][0] if BUG=='refund_old_minimum' else RL
        if BUG=='refund_checked_sub': need(L>=mn)
        x=max(0,L-mn)
        return s._replace(L=L-x,ws=add(ws,le if BUG=='refund_to_lender' else mk,x))
    raise AssertionError(op)
# ------------------------------------------------ runtime rule (SIMD-0392 text)
def rt392(pre,post,mn,same=True): return post==0 or post>=(min(mn,pre) if pre>0 and same else mn)
def refused(s,n,env,poor):
    """who makes the runtime refuse this tx: L, or a wallet that had 0 SOL"""
    RL,RU,W=RENT[env[0]]; r=[]
    if not rt392(s.L,n.L,RL,s.D is not None): r.append('L')
    for w in (A,B,T):
        x=n.ws[w]-s.ws[w]
        if poor>>w&1 and 0<x<W: r.append(w)
    return r
# ------------------------------------------------ checker
def ck(c,m,*a):
    if not c: raise Bug(m+' '+repr(a))
def cfee(P): return -(-P//100)
def roles(g):
    if g.tk is None: return g.mk,g.mk
    return (g.mk,g.tk) if TERMS[g.ti][0]==BOR else (g.tk,g.mk)
def rcvs(g):
    bo,le=roles(g); k=TERMS[g.ti][1]
    if g.out=='cancel': return g.mk,g.mk
    if g.out=='repaid': return (bo,le) if k==KU else (le,bo)       # (SOL receiver, USDC receiver)
    return (le,bo) if k==KU else (bo,le)
def allowed(s,c,env):
    m,ata,Uf=env; g=s.g; op=c[0]
    if op=='create': return g is None and c[3] and not(Uf and (TERMS[c[2]][0]==BOR)!=(TERMS[c[2]][1]==KU))
    if g is None: return False
    side,kind,P,C,R,TT=TERMS[g.ti]; bo,le=roles(g)
    if op=='cancel': return c[1]==g.mk and g.tk is None and g.out is None
    if op=='accept':
        if g.out or g.tk is not None or c[2]!=g.ti: return False
        b=g.mk if side==BOR else c[1]
        return not(Uf or ata>>b&1 or ata>>T&1) if kind==KU else not(Uf and side==LEN)
    if op=='repay': return g.tk is not None and g.out is None and c[2:]==(g.ti,bo) and not(kind==KU and Uf)
    if op=='claim': return g.tk is not None and g.out is None and c[1]==le and s.t>=g.ta+TT
    if not g.out: return False
    if op=='refund': return done(g)
    if c[1]=='S': return True
    return s.Ul>0 and (s.Ua==0 or not(Uf or ata>>rcvs(g)[1]&1))
def owed(g):
    side,kind,P,C,R,TT=TERMS[g.ti]; F=cfee(P)
    if g.tk is None: a=C if side==BOR else P+F; r=(a,0) if (side==BOR)==(kind==KU) else (0,a)
    else:
        q=R if g.out=='repaid' else 0; r=(C,q) if kind==KU else (q,C)
    return (0 if g.pS else r[0]),(0 if g.pU else r[1])
def ghost(s,c,n,env):
    g=s.g; op=c[0]
    if op=='create': return G(RENT[env[0]][0],c[1],c[2],None,None,None,None,None,s.L,s.Ua,s.Ul or RENT[env[0]][1],0,0,0,0,0,int(s.Ul==0))
    if op=='cancel': return g._replace(out='cancel',te=s.t)
    if op=='accept': return g._replace(tk=c[1],ta=s.t)
    if op=='repay': return g._replace(out='repaid',te=s.t,py=c[1])
    if op=='claim': return g._replace(out='default',te=s.t)
    if op=='refund': return g
    return g._replace(pS=1) if c[1]=='S' else g._replace(pU=1)
def expected(s):
    """exact SOL/USDC change of every wallet since create, from terms+history+what is still inside"""
    g=s.g; side,kind,P,C,R,TT=TERMS[g.ti]; bo,le=roles(g); F=cfee(P); mk=g.mk
    sol=[0]*4; usd=[0]*4; p,q=(usd,sol) if kind==KU else (sol,usd)
    if side==BOR: q[mk]-=C
    else: p[mk]-=P+F
    if g.tk is not None:
        if side==BOR: p[g.tk]-=P+F
        else: q[g.tk]-=C
        p[bo]+=P; p[T]+=F
    if g.out=='repaid': p[g.py]-=R
    o=owed(g._replace(pS=0,pU=0)); rs,ru=rcvs(g) if g.out else (0,0)
    if g.pS: sol[rs]+=o[0]
    if g.pU: usd[ru]+=g.U0+g.sU+o[1]-s.Ua                    # late USDC still in U is not paid yet
    # maker: paid top-up (+U if it made it); gets what left L beyond debts = all SOL ever in minus still in
    top=max(0,g.m0-g.L0); sol[mk]-=top
    if g.byM: sol[mk]-=g.madeU
    so,_=owed(g); inside=s.L+s.Ul-so
    sol[mk]+=g.L0+top+g.madeU+g.sL+g.rU-inside
    sol[X]-=g.sL+g.rU; usd[X]-=g.sU
    return sol,usd
def done(g): return bool(g.out and g.pU and owed(g)[0]==0)      # nothing owed in SOL counts as paid
STAT=collections.Counter()
def check(s,c,n,env):
    op=c[0]; g=n.g; m=env[0]; RL,RU,W=RENT[m]
    ck(sum(s.ws)+s.L+s.Ul==sum(n.ws)+n.L+n.Ul and sum(s.wu)+s.Ua==sum(n.wu)+n.Ua,'conservation',c)
    dS=[b-a for a,b in zip(s.ws,n.ws)]; dU=[b-a for a,b in zip(s.wu,n.wu)]; who=c[1] if op not in('pay','refund') else None
    for w in range(4): ck(w==who or (dS[w]>=0 and dU[w]>=0),'rule3 wallet lost money without signing',c,w)
    if op in('create','repay') or op=='accept' and c[1] not in(roles(g)[0],T):      # the signer pays exactly what the call names
        sd,k,P,C,R,TT=TERMS[g.ti]; F=cfee(P); mine={'create':sd,'accept':1-sd}.get(op)
        am=R if op=='repay' else C if mine==BOR else P+F
        sol=(k==KS) if op=='repay' else (mine==BOR)==(k==KU)
        dep=(max(0,RL-s.L)+(RU if s.Ul==0 else 0)) if op=='create' else 0
        ck((-dS[who],-dU[who])==(am*sol+dep,am*(not sol)),'signer paid a different amount',c,dS,dU)
    if op in('cancel','claim'): ck(not any(dS+dU) and (s.L,s.Ua,s.Ul)==(n.L,n.Ua,n.Ul),'decision moved money',c)
    if op in('pay','refund') and s.D:
        ck((s.D.ph,s.D.ti,s.D.dl,s.D.end,s.D.bo,s.D.le)==(n.D.ph,n.D.ti,n.D.dl,n.D.end,n.D.bo,n.D.le),'payout changed the receipt',c)
        rs,ru=rcvs(g)
        if op=='refund':
            ck(n.L==min(RL,s.L) and (n.D,n.Ul,n.Ua)==(s.D,s.Ul,s.Ua),'refund must leave min(balance, present minimum) and change nothing else',c,n.L,RL)
            for w in range(4): ck(dU[w]==0 and (dS[w]==0 or w==g.mk),'refund to a wrong wallet',c)
        else:
            ck(n.L==s.L+(s.Ul if c[1]=='U' else -owed(s.g)[0]),'payout touched the deposit',c)
            for w in range(4): ck(dU[w]==0 or (w==ru and c[1]=='U'),'USDC to a wrong wallet',c); ck(dS[w]==0 or (w==rs and c[1]=='S'),'SOL to a wrong wallet',c)
def check_state(s):
    g=s.g
    if g is None: ck(s.D is None,'state without create'); return
    d=s.D; so,uo=owed(g); bo,le=roles(g)
    if not done(g): ck(s.L>=so+g.m0,'rule1 SOL < owed + minimum at create',s)
    else: ck(s.L>=RENT[0][0],'rule1 receipt below every rent minimum',s)
    ck(s.Ua>=uo,'rule1 USDC < owed',s); ck(s.L>0 and d is not None,'rule2 L closed')
    ck(d.so==so and bool(d.up)==bool(g.pU),'reading rule: sol_owed / usdc_paid wrong',s)
    ck(s.Ul>0 or g.pU,'U gone before its payout',s)
    ph={None:OPEN if g.tk is None else ACTIVE,'repaid':REPAID,'default':DEFAULTED,'cancel':CANCELLED}[g.out]
    ck((d.ph,d.ti,d.bo,d.le)==(ph,g.ti,bo,le),'receipt: phase/terms/parties wrong',d,g)
    ck(d.dl==(0 if g.tk is None else g.ta+TERMS[g.ti][5]) and d.end==(g.te or 0),'receipt: deadline/ended_at wrong',d,g)
    e=expected(s); ck((tuple(e[0]),tuple(e[1]))==(s.ws,s.wu),'exact amounts',e,s.ws,s.wu,s)
def apply(s,c,env):
    ok=allowed(s,c,env)
    try: n=prog(s,c,env)
    except Fail: ck(not ok,'refused but must work',c,env,s); return None
    ck(ok,'accepted but must be refused',c,env,s)
    n=n._replace(g=ghost(s,c,n,env)); 
    check(s,c,n,env); check_state(n); return n
def envs(s,c):
    """only environments the action can read (checked against the full product in envcheck.py)"""
    if FULLENV: return ENV
    op=c[0]
    if op=='create': return [e for e in ENV if e[1]==0]
    if op in('cancel','claim'): return ENV[:1]
    if op=='accept': return [e for e in ENV if e[0]==LEVELS[0]] if s.D and c[2]==s.D.ti else ENV[:1]
    if op=='repay': return ENV[:2]
    return [e for e in ENV if e[1]==0 and e[2]==0] if op=='refund' or c[1]=='S' else ENV
FULLENV=False
def calls(s):
    for mk in MAKERS:
        for ti in GEN:
            yield('create',mk,ti,1); yield('create',mk,ti,0)
    for w in(A,B,T,X): yield('cancel',w); yield('claim',w)
    for ti in ALLT:
        for w in(A,B,T): yield('accept',w,ti)
    for ti in ALLT:                                    # any old signed repay = any (terms, borrower)
        for bo in(A,B,T): yield('repay',X,ti,bo)
    if s.g:
        for w in(A,B,T): yield('repay',w,s.g.ti,roles(s.g)[0])
    yield('pay','S'); yield('pay','U'); yield('refund',)
def events(s):
    g=s.g
    if s.t<TMAX: yield s._replace(t=s.t+1)
    for x in STRAY:
        if s.ns<NS:
            n=s._replace(L=s.L+x,ns=s.ns+1)
            yield n._replace(ws=add(s.ws,X,-x),g=g._replace(sL=g.sL+x)) if g else n
        if s.Ul and s.nu<NU:
            n=s._replace(Ua=s.Ua+x,nu=s.nu+1)
            yield n._replace(wu=add(s.wu,X,-x),g=g._replace(sU=g.sU+x)) if g else n
    if not s.Ul and s.nr<NR:
        for m in LEVELS:
            r=RENT[m][1]; n=s._replace(Ul=r,Ua=0,nr=s.nr+1)
            yield n._replace(ws=add(s.ws,X,-r),g=g._replace(rU=g.rU+r)) if g else n
seen_exit=set()
def try_pay(z,c,env):
    """call, then the runtime rule for all 8 sets of empty wallets. A payout may be held up only by the
    wallet of the person it pays, or by L after a rent rise; the advised extra SOL must fix it"""
    n=apply(z,c,env)
    if n is None: return None
    g=z.g; present,_,W=RENT[env[0]]; to=g.mk if c[0]=='refund' else rcvs(g)[0]; helped=None
    for poor in range(8):
        r=refused(z,n,env,poor); STAT['call x poor-set checks']+=1
        if not r: continue
        STAT[c[0]+' refused by runtime: '+('L' if 'L' in r else 'tiny credit to an empty wallet')]+=1
        ck(set(r)<={'L',to},'held up by the wallet of somebody who is not paid',z,c,env,r)
        ck('L' not in r or (c==('pay','S') and present>g.m0),'L refused although rent did not rise',z,c,env)
        if helped is None:
            h=z._replace(L=z.L+40,ws=add(z.ws,X,-40),g=g._replace(sL=g.sL+40)); helped=(h,apply(h,c,env))
        r2=refused(helped[0],helped[1],env,poor)
        if r2: ck('L' not in r2 and not refused(*helped,env,0),'extra SOL does not help',z,c,env); STAT['  needed SOL at the receiver']+=1
    return n
def exits(s):
    g=s.g
    if g is None or done(g) and not s.Ul and s.L<=RENT[0][0]: return
    key=(s.t,s.L,s.D,s.Ua,s.Ul,g.m0,g.mk,g.tk,g.py)
    if key in seen_exit: return
    seen_exit.add(key); bo,le=roles(g)
    for env in EXITENV:
        hs=[]
        if g.out: hs=[(s,s)]
        elif g.tk is None: hs=[(s,apply(s,('cancel',g.mk),env))]
        else:
            late=s._replace(t=max(s.t,g.ta+TERMS[g.ti][5])); hs=[(late,apply(late,('claim',le),env))]
            for z in((s,late) if late.t!=s.t else (s,)):
                r=apply(z,('repay',X,g.ti,bo),env)
                if r is None: ck(env[2] and TERMS[g.ti][1]==KU,'rule5 repay blocked',z,env)
                else: hs.append((z,r))
        for z0,h in hs:
            ck(h is not None and not(z0 is not h and refused(z0,h,env,7)),'rule5/6 decision blocked',z0,env)
            for order in('SU','US'):
                z=h
                for coin in order:
                    if coin=='U' and not z.Ul: continue
                    n=try_pay(z,('pay',coin),env)
                    if n is None: ck(coin=='U' and z.Ua>0 and(env[2] or env[1]>>rcvs(z.g)[1]&1),'payout blocked',z,env)
                    else: z=n
                if z.Ul: z=try_pay(z,('pay','U'),(env[0],0,0))     # receiver repaired, U thawed
                ck(z is not None and done(z.g),'not everything paid',h,env); z=try_pay(z,('refund',),env)
                ck(z is not None and z.L<=RENT[env[0]][0] and z.Ul==0 and z.D.so==0,'not everything paid',h,env)
def run(makers,gen,allt,tmax,ns,nu,nr,stray=(1,),levels=(0,1,2),limit=280,maxstates=1_500_000,exit_on=True):
    global MAKERS,GEN,ALLT,TMAX,NS,NU,NR,STRAY,LEVELS,ENV,EXITENV
    MAKERS,GEN,ALLT,TMAX,NS,NU,NR,STRAY,LEVELS=makers,gen,allt,tmax,ns,nu,nr,stray,levels
    ENV=[(m,a,f) for m in levels for a in range(8) for f in(0,1)]
    EXITENV=[(m,a,f) for m in levels for a,f in((0,0),(1,0),(2,0),(4,0),(7,1))]
    STAT.clear(); seen_exit.clear(); t0=time.time()
    s0=S(0,0,None,0,0,(0,)*4,(0,)*4,None,0,0,0)
    seen={hash(s0)}; q=collections.deque([(s0,0)]); nc=0; dep=0; full=True; last=t0
    while q:
        s,dep=q.popleft()
        if exit_on: exits(s)
        out=set(events(s))
        for c in calls(s):
            for env in envs(s,c):
                nc+=1; n=apply(s,c,env)
                if n is not None: out.add(n); STAT['ok '+c[0]]+=1
        for n in out:
            h=hash(n)
            if h not in seen: seen.add(h); q.append((n,dep+1))
        if time.time()-t0>limit or len(seen)>maxstates: full=False; break
    return dict(states=len(seen),calls=nc,depth=dep,complete=full,exits=len(seen_exit),sec=round(time.time()-t0,1),MB=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)),dict(STAT)
