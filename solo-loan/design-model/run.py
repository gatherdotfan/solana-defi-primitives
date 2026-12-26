import model as m,sys,collections
tot=[0,0]; S=collections.Counter(); bad=[]
def go(label,mk,ti,**k):
    r,st=m.run([mk],[ti],[ti,(ti+4)%16,(ti+8)%16],**k); S.update(st); tot[0]+=r['states']; tot[1]+=r['calls']
    if not r['complete']: bad.append((label,ti))
    print(label,ti,m.TERMS[ti],r,flush=True)
for ti in range(16): go('user  ',m.A,ti,tmax=2,ns=1,nu=1,nr=1,limit=3000,maxstates=6_000_000)
for ti in (1,5,8,12): go('treas.',m.T,ti,tmax=1,ns=1,nu=1,nr=1,limit=3000,maxstates=6_000_000)
print('TOTAL states',tot[0],'calls',tot[1],'incomplete',bad); print(dict(S))
