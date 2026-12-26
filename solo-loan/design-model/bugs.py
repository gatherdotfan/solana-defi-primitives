import model as m,re,time
names=sorted(set(re.findall(r"BUG[=!]=\s*'(\w+)'",open('model.py').read()))); miss=[]
t0=time.time()
for b in names:
    m.BUG=b; hit=None
    for ti in(1,5,9,13,0,4,8,12):
        try: m.run([m.A],[ti],[ti,(ti+4)%16],1,1,1,1,stray=(1,12),limit=20)
        except m.Bug as e: hit=str(e)[:95]; break
    print('caught' if hit else 'MISSED',b,'->',hit,flush=True)
    if not hit: miss.append(b)
print(len(names),'planted; missed',miss,round(time.time()-t0),'s')
