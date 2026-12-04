def parity(u,v):
    return 2*(u%2)+(u+v)%2

def moves(k,u,v,r,s):
    for z in range(v-1,v+2):
        for h in range(k):
            if (z==v-1 and h<s) or (z==v+1 and h>=s):continue
            yield u-1,z,r,h
    for w in range(u-1,u+2):
        for t in range(k):
            if (w==u-1 and t<r) or (w==u+1 and t>=r):continue
            yield w,v-1,t,s

def witness(k,u,v,r,s,m):
    if m//2==u%2:return u,v-1,0,s
    d=int(m%2==(u+v)%2)
    j=k-1 if d else r if u==v else 0
    return u-1,v-d,r,j

positions=transitions=witnesses=boundary=0
for k in range(1,13):
    for u in range(2,19):
        for v in range(u,19):
            for r in range(k):
                for s in range(k):
                    if (u==v and r>s) or (v==u+1 and s<r):continue
                    positions+=1
                    f=parity(u,v)
                    for w,z,t,h in moves(k,u,v,r,s):
                        if w>z:w,z,t,h=z,w,h,t
                        assert u-1<=w
                        strip=z==w+1 and h<t
                        assert w%2!=u%2 or (w+z)%2!=(u+v)%2 or strip
                        if w==1:
                            assert u==2 and f<2
                            boundary+=1
                        elif strip:
                            assert f<4
                            boundary+=1
                        else:assert parity(w,z)!=f
                        transitions+=1
                    for m in range(f):
                        w,z,t,h=witness(k,u,v,r,s,m)
                        assert (w,z,t,h) in moves(k,u,v,r,s)
                        assert (w,t)<=(v,s) and (z,h)<=(v,s)
                        assert 2<=w<=z and not(z==w+1 and h<t)
                        assert parity(w,z)==m
                        witnesses+=1
print(positions,transitions,witnesses,boundary)
