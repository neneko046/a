def band(q,p,h,n):
    if q<=3 and q-1<=p:return n-5+max(h,5) if n<=5 else n-5
    if q>=4 and q-1<=p and h==6 and q+n<=7:
        return max(q+2,p+n+q%2) if q<=5 else p+n+2*(p==5)
    if p==0:return 0
    if n>5:return n-5
    if p==1 or h<=5:return n
    if h==6 and n<=4:return p+n+n%2+2*(p<=4 and n<=2)
    if p==2 and n<=4:return max(n+h-5,6)
    return n+h-5

def baseline(q,p,h,n):
    return 0 if p==0 else n-5 if n>5 else n if p==1 and q>=3 else n+max(0,h-5)

def invariant(s,t,n):
    return min(t,s+2)+2-n-2*(s==6 and n==1 and t>=8) if s<=6 else s+(n+(t if t<=7 else 0))%2

cnt=changed=ridges=plateaus=0
for q in range(2,17):
    for p in range(90):
        for h in range(2,65):
            for n in range(1,18):
                f=band(q,p,h,n); b=baseline(q,p,h,n)
                ridge=q>=4 and p>=2 and h==6 and n<=4
                plateau=q>=4 and p==2 and h>=7 and n<=4 and h+n<11
                v=invariant(p+n,q+n,n) if ridge else 6 if plateau else b
                assert f==v and f>=b and (f!=b)==(ridge or plateau),(q,p,h,n,f,b,v)
                cnt+=1; changed+=f!=b; ridges+=ridge; plateaus+=plateau
print(cnt,changed,ridges,plateaus)

def bounds(q,p,h,n):
    exc=q>=4 and p>=2 and h>=6 and n<=4 and (h==6 or (p==2 and h+n<11))
    if not exc:
        v=baseline(q,p,h,n)
        return v,v
    return max(6,p+n,h+n-5,7 if q>=5 and p>=4 else 0), (float('inf') if h==6 else 6)

def moves(k,p,h):
    b=p+h
    if p:yield from ((p-1,y) for y in range(p+1,b))
    else:yield from ((x,k+1) for x in range(1,b))
    yield from ((x,b-1) for x in range(p))
    yield from ((b-1,y) for y in range(b+1,k+2))

chords=transitions=overlaps=0
for k in range(5,61):
    for q in range(3,11):
        labels={}
        for p in range(k):
            for h in range(2,k+1):
                n=k+2-p-h
                if n<1:continue
                for layer in (q,q-1):
                    lo,hi=bounds(layer,p,h,n)
                    assert lo<=band(layer,p,h,n)<=hi,(k,layer,p,h,n,lo,hi)
                    labels[layer,p,p+h]=lo,hi
        for (layer,p,b),(lo,hi) in labels.items():
            if layer!=q:continue
            chords+=1
            for x,y in moves(k,p,b-p):
                L,U=labels[q-1,x,y]
                transitions+=1
                if max(lo,L)<=min(hi,U):
                    overlaps+=1
                    assert b-p==6 and y-x==6 and x==p-1 and y==b-1 and q>=5 and p>=3 and k+2-b<=3
print(chords,transitions,overlaps)
