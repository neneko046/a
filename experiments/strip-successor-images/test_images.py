from itertools import chain

def ridge(p,n): return p+n+n%2+(2 if p<=4 and n<=2 else 0)
def band(p,h,n):
    if p==0:return 0
    if n>5:return n-5
    if p==1 or h<=5:return n
    if h==6 and n<=4:return ridge(p,n)
    if p==2 and n<=4:return max(n+h-5,6)
    return n+h-5

def iv(lo,hi):return set(range(lo,hi+1))
def row(k,p,lo,hi):
    T=k-3-p
    if lo>hi:return set()
    if p==0:return {0}
    r=iv(max(1,lo-5),hi-5)
    r|=iv(max(lo,1 if p==1 else T),min(hi,5))
    if p>=2 and lo<=5<=hi and 5<T:r.add(T)
    if p==2 and lo<=min(hi,4,T-1):r.add(max(T,6))
    if p>=3 and lo<=min(hi,4,T-2):r.add(T)
    if p>=3 and lo<=T-1<=min(hi,4):r.add(ridge(p,T-1))
    return r

def col(k,n,lo,hi):
    B=k+2-n
    if lo>hi:return set()
    r={0} if lo<=0<=hi else set()
    if n>5:
        if max(lo,1)<=hi:r.add(n-5)
        return r
    if lo<=1<=hi or max(lo,1,B-5)<=hi:r.add(n)
    if n<=4 and lo<=2<=hi and B-2>=6:r.add(max(k-5,6))
    if n<=4 and 3<=B-6 and lo<=B-6<=hi:r.add(ridge(B-6,n))
    a=max(lo,2 if n==5 else 3)
    b=min(hi,B-(6 if n==5 else 7))
    return r|iv(k-3-b,k-3-a)

count=0
for k in range(5,121):
    L=k+2
    for p in range(k):
        for h in range(2,k+1):
            n=L-p-h
            if n<1:continue
            F=band(p,h,n)
            R=row(k,p-1,n+1,n+h-1) if p else col(k,1,1,h-1)
            B=col(k,n+1,0,p-1)
            W=row(k,p+h-1,1,n-1)
            actualR={band(p-1,L-(p-1)-j,j) for j in range(n+1,n+h)} if p else {band(x,k+1-x,1) for x in range(1,h)}
            actualB={band(x,L-x-(n+1),n+1) for x in range(p)}
            actualW={band(p+h-1,L-(p+h-1)-j,j) for j in range(1,n)}
            assert (R,B,W)==(actualR,actualB,actualW),(k,p,h,n,R,B,W,actualR,actualB,actualW)
            U=R|B|W
            assert F not in U and set(range(F))<=U,(k,p,h,n,F,U)
            count+=1
print('verified',count,'chords, k=5..120')

for p in range(3,200):
    for n in range(1,5):
        h=6
        k=p+n+4
        actual=row(k,p-1,n+1,n+5)|col(k,n+1,0,p-1)|row(k,p+5,1,n-1)
        d=band(p-1,6,n+1)
        e=p+n-1 if n==4 else max(p+n-1,6)
        compact=set(range(max(5,p+n-2)+1))|{d}|({e} if p>=4 else set())
        assert actual==compact,(p,n,actual,compact)
print('verified compact ridge image for 788 chords')
