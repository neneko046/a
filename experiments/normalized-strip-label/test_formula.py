def base(g,n):return n-5+(max(g,5) if n<=5 else 0)
def ridge(p,n,b):return max(b,p+n+n%2+(2 if p<=4 and n<=2 else 0))
def early(k,q,p):return max(q+2,k-4+q%2) if q<=5 else k-4+(2 if p==5 else 0)
def positive(k,q,raw,p,g,n):
    b=base(g,n)
    if n>5 or (raw<0 and q<=3): return b
    if p==1:return n
    if n<=4 and min(p,g-4)==2:return early(k,q,p) if g==6 and raw<0 and q+n<=7 else ridge(p,n,b)
    return b
def wrapped(k,p,g,special,pos):
    if k<=3:return 1 if p==0 else (2 if k==3 and p==1 and g==2 else 0)
    if special:return 3
    if p==0:return 0
    if k==4 and g==2 and p<=2:return p+1
    return pos
def normalized(k,q,p,g,n):return wrapped(k,p,g,k==4 and q==2 and p==1 and g==3,positive(k,q,q-2-p,p,g,n))
def stationary(p,g,n):
    if p==0:return 0
    if n>5:return n-5
    if p==1 or g<=5:return n
    if g==6 and n<=4:return p+n+n%2+(2 if p<=4 and n<=2 else 0)
    if p==2 and n<=4:return max(n+g-5,6)
    return n+g-5

def band(k,q,p,g,n):
    if q<=3 and q-1<=p:return base(g,n)
    if 4<=q and q-1<=p and g==6 and q+n<=7:return early(k,q,p)
    return stationary(p,g,n)
N=M=0
for k in range(2,41):
    for q in range(2,3*k+9):
        for r in range(1,k):
            for s in range(r):
                raw=q-s-3;h=r-s+1;z=raw%(k+2)
                p,g=(z,k+2-h) if z<h else (z-h,h)
                n=k+2-p-g
                old=wrapped(k,p,g,k==4 and q==2 and r==3 and s==1,positive(k,q,raw,p,g,n))
                assert old==normalized(k,q,p,g,n),(k,q,r,s)
                N+=1
        for a in range(k+2):
            for b in range(a,k+2):
                g=b-a;n=k+2-b
                v=band(k,q,a,g,n) if k>=5 else wrapped(k,a,g,k==4 and q==2 and a==1 and b==4,n)
                assert v==normalized(k,q,a,g,n),(k,q,a,b)
                M+=1
print(f'original strip comparison={N}, all ordered representatives={M}')
