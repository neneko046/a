def positive(k,q,raw,p,g,n):
    b=n-5+max(g,5) if n<=5 else n-5
    if n>5 or raw<0 and q<=3:return b
    if p==1:return n
    if n<=4 and min(p,g-4)==2:
        if g==6 and raw<0 and q+n<=7:
            return max(q+2,k-4+q%2) if q<=5 else k-4+2*(p==5)
        return max(b,p+n+n%2+2*(p<=4 and n<=2))
    return b

def norm(k,q,r,s):
    L=k+2;raw=q-s-3;h=r-s+1;z=raw%L
    p,g=(z,L-h) if z<h else (z-h,h)
    return raw,p,g,L-p-g

def label(k,q,p,g,n,special,raw):
    if k<=3:return 1 if p==0 else 2 if k==3 and p==1 and g==2 else 0
    if special:return 3
    if p==0:return 0
    if k==4 and g==2 and p<=2:return p+1
    return positive(k,q,raw,p,g,n)

def support(k,q,p,g,n):
    return ((k==4 and q==2 and p==1 and g==3)
        or (k>=5 and q<=3 and p>=q-1 and
            (p==1 and g>=6 and n<=5 or p>=2 and g==6 and n<=4 or p==2 and g>=7 and g+n<11))
        or (k>=5 and g==6 and p>=q-1 and
            (q==4 and (n==1 or n==3 or n==2 and p<=4)
             or q==5 and (n==2 or n==1 and p==4) or q==6 and n==1)))

N=0;changed=0
for k in range(2,81):
    for q in range(2,2*(k+2)+9):
        for r in range(1,k):
            for s in range(r):
                raw,p,g,n=norm(k,q,r,s)
                a=label(k,q,p,g,n,k==4 and q==2 and r==3 and s==1,raw)
                b=label(k,q,p,g,n,k==4 and q==2 and p==1 and g==3,q-2-p)
                assert a==b,(k,q,r,s,a,b)
                N+=1
                changed+=a!=label(k,7,p,g,n,False,0)
assert (N,changed)==(11262240,1247)
print(N,changed)

N=0;changed=0
for k in range(2,81):
    for q in range(2,10):
        for p in range(k):
            for g in range(2,k+1):
                n=k+2-p-g
                if n<1:continue
                a=label(k,q,p,g,n,k==4 and q==2 and p==1 and g==3,q-2-p)
                b=label(k,7,p,g,n,False,0)
                assert (a!=b)==support(k,q,p,g,n),(k,q,p,g,n,a,b)
                N+=1
                changed+=a!=b
assert (N,changed)==(707840,1247)
print(N,changed)
