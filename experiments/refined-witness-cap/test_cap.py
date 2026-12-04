def val(k,u,v,r,s):
    if u>v:return val(k,v,u,s,r)
    if u==1:
        if v==1:return max(r,s)+2
        if v==2:return k+2 if r==s==0 else k+3-s if s<=1 and r>s else s+1 if r>s else 2
        return 4 if v==3 and s==2 and k>=4 else 2+((1+v)%2 if s==0 else 1-(1+v)%2)
    if v==u+1 and r>s:
        if u==0:return s+2
        raw=u-s-3; h=r-s+1; L=k+2; z=raw%L
        p=z if z<h else z-h; g=L-h if z<h else h; n=L-p-g
        base=n-5+max(g,5) if n<=5 else n-5
        if k<=3:off=1 if p==0 else 2 if k==3 and p==1 and g==2 else 0
        elif k==4 and u==2 and r==3 and s==1:off=3
        elif p==0:off=0
        elif k==4 and g==2 and p<=2:off=p+1
        elif n>5 or raw<0 and u<=3:off=base
        elif p==1:off=n
        elif n<=4 and min(p,g-4)==2:
            if g==6 and raw<0 and u+n<=7:off=max(u+2,k-4+u%2) if u<=5 else k-4+2*(p==5)
            else:off=max(base,p+n+n%2+2*(p<=4 and n<=2))
        else:off=base
        return 4+off
    return 2*(u%2)+(u+v)%2

def moves(k,a,b):
    if a>=k:
        for h in range(max(0,b-k),b+k):yield a-k,h
    if b>=k:
        for t in range(max(0,a-k),a+k):yield t,b-k

def f(k,a,b):return val(k,a//k,b//k,a%k,b%k)

def cap(k,b):return b if k<=1 or b<3*k else max(b,3*k+(1 if k<=3 else 2))

N=M=E=0
for k in range(1,21):
    for b in range(10*k):
        for a in range(b+1):
            U=set(); V=set(); F=f(k,a,b)
            for x in moves(k,a,b):
                z=f(k,*x);U.add(z);M+=1
                if max(x)<=cap(k,b):V.add(z)
            assert F not in U and set(range(F))<=V,(k,a,b,F,V)
            missing=U-V
            assert missing==({3} if k>=3 and b==2*k+2 and 2*k<=a else {4} if k>=4 and b==2*k+3 and 2*k<=a else set()),(k,a,b,missing)
            E+=bool(missing);N+=1
assert (N,M,E)==(144550,7778295,122)
print(N,M,E)
