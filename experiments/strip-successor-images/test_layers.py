def ridge(p, n):
    return p+n+n%2+(2 if p<=4 and n<=2 else 0)

def value(q,p,h,n):
    if q<=3 and q-1<=p:
        return n-5+max(h,5) if n<=5 else n-5
    if q>=4 and q-1<=p and h==6 and q+n<=7:
        k=p+n+4
        return max(q+2,k-4+q%2) if q<=5 else k-4+(2 if p==5 else 0)
    if p==0:return 0
    if n>5:return n-5
    if p==1 or h<=5:return n
    if h==6 and n<=4:return ridge(p,n)
    if p==2 and n<=4:return max(h+n-5,6)
    return h+n-5

def cand(q,p,h,n,m):
    L=p+h+n;b=p+h
    if m==0:return 0,b-1
    if n>5:return b-1,L-m-5
    if p==1 or h<=5:return b-1,L-m
    if m<h+n-5:return p-1,L-m-5
    if h!=6:return 1,L-m
    if m==n+1:return 1,b-1
    if m<=5:return p-1,L-m
    if m<=p+n-2:return p+n+1-m,b-1
    if p>=4 and value(q-1,2,b-3,n+1)==m:return 2,b-1
    return p-1,b-1

def legal(p,h,n,x,y):
    b=p+h;L=b+n
    return (p>=1 and x==p-1 and p+1<=y<=b-1) or (p==0 and 1<=x<=b-1 and y==L-1) or (0<=x<p and y==b-1) or (x==b-1 and b+1<=y<L)

count=0
for q in range(3,9):
    for k in range(5,51):
        for p in range(k):
            for h in range(2,k+1):
                n=k+2-p-h
                if n<1:continue
                F=value(q,p,h,n)
                for m in range(F):
                    x,y=cand(q,p,h,n,m)
                    assert legal(p,h,n,x,y) and value(q-1,x,y-x,k+2-y)==m, (q,p,h,n,m,F,(x,y))
                    count+=1
assert count==1586421
print('verified',count,'witnesses')
