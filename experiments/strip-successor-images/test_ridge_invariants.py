def ridge(q,p,n):
    s=p+n
    if q-1<=p and q+n<=7:
        return max(q+2,s+q%2) if q<=5 else s+2*(p==5)
    return s+n%2+2*(p<=4 and n<=2)

def invariant(s,t,n):
    if s<=6:
        return min(t,s+2)+2-n-2*(s==6 and n==1 and t>=8)
    return s+(n+(t if t<=7 else 0))%2

count=0
for q in range(4,101):
    for p in range(2,1001):
        for n in range(1,5):
            assert ridge(q,p,n)==invariant(p+n,q+n,n)
            if q>=5 and p>=3 and n<=3:
                assert abs(ridge(q,p,n)-ridge(q-1,p-1,n+1))==1
            count+=1
print(count,'ridge labels checked')
