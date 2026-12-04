"""Compare the internal strip certificate with the final public closed form."""
def old(k,q,r,s):
    L=k+2;raw=q-s-3;h=r-s+1;z=raw%L
    p,g=(z,L-h) if z<h else (z-h,h)
    n=L-p-g
    b=n-5+(max(g,5) if n<=5 else 0)
    if k<=3:return 1 if p==0 else 2 if k==3 and p==1 and g==2 else 0
    if k==4 and q==2 and r==3 and s==1:return 3
    if p==0:return 0
    if k==4 and g==2 and p<=2:return p+1
    if n>5 or (raw<0 and q<=3):return b
    if p==1:return n
    if n<=4 and min(p,g-4)==2:
        if g==6 and raw<0 and q+n<=7:
            return max(q+2,k-4+q%2) if q<=5 else k-4+(2 if p==5 else 0)
        return max(b,p+n+n%2+(2 if p<=4 and n<=2 else 0))
    return b

def six(q, p, n):
    if q <= p + 1 and q + n <= 7:
        return max(q + 2, p + n + q % 2) if q <= 5 else p + n + (2 if p == 5 else 0)
    return p + (4 if p <= 4 else n + n % 2)


def new(k, q, r, s):
    # CastleNim.ClosedForm.opening
    if q <= 3:
        if k <= 3:
            return 2 * s if q == 2 else (1 if s == 0 else 0)
        if k == 4:
            return (3 if s == 1 else 1 + s // 2) if q == 2 else (3 if s == 2 else s)
        t = s + 3 - q
        return 0 if t == 0 else max(t, r - q - 1) if t <= 5 else t - 5

    # CastleNim.ClosedForm.strip and mature
    L = k + 2
    a, b = sorted(((q - s - 3) % L, (q - r - 4) % L))
    p, g, n = a, b - a, L - b
    if k <= 3:
        return 1 if p == 0 else 2 if k == 3 and p == 1 and g == 2 else 0
    if p == 0:
        return 0
    if k == 4 and g == 2:
        return 1 + p % 3
    if n > 5:
        return n - 5
    if p == 1 or g <= 5:
        return n
    if n <= 4 and g == 6:
        return six(q, p, n)
    if n <= 4 and p == 2:
        return max(n + g - 5, 6)
    return n + g - 5


if __name__=='__main__':
    count=0
    for k in range(2,51):
        for q in range(2,2*(k+2)+8):
            for r in range(1,k):
                for s in range(r):
                    assert old(k,q,r,s)==new(k,q,r,s),(k,q,r,s)
                    count+=1
    print(count,'valid strip positions passed')
