def one(k,v,r,s):
    if v==2:return k+2 if r==s==0 else k+3-s if s<=1 and r>s else s+1 if r>s else 2
    assert v==3
    return 2 if s==0 else 3

def val(k,c,w,z,t,h):
    if w>z:return val(k,c,z,w,h,t)
    if w==1:return one(k,z,t,h)
    if (w,z)==(2,2):return 0
    assert (w,z)==(2,3)
    return 1 if t<=h else max(3+c+h,t+1)

def moves(k,c,r,s):
    for h in range(s,k):yield 1,2,r,h
    for h in range(c+1):yield 1,3,r,h
    for t in range(r,k):yield 1,2,t,s
    for t in range(k):yield 2,2,t,s
    for t in range(min(c+1,r)):yield 3,2,t,s

def witness(k,c,r,s,m):
    if m==0:return 2,2,0,s
    if m==1 or (m==4 and s==1):return 3,2,s if m==1 else 0,s
    if m==2 or (m==3 and c==1):return 1,3,r,m-2
    return 1,2,r,0 if m==k+3 else 1 if m==k+2 else m-1

if __name__=='__main__':
    N=T=W=0
    for k in range(2,101):
        for c in (0,1):
            for s in range(c+1):
                for r in range(s+1,k):
                    M=set(moves(k,c,r,s))
                    U={val(k,c,*x) for x in M}
                    V=set(range(max(3+c+s,r+1)))|({k+2} if r>=2 else set())|({k+3} if s==0 else set())
                    assert U==V,(k,c,r,s,U,V)
                    for m in U:
                        x=witness(k,c,r,s,m)
                        assert x in M and val(k,c,*x)==m,(k,c,r,s,m,x)
                        W+=1
                    N+=1;T+=len(M)
    print(N,T,W)
