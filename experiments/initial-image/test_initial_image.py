def one(k,v,r,s):
    if v==1:return max(r,s)+2
    if v==2:return k+2 if r==s==0 else k+3-s if s<=1 and r>s else s+1 if r>s else 2
    return 4 if v==3 and s==2 and k>=4 else 2+((1+v)%2 if s==0 else 1-(1+v)%2)

def boundary(k,r,s):
    if r<=s:return 1
    if k==2:return 4
    if k==3:return 6 if s==1 else 4
    if k==4:return (5,7,6)[s]
    return max(s+5,r+1) if s<=4 else s

def label(k,w,z,t,h):
    if w>z:return label(k,z,w,h,t)
    if w==1:return one(k,z,t,h)
    if w==2 and z==3:return boundary(k,t,h)
    return 2*(w%2)+(w+z)%2

def moves(k,r,s):
    for z in (2,3,4):
        for h in range(k):
            if (z==2 and h<s) or (z==4 and h>=s):continue
            yield 1,z,r,h
    for w in (1,2,3):
        for t in range(k):
            if (w==1 and t<r) or (w==3 and t>=r):continue
            yield w,2,t,s

def image(k,r,s):
    if s<=4:
        return set(range(max(s+5,r+1))) | ({k+3} if s==0 else set()) | ({k+2} if s<=1 and r>=2 else set())
    return set(range(s))|set(range(s+1,max(r,9)+1))

if __name__=='__main__':
    N=M=C=0
    for k in range(5,81):
        for r in range(k):
            for s in range(r):
                U={label(k,*m) for m in moves(k,r,s)}
                V=image(k,r,s)
                assert U==V,(k,r,s,U,V)
                cap=max(s,2)
                W={label(k,*m) for m in moves(k,r,s) if (m[0],m[2])<=(3,cap) and (m[1],m[3])<=(3,cap)}
                assert W==U,(k,r,s,U,W)
                N+=1;M+=sum(1 for _ in moves(k,r,s));C+=len(U)
    assert (N,M,C)==(85310,20647300,3440095)
    print(N,M,C)
    for k in range(2,5):
        for r in range(k):
            for s in range(r):
                cap=1 if k<=3 else 2
                U={label(k,*m) for m in moves(k,r,s)}
                W={label(k,*m) for m in moves(k,r,s) if (m[0],m[2])<=(3,cap) and (m[1],m[3])<=(3,cap)}
                assert W==U,(k,r,s,U,W)
