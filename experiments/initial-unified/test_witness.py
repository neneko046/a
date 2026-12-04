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

def cap(k,s):return max(s,1 if k<=3 else 2)

def witness(k,r,s,m):
    if m==0:return 2,2,0,s
    if m==1:return 3,2,s,s
    if m<=3 or m==4 and k>=4:return 1,3,r,m-2
    if (k<=4 and m==k+2) or (k>=5 and s<=4 and m>=s+5):
        return 1,2,r,1 if k<=4 else m-1
    return 3,2,0 if k<=4 else m-5 if s<=4 else m,s

N=W=0
for k in range(2,101):
    for r in range(k):
        for s in range(r):
            N+=1
            for m in range(boundary(k,r,s)):
                w,z,t,h=witness(k,r,s,m)
                assert 0<=t<k and 0<=h<k and ((w==2 and z==2 and h==s) or (w==3 and z==2 and h==s and t<r) or (w==1 and z==3 and t==r) or (w==1 and z==2 and t==r and h>=s)),(k,r,s,m,w,z,t,h)
                assert max((w,t),(z,h))<=(3,cap(k,s))
                assert label(k,w,z,t,h)==m,(k,r,s,m,(w,z,t,h))
                W+=1
assert (N,W)==(166650,4894318)
print(N,W)
