def f(k,r,s):
    return k+2 if r==s==0 else k+3-s if s<=1 and r>s else s+1 if r>s else 2

count=pos=0
modes=[0]*4
for k in range(1,101):
    for r in range(k):
        for s in range(k):
            pos+=1
            for m in range(2,f(k,r,s)):
                if s+2<=m<=k+1:
                    t=m-2
                    assert 0<=t<k and max(t,s)+2==m
                    modes[0]+=1
                else:
                    if m==2:t=s;i=1
                    elif m==k+2:t=0;i=2
                    else:t=m-1;i=3
                    assert 0<=t<=s and t<r and f(k,s,t)==m,(k,r,s,m,t)
                    modes[i]+=1
                count+=1
assert (pos,count,modes)==(338350,4592776,[661750,161700,4950,3764376])
print(pos,count,modes)
