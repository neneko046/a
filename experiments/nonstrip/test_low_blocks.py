def val(k,u,v,r,s,off=0):
    if u>v:return val(k,v,u,s,r,off)
    if u==1:
        if v==1:return max(r,s)+2
        if v==2:
            if r==s==0:return k+2
            if s<=1 and r>s:return k+3-s
            if r>s:return s+1
            return 2
        if v==3 and s==2 and k>=4:return 4
        return 2+((1+v)%2 if s==0 else 1-(1+v)%2)
    if v==u+1 and r>s:return s+2 if u==0 else 4+off
    return 2*(u%2)+(u+v)%2

def moves(k,u,v,r,s):
    if u:
        for q in range(max(0,v-1),v+2):
            for h in range(k):
                if q==v-1 and h<s or q==v+1 and h>=s:continue
                yield u-1,q,r,h
    if v:
        for q in range(max(0,u-1),u+2):
            for t in range(k):
                if q==u-1 and t<r or q==u+1 and t>=r:continue
                yield q,v-1,t,s

N=M=W=0
for k in range(1,17):
    for u in range(2):
        for v in range(u,21):
            for r in range(k):
                for s in range(k):
                    F=val(k,u,v,r,s);N+=1
                    for a,b,t,h in moves(k,u,v,r,s):
                        if a>b:a,b,t,h=b,a,h,t
                        # An arbitrarily chosen nonnegative strip offset can never
                        # give F if the target lies in the high strip.
                        if a>=2 and b==a+1 and t>h:assert F<4,(k,u,v,r,s,a,b,t,h,F)
                        else:assert F!=val(k,a,b,t,h),(k,u,v,r,s,a,b,t,h,F)
                        M+=1
                    if v==1 and (u==0 or r<=s):
                        for m in range(F):
                            a,b,t,h=(0,0,r,s) if m==0 else (1,0,s if m==1 else m-2,s)
                            assert (a,b,t,h) in moves(k,u,v,r,s)
                            assert (a,t)<=(v,s) and (b,h)<=(v,s) and val(k,a,b,t,h)==m
                            W+=1
print(N,M,W)
