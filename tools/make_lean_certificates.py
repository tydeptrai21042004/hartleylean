#!/usr/bin/env python3
"""OPTIONAL. Regenerates the certificate files KQ6_8f1..f4, KQ6_8g, KQ6_8h and KQ6_8_BoSung_bao_so_beta.lean.

Nothing here is trusted: Lean's kernel re-checks every number in those files, so running this script
is never needed to verify the results. Needs numpy and scipy; takes a few minutes.
Other solver versions can give different, equally valid certificates.
"""
import os, sys
from math import isqrt
import numpy as np
from scipy.optimize import linprog
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "")
YS = 40; D = 2.0 ** -24

def graded(N, c, maxsp):
    """integer nodes a<=N/2 (x=a/N) spacing ~ c*distance from end, between 1 and maxsp"""
    a=[N//2]; 
    while True:
        d=N//2-a[-1]; sp=max(1,min(maxsp,int(c*d))); 
        if a[-1]-sp<=0: break
        a.append(a[-1]-sp)
    return np.array(a[::-1])

def solveg(x,kap,thr,top,step=.05,lo=.05,iters=40):
    col=(lambda l:np.sin(np.outer(x,l))) if kap==1 else (lambda l:1-np.cos(np.outer(x,l)))
    obj=x if kap==1 else x*x/2; n=len(x)
    fine=np.arange(lo,top,step); act=np.linspace(lo,top,3*n); tf=thr(fine)
    for it in range(iters):
        A=col(act); t=thr(act)
        r=linprog(-obj,A_ub=np.vstack([(A/t).T,-(A/t).T]),b_ub=np.ones(2*len(act)),bounds=(None,None),method='highs')
        z=r.x; g=np.concatenate([np.abs(z@col(c)) for c in np.array_split(fine,len(fine)//5000+1)])/tf
        if g.max()<1+2e-6: break
        i=np.where((g[1:-1]>=g[:-2])&(g[1:-1]>=g[2:])&(g[1:-1]>1))[0]+1
        act=np.unique(np.r_[act[np.abs(z@A)/t>.3],fine[i],fine[g.argmax()]])
    return -r.fun/max(1,g.max()),z,g.max(),it

def design(kap,N,m,levels,rel,safe,target,name,K=4096,maxblk=12,RW=1/60,start=.5):
    a=graded(N,.2,m); x=a/N
    M2=[None]
    def solve(M):
        def ab(l):
            out=np.zeros_like(l); lo=0
            for w,hi in levels: out=np.where((l>=lo)&(l<=hi*1.01),np.maximum(out,safe*4.0**-w*M/8),out); lo=hi
            return out
        return solveg(x,kap,lambda l:np.sqrt(l)*(1-rel)-ab(l)*np.minimum(1,l),np.pi*N,step=.02)
    v,z,g,it=solve(23.5 if N==2048 else 8.2)
    y=[round(float(t)*2**YS) for t in z]; Z=sum(map(abs,y)); m0=0 if kap==1 else sum(y); Zt=(Z+abs(m0))/2**YS
    num=sum(q*int(p)**kap for q,p in zip(y,a))/N**kap/kap/2**YS
    runs=[];lam=start;worst=9
    levels=[(w,min(h,Zt**2*1.0005+.1)) for w,h in levels]
    for w,hi in levels:
        mul=2**(24-w)//N; A=[int(t)*mul for t in a]; e=int(sum(abs(q)*(p*D)**2 for q,p in zip(y,A))/8)+2+int(Z*2.0**-36)+2
        Q2=2**(2*YS-w); k=int(lam*2**w); kend=int(hi*2**w)+2
        while k<kend-1:
            nb=min(maxblk,-(-(kend-k)//K)); k0=k; blocks=[]; end=None
            rt=lambda k: isqrt(Q2*k)-e-1
            for b in range(nb):
                left=K;ps=[]
                while left:
                    L=max(1,min(left,2**int(np.log2(max(1,k*RW)))))
                    A0=rt(k) if end is None else end
                    S=(rt(k+L)-A0)//L; ps.append((L,A0,S)); end=A0+S*L; k+=L; left-=L
                ks=np.arange(k-K,k,dtype=float); t=np.concatenate([a0+s*np.arange(l,dtype=float) for l,a0,s in ps])
                G=np.abs(sum(q*((np.sin if kap==1 else np.cos)(ks*(p*D))) for q,p in zip(y,A))-m0)
                worst=min(worst,((t-G)/np.sqrt(float(Q2)*ks)).min()); blocks.append(ps)
            runs.append(dict(w=w,A=A,k0=k0,blocks=blocks,e=e)); k=k-1
        lam=hi
    print(name,'nodes',len(a),'num',num,'target',target,'OK' if abs(num)>target and worst>0 else 'BAD','worst',worst,'Z2',Zt**2,'runs',[(r['w'],r['k0'],len(r['blocks'])) for r in runs],'cells',sum(len(r['blocks']) for r in runs)*K,'M2',e/2**YS*8*4.0**levels[-1][0],flush=True)
    return dict(kap=kap,N=N,y=y,a=[int(t) for t in a],m0=m0,runs=runs,K=K,YS=YS)

def primal(n,p,BS):
    """x_j=j/(2n)=sum b_i sin(lam_i x_j), lam_i=a_i*2^-24*2n, cost sum|b_i| lam_i^p ; lattice a"""
    h=1/(2*n); X=np.arange(1,n+1)*h; top=np.pi/h; st=2*n*2.0**-24
    fine=np.arange(1,top,.01); act=np.linspace(top/(4*n),top,4*n); w=lambda l:l**-p
    for it in range(30):
        act=np.unique(np.clip(np.round(act/st),1,np.floor(top/st)))*st
        A=np.sin(np.outer(X,act))*w(act)
        r=linprog(-X,A_ub=np.vstack([A.T,-A.T]),b_ub=np.ones(2*len(act)),bounds=(None,None),method='highs',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
        z=r.x; g=np.concatenate([np.abs(z@np.sin(np.outer(X,c)))*w(c) for c in np.array_split(fine,60)])
        if g.max()<1+2e-9: break
        i=np.where((g[1:-1]>=g[:-2])&(g[1:-1]>=g[2:])&(g[1:-1]>1-1e-3))[0]+1
        l=fine[i]
        for d in (.005,.0005):
            f=[np.abs(z@np.sin(np.outer(X,l+e)))*w(l+e) for e in(-d,0,d)]; den=f[0]-2*f[1]+f[2]
            l=l+np.where(den<0,np.clip(d*(f[0]-f[2])/2/np.where(den==0,1,den),-.01,.01),0)
        old=len(act); act=np.unique(np.r_[act[np.abs(z@A)>.95],l])
    m=r.ineqlin.marginals; N=(len(m))//2; act=np.unique(np.clip(np.round(act/st),1,np.floor(top/st)))*st if len(act)!=N else act
    b=m[N:]-m[:N]; b=b*w(act)
    if b@(z@np.sin(np.outer(X,act)))<0:b=-b
    k=np.abs(b)>1e-13; b=b[k]; act=act[k]; a=np.round(act/st).astype(int)
    S=np.sin(np.outer(np.arange(1,n+1),a*2.0**-24))
    for _ in range(3): b=b+np.linalg.lstsq(S,X-S@b,rcond=None)[0]
    res=np.abs(S@b-X).max(); cost=(np.abs(b)*act**p).sum()
    print('primal',n,p,'terms',len(b),'cost',cost,'res',res,'it',it,'gmax',g.max(),'maxa*n',a.max()*n/2**40, 'max a <= pi 2^24',a.max()/2**24/np.pi)
    y=[round(float(v)*2**BS) for v in b]
    return dict(y=y,A=[int(v) for v in a],n=n)

def tree(l):
    if len(l)==1: return f"(.lf ({l[0][0]}, {l[0][1]}))"
    m=len(l)//2; return "(.nd "+tree(l[:m])+"\n  "+tree(l[m:])+")"

lv=[(8,30),(7,300),(6,3000),(5,9999)]
c1=design(1,2048,32,lv,2.5e-5,1.1,.917777,'L1',start=.25,K=1024,maxblk=40)
c2=design(2,256,8,[(5,9999)],1e-4,1.1,.215069,'L2',start=.25,K=1024,maxblk=40)
p1=primal(512,.5,50); p2=primal(128,-.5,50)
DEC="decide +kernel"
HEAD="set_option maxRecDepth 100000\n\nnamespace Goi\n\n"
def blk(ts): return "["+",\n  ".join("["+", ".join(f"⟨{l}, {a}, {s}⟩" for l,a,s in ps)+"]" for ps in ts)+"]"
def tr(c,A='a'): return tree(list(zip(c['y'],c[A])))
def lvls(nm,c,idx):
    out=""; cs='false' if c['kap']==1 else 'true'
    for i in idx:
        r=c['runs'][i]; mu=2**(24-r['w'])//c['N']; Q=2**(80-r['w']); K2=c['K']//32
        out+=f"/-- Ngưỡng: bước lưới `2^-{r['w']}`, chỉ số đầu `{r['k0']}`. -/\ndef {nm}T{i} : List (List Pc) := {blk(r['blocks'])}\n\n"
        m=nm+'m' if c['kap']==2 else '0'
        out+=f"theorem {nm}V{i} : Lvl {cs} {nm} {m} {Q} {r['e']} {K2} {mu} {r['k0']} {len(r['blocks'])} {nm}T{i} :=\n  ⟨by {DEC}, by {DEC}, by {DEC}, by {DEC}, by {DEC}, by {DEC}⟩\n\n"
    return out
def doc(t): return f"/-!\n# {t}\n\nFile do `tools/make_lean_certificates.py` sinh ra. Mọi phép kiểm chạy trong nhân Lean (`decide +kernel`).\n-/\n\n"
w=lambda n,s:open(R+n+'.lean','w').write(s)
n1=len(c1['runs']); prev=None
for q in range(0,n1,3):
    k=q//3+1; nm=f'KQ6_8f{k}_ChungChi_duoi_1'; ids=list(range(q,min(n1,q+3)))
    w(nm,f"import {prev or 'KQ6_8c_BoTro_luoi_lien_tuc'}\n\n"+doc(f"Chứng chỉ cận dưới của `β_{{1/2,1}}`: mức lưới {ids[0]}–{ids[-1]}")+HEAD+("" if prev else "/-- Cặp `(y_j, a_j)`: hệ số `y_j/2^40` tại nút `a_j/2048`. -/\ndef L1 : Tr (Int × Nat) := "+tr(c1)+"\n\n")+lvls('L1',c1,ids)+"end Goi\n")
    prev=nm
# --- primal
P96=2**96
def fl(d,x): return x//d if x>=0 else -((-x-1)//d)-1
def mulr(x,y): return (fl(P96,x[0]*y[0]-x[1]*y[1]),fl(P96,x[0]*y[1]+x[1]*y[0]))
U=(2**96-2**47,2**72-2**24//6)
def cpow(e):
    if e<=1: return U
    h=cpow(e//2); q=mulr(h,h); return mulr(q,U) if e%2 else q
def low(x): return (fl(2**56,x[0]),fl(2**56,x[1]))
B=2**176
def vec0(b,w,n):
    re,im=2**40,0; cur=w; sh=1
    for r in range(n):
        sh*=b; l=low(cur); re+=l[0]*sh; im+=l[1]*sh; cur=mulr(cur,w)
    return re,im
def tot(nodes,K2):
    T=0
    for y,a in nodes:
        w=cpow(a); a0=vec0(B,w,31); w1=w
        for _ in range(31): w1=mulr(w1,w)
        a1=vec0(B**32,w1,K2-1); V=(a0[0]*a1[0]-a0[1]*a1[1],a0[0]*a1[1]+a0[1]*a1[0])
        ph=low(w); T+=y*ph[0]*V[1]+y*ph[1]*V[0]
    return T
def prim(nm,p,K2,A,ch):
    n=p['n']; m=2**50//(2*n); nodes=list(zip(p['y'],p['A'])); q=len(nodes)//ch
    out=""; Ts=[]
    for i in range(ch):
        part=nodes[i*q:(i+1)*q] if i<ch-1 else nodes[i*q:]
        T=tot(part,K2); Ts.append(T)
        out+=f"def {nm}N{i} : Tr (Int × Nat) := {tree(part)}\n\ndef {nm}R{i} : Int := {'-' if T<0 else ''}{hex(abs(T))}\n\ntheorem {nm}E{i} : tot false ({nm}N{i}.map (init {K2} 1)) = {nm}R{i} := by {DEC}\n\n"
    def nd(l): 
        if len(l)==1: return l[0]
        h=len(l)//2; return f"(.nd {nd(l[:h])} {nd(l[h:])})"
    def ad(l):
        if len(l)==1: return l[0]
        h=len(l)//2; return f"({ad(l[:h])} + {ad(l[h:])})"
    out+=f"/-- Cặp `(y_i, a_i)`: hệ số `y_i/2^50`, tần số `a_i 2n 2^-24`. -/\ndef {nm} : Tr (Int × Nat) := {nd([f'{nm}N{i}' for i in range(ch)])}\n\n"
    s=ad([f'{nm}R{i}' for i in range(ch)])
    out+=f"theorem {nm}tot : tot false ({nm}.map (init {K2} 1)) = {s} := by\n  rw [{', '.join('← '+nm+'E%d'%i for i in range(ch))}]; rfl\n\n"
    out+=f"theorem {nm}run : run false {n} {m} {m} [[⟨{n}, {A}, 0⟩]] ({nm}.map (init {K2} 1)) = true :=\n  run_single {nm}tot (by {DEC})\n\n"
    return out
w('KQ6_8g_ChungChi_tren_1',f"import KQ6_8e_BoTro_noi_beta\nimport {prev}\n\n"+doc("Chứng chỉ gốc: `β_{1/2,1} < 0.918230` (`n = 512`)")+HEAD+prim('U1',p1,16,11258,16)+f"theorem U1ok : AS.beta (1 / 2) 1 < 0.918230 :=\n  up_sin (by {DEC}) U1run (by {DEC}) (by {DEC}) (by {DEC})\n\nend Goi\n\n#print axioms Goi.U1ok\n")
def chain(nm,c):
    n=len(c['runs']); rs=c['runs']; cs='false' if c['kap']==1 else 'true'
    ends=[2**(24-r['w'])//c['N']*(r['k0']+c['K']*len(r['blocks'])-1) for r in rs]; st=[2**(24-r['w'])//c['N']*r['k0'] for r in rs]
    m=nm+'m' if c['kap']==2 else '(0:ℤ)'; C=2**56*c['N']
    out=f"theorem {nm}all (z : ℝ) (hz : 0 < z) : |Gf {cs} {nm} z - ({m} : ℤ)| ≤ √((2 ^ 56 * {c['N']} : ℝ) * z) := by\n"
    out+=f"  have eC : (2 ^ 56 * {c['N']} : ℝ) = (({C} : ℕ) : ℝ) := by norm_num\n  rw [eC]\n"
    sm=f"small_sin (z0 := {st[0]}) (by {DEC}) (by {DEC}) hz (by exact_mod_cast h0)" if c['kap']==1 else f"small_cos (z0 := {st[0]}) rfl (by {DEC}) hz (by exact_mod_cast h0)"
    fix="rw [Int.cast_zero, sub_zero]; exact " if c['kap']==1 else "exact "
    out+=f"  rcases le_total z ({st[0]} : ℕ) with h0 | h0\n  · {fix}{sm}\n"
    for i in range(n):
        out+=f"  rcases le_total z ({ends[i]} : ℕ) with h{i+1} | h{i+1}\n  · exact {nm}V{i}.z (C := (({C} : ℕ) : ℝ)) (by norm_num) (by norm_num) (le_trans (by norm_num) h{i}) (h{i+1}.trans (by norm_num))\n"
    out+=f"  · exact big_z (z0 := {ends[-1]}) (by {DEC}) h{n}\n\n"
    return out
def lo(nm,c,kap,targ):
    N=c['N']; f='beta_low_sin' if kap==1 else 'beta_low_cos'
    e='p.1 * p.2' if kap==1 else 'p.1 * (p.2 * p.2)'
    X=sum(y*a**kap for y,a in zip(c['y'],c['a'])); den=2**40*N if kap==1 else 2**41*N*N
    r='(p.1 : ℝ) * p.2' if kap==1 else '(p.1 : ℝ) * p.2 ^ 2'
    ha=f"(All.imp (fun p hp => Nat.le_of_ble_eq_true hp) _ (all_eq (fun p => Nat.ble (2 * p.2) {N}) {nm} (by {DEC})))"
    main=f"beta_low_sin {nm} (N := {N}) (by norm_num) {ha}\n    (fun z hz => by have := {nm}all z hz; rwa [Int.cast_zero, sub_zero] at this)" if kap==1 else f"beta_low_cos {nm} (N := {N}) (by norm_num) {ha}\n    (m := (({nm}m : ℤ) : ℝ)) (by rw [← {nm}sum, isum_eq]) (fun z hz => {nm}all z hz)"
    out=f"theorem {nm}obj : {nm}.isum (fun p => {e}) = {X} := by {DEC}\n\n"
    if kap==2: out+=f"theorem {nm}sum : {nm}.isum (fun p => p.1) = {nm}m := by {DEC}\n\n"
    out+=f"theorem {nm}ok : {targ} < AS.beta (1 / 2) {kap} := by\n  have h := {main}\n"
    out+=f"  have e : ({nm}.sum fun p => {r}) = (({X} : ℤ) : ℝ) := by\n    rw [← {nm}obj, isum_eq]; exact sum_congr' (fun p => by push_cast; ring) {nm}\n"
    out+=f"  rw [e] at h\n  refine lt_of_lt_of_le ?_ h\n  rw [lt_div_iff₀ (by positivity), ← Int.cast_abs]; norm_num\n\n"
    return out
w('KQ6_8h_ChungChi_beta2',"import KQ6_8g_ChungChi_tren_1\n\n"+doc("Chứng chỉ cho `β_{1/2,2}`: `0.215069 < β_{1/2,2} < 0.216383`")+HEAD+"/-- Cặp `(y_j, a_j)`: hệ số `y_j/2^40` tại nút `a_j/256`. -/\ndef L2 : Tr (Int × Nat) := "+tr(c2)+f"\n\ndef L2m : Int := {c2['m0']}\n\n"+lvls('L2',c2,range(len(c2['runs'])))+chain('L2',c2)+lo('L2',c2,2,'0.215069')+prim('U2',p2,4,2**50//10**9,4)+f"theorem U2ok : AS.beta (1 / 2) 2 < 0.216383 :=\n  up_cos (by {DEC}) U2run (by {DEC}) (by {DEC}) (by {DEC})\n\nend Goi\n\n#print axioms Goi.L2ok\n#print axioms Goi.U2ok\n")
w('KQ6_8_BoSung_bao_so_beta',"""import KQ6_8h_ChungChi_beta2

/-!
# Các bao số của `β_{s,κ}`, chứng minh hoàn toàn trong Lean

* `beta_half_one`: `0.917777 < β_{1/2,1} < 0.918230`;
* `beta_half_two`: `0.215069 < β_{1/2,2} < 0.216383` (mạnh hơn `0.214848`–`0.217398`);
* `beta_three_halves_three`: `0.215069 < β_{3/2,3} < 0.216383`.

Không còn giả thiết số nào và không dùng Arb hay Python: chứng chỉ là số nguyên ghi trong các file
`KQ6_8f`–`KQ6_8h`, được nhân Lean kiểm bằng `decide +kernel` (không dùng `native_decide`).
-/

"""+HEAD+chain('L1',c1)+lo('L1',c1,1,'0.917777')+"""end Goi

namespace AS

/-- `0.917777 < β_{1/2,1} < 0.918230`. -/
theorem beta_half_one_bounds : 0.917777 < beta (1 / 2) 1 ∧ beta (1 / 2) 1 < 0.918230 := ⟨Goi.L1ok, Goi.U1ok⟩

/-- `0.215069 < β_{1/2,2} < 0.216383`. -/
theorem beta_half_two_bounds : 0.215069 < beta (1 / 2) 2 ∧ beta (1 / 2) 2 < 0.216383 := ⟨Goi.L2ok, Goi.U2ok⟩

/-- `0.215069 < β_{3/2,3} < 0.216383`. -/
theorem beta_three_halves_three_bounds : 0.215069 < beta (3 / 2) 3 ∧ beta (3 / 2) 3 < 0.216383 := by
  rw [beta_eq]; exact beta_half_two_bounds

/-- Bao của bài cho `β_{1/2,2}`: `0.214848 < β_{1/2,2} < 0.217398`. -/
theorem beta_half_two_paper : 0.214848 < beta (1 / 2) 2 ∧ beta (1 / 2) 2 < 0.217398 :=
  ⟨lt_trans (by norm_num) beta_half_two_bounds.1, lt_trans beta_half_two_bounds.2 (by norm_num)⟩

end AS

#print axioms AS.beta_half_one_bounds
#print axioms AS.beta_half_two_bounds
#print axioms AS.beta_three_halves_three_bounds
#print axioms AS.beta_half_two_paper
""")
