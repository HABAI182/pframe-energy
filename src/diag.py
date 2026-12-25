import sys,json; from p2_sdp import *; from p2_sdp import _unsvec
a=sys.argv[1:]; m,p,K,d=int(a[0]),float(a[1]),int(a[2]),int(a[3]); tag=a[4]; S=setup(m,p,K,d,False); M=S['M']; x=np.load(f"../workspace/runs/p2_{m}_{p:g}_{K}_{d}{tag}.npz")['x']
lin,lmi=local_rows(M,S['CL'],np.zeros((M.nv,1)),x,1.0); it=iter(lin); il=iter(lmi)
def hs(P,sg):
    (_,_,Rh),(_,_,fh)=M.jets(np.array([P]),[sg]); return fh[0]-Rh[0]@x
print(m,"max eig blocks",[f"{np.linalg.eigvalsh(A)[-1]:.1e}" for A in M.unpack(x)])
for c in S['CL']:
    D=1+2*c[3]*c[0]*c[1]*c[2]-sum(z*z for z in c[:3]); s=f"{c[0]:.4f} {c[1]:.4f} {c[2]:.4f} {c[3]:+d} "
    if abs(D)<1e-9: s+=f" lin {next(it)[1]:.2e}"
    if c[0]<1-1e-9: R_,k_,d_,q_=next(il); W=_unsvec(k_,q_); W=W+np.triu(W,1).T; s+=" hess "+" ".join("%.1e"%e for e in np.linalg.eigvalsh(W))
    P=np.array(c[:3]); H=hs(P,c[3]); w,V=np.linalg.eigh(H); T=np.array([(hs(P+1e-5*V[:,i],c[3])-hs(P-1e-5*V[:,i],c[3]))/2e-5 for i in range(3)]); T=np.einsum('iab,aj,bk->ijk',T,V,V)
    s+=f" | full hess {' '.join('%.1e'%z for z in w)} T111 {T[0,0,0]:.1e} T112 {abs(T[0,0]).max():.1e} max {abs(T).max():.1e}"
    print(s)
