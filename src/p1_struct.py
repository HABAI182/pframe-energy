from pf_model import *
C=configs()
for m,p in ((3,7),(7,5),(6,5)):
    O=C[m]; E,w=energy(m,p,C); c=contacts(O); print("m",m,"p",p,"E %.15f"%E,"orbit weights",w,"contacts",len(c))
    for k in sorted(c):
        s=k[3]; D=1+2*s*k[0]*k[1]*k[2]-sum(z*z for z in k[:3]); print("  ",k,"det %.4f"%abs(D),len(c[k]))
    M=Model(m,p,6,8); N=null_vectors(M,O,w); print("  forced null ranks",[np.linalg.matrix_rank(n,1e-7) if len(n) else 0 for n in N])
