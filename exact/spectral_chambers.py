"""Explore coefficients after ordering BOTH spectra. Sampling here is numerical."""
from laplacian_chambers import K, exps, ix, walkcounts, product, np
paths=np.array(list(product(range(3),repeat=5)))
pc=np.array([ix[walkcounts(tuple(p))] for p in paths])
nexts=np.roll(paths,-1,axis=1)
jwords=np.array(list(product(range(3),repeat=5)))
jcount=np.array([ix[walkcounts(tuple(p))] for p in jwords])
def spectral(u):
    basis=np.array([np.eye(3),u[:,1:]@u[:,1:].T,u[:,2:]@u[:,2:].T])
    v=np.ones((243,243),dtype=basis.dtype)
    for i in range(5):
        v*=basis[jwords[None,:,i],paths[:,None,i],nexts[:,None,i]]
    f=np.zeros((21,21),dtype=v.dtype)
    np.add.at(f,(pc[:,None],jcount[None,:]),v)
    return K.T@f
if __name__=='__main__':
    rng=np.random.default_rng(533)
    worst=np.zeros((21,21))
    for i in range(150):
        u,_=np.linalg.qr(rng.normal(size=(3,3)))
        worst=np.minimum(worst,spectral(u))
    print('negative coefficients',np.sum(worst<-1e-8),'min',worst.min())
    print([(exps[i],exps[j],round(worst[i,j],4)) for i,j in zip(*np.where(worst<-1e-8))][:25])
