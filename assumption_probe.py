"""C-MA-004-Amplitude-Phase-Shortcuts independent numerical check: complex samples and a full Fisher matrix."""
from cmath import exp
from math import cos, fsum, hypot, isclose, pi, sin


def full_bound(sites, distance, model, angle=pi/6):
    """Differentiate complex means by central differences. Solve F v = e_1."""
    sphere,unknown,absolute,decay = model

    def signal(theta,r,re,im):
        def mean(x):
            d = hypot(r-x*sin(theta),x*cos(theta))
            path = r-d if sphere else x*sin(theta)-(x*cos(theta))**2/(2*r)
            # The normalization is frozen at the evaluation point, even when r varies.
            amplitude = distance/d if decay else 1.
            return complex(re,im)*amplitude*exp(2j*pi*(path-r if absolute else path))
        return [mean(m/2) for m in sites]

    n = 4 if unknown else 2
    jac = []
    for i,h in enumerate((1e-6,1e-5*distance,1e-5,1e-5)[:n]):
        p = [angle,distance,1.,0.]
        q = p.copy()
        p[i] += h
        q[i] -= h
        jac.append([(a-b)/(2*h) for a,b in zip(signal(*p),signal(*q))])
    mat = [[2*fsum((a.conjugate()*b).real for a,b in zip(u,v)) for v in jac]
           + [float(i==0)] for i,u in enumerate(jac)]
    for i in range(n):
        k = max(range(i,n),key=lambda j:abs(mat[j][i]))
        mat[i],mat[k] = mat[k],mat[i]
        if mat[i][i]==0:
            raise ValueError("Singular full Fisher matrix")
        mat[i] = [v/mat[i][i] for v in mat[i]]
        for j in range(n):
            if j!=i:
                mat[j] = [a-mat[j][i]*b for a,b in zip(mat[j],mat[i])]
    return mat[0][-1]


def cross_check(obj,control=False):
    """Re-evaluate every array, distance and model without the analytic gradients."""
    import assumptions as aa
    key = aa.validate(obj)
    models = aa.MODELS if control else aa.GROUPS[key[0]]["models"]
    table = []
    for r in aa.CASES[key]:
        values = {}
        for model in models:
            bounds = []
            for arr in (obj["a"],obj["b"]):
                n,d = aa.info(model,r,arr)
                value = aa.S**3*d/(2*n)
                other = full_bound(arr,r,aa.MODELS[model])
                if not isclose(value,other,rel_tol=5e-6,abs_tol=0):
                    raise ValueError("Full Fisher cross-check failed")
                bounds.append(value)
            values[model] = bounds
        if control and values["free"]!=values["control"]:
            raise ValueError("Unknown-gain reference invariance failed")
        table.append(dict(distance=r,variance_rad2=values))
    return table
