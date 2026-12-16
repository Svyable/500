#!/usr/bin/env python3
"""Sidon profile-conditioned defect: kill-criterion computation (Dec 15, lane 5).

Setup (fresh, no vacuous IsSidonDiff lineage): A Sidon in [0,N], m=|A|,
L = round(lam * N^{3/4}), extended windows r_x = |A cap [x,x+L]|, x=-L..N.
  v = Var-profile  sum (r_x - rbar)^2 / norm
  s = slack        [L(L+1)/2 - sum C(r_x,2)] / norm   (>=0 iff weighted
                   lag collisions do not exceed missing lags; for Sidon
                   n_d<=1 so s>=0)
  phi_x = forced ramp m*overlap([x,x+L],[0,N])/(N+1),  mean(phi)=mean(r)
  q = sum (r_x-phi_x)^2 / norm          (profile fluctuation off ramp)
  c = sum (phi_x-rbar)(r_x-phi_x)/norm  (shape: c>0 center-heavy,
                                         c<0 edge-heavy)
  Dcond = q + 2s                        (profile-conditioned defect)
  norm = L^2 N^{-1/4}
Identities (asserted): v = vramp + q + 2c,  Dcond + 2c = v + 2s - vramp
(placement-invariant given (m,N,L): conditioning moves the obligation to
the shape statistic c, it does not discharge it -- Lean core proves the
algebraic form Dcond >= eta  <=>  inner-product bound).

Kill criteria (fixed after a small exploratory lambda scan at p<=251;
tested here on held-out larger p and denser rotations):
  K1 single-kernel: min_rotation Dcond at lam=1 and lam=2 must not
     collapse with p (kill if largest-p min < 0.7 * smallest-p min,
     or < 0.10 absolute).  NOTE: K1 survival alone is NOT a mechanism:
     Dcond>=eta bounds gamma only jointly with a lower bound on c.
  K2 two-kernel compensation (the mechanism test): edge-heavy
     placements (bottom tercile of c at lam=1) must pay slack at
     lam=2:  Delta = min_{bottom tercile c1} s2 - min_all s2 >= 0.05
     at the largest scale of each family, and corr(c1,s2) < 0.
     Kill if Delta <= 0.02 at largest scale or corr >= 0.
  Control (Joint-2 discipline): a lag-filled non-Sidon set (every lag
     d<=L present, collisions forced) MUST be rejected: signed s < 0.
     Random same-m set is reported too: signed s>=0 is necessary, not
     sufficient, and we say so if it is not rejected.
"""
import json, math, random
import numpy as np

# ---------- constructions (fast versions of Dec-15 scaling.py) ----------
def factorize(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1 if d == 2 else 2
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def bc_set(p, seed=1):
    """Bose-Chowla: A={i: theta^i - theta in Fp} in GF(p^2), N=p^2-1, m=p."""
    d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    def mul(u, v): return ((u[0]*v[0] + d*u[1]*v[1]) % p, (u[0]*v[1] + u[1]*v[0]) % p)
    def pw(u, e):
        r = (1, 0)
        while e:
            if e & 1: r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    N = p * p - 1; fac = factorize(N)
    rng = random.Random(seed)
    while True:
        g = (rng.randrange(p), rng.randrange(1, p))
        if all(pw(g, N // q) != (1, 0) for q in fac):
            theta = g; break
    A = []; cur = (1, 0)
    for i in range(N):
        if (cur[1] - theta[1]) % p == 0: A.append(i)
        cur = mul(cur, theta)
    return np.array(A, dtype=np.int64), N

def singer_set(p, seed=2):
    """Singer: A={i in [0,M): trace(alpha^i)=0}, M=p^2+p+1, N=M-1, m=p+1."""
    f = None
    for c2 in range(p):
        for c1 in range(p):
            for c0 in range(1, p):
                if all((x**3 + c2*x*x + c1*x + c0) % p != 0 for x in range(p)):
                    f = (c0, c1, c2); break
            else: continue
            break
        else: continue
        break
    c0, c1, c2 = f
    def mul(u, v):
        w = [0]*5
        for i in range(3):
            for j in range(3): w[i+j] = (w[i+j] + u[i]*v[j]) % p
        for k in (4, 3):
            coef = w[k]
            w[k-3] = (w[k-3] - coef*c0) % p
            w[k-2] = (w[k-2] - coef*c1) % p
            w[k-1] = (w[k-1] - coef*c2) % p
        return tuple(w[:3])
    def pw(u, e):
        r = (1, 0, 0)
        while e:
            if e & 1: r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    def trace(u):
        s = [0, 0, 0]; cur = u
        for _ in range(3):
            for i in range(3): s[i] = (s[i] + cur[i]) % p
            cur = pw(cur, p)
        return s[0] % p
    # trace is Fp-linear: coefficients once
    tc = [trace(e) for e in [(1,0,0),(0,1,0),(0,0,1)]]
    M = p*p + p + 1; N = M - 1; order = p**3 - 1; fac = factorize(order)
    rng = random.Random(seed)
    while True:
        u = tuple(rng.randrange(p) for _ in range(3))
        if u == (0,0,0): continue
        if all(pw(u, order // q) != (1,0,0) for q in fac):
            alpha = u; break
    A = []; cur = (1, 0, 0)
    for i in range(M):
        if (tc[0]*cur[0] + tc[1]*cur[1] + tc[2]*cur[2]) % p == 0: A.append(i)
        cur = mul(cur, alpha)
    return np.array(A, dtype=np.int64), N

def assert_sidon(A):
    diffs = A[None, :] - A[:, None]
    pos = diffs[diffs > 0]
    assert len(np.unique(pos)) == len(pos), "not Sidon"

# ---------- window statistics via prefix sums ----------
def stats_from_indicator(ind, N, lam):
    """ind: 0/1 array length N+1. Returns normalized stats dict."""
    m = int(ind.sum()); L = int(round(lam * N**0.75))
    pref = np.concatenate([[0], np.cumsum(ind)])          # pref[k]=sum ind[:k]
    xs = np.arange(-L, N + 1)
    lo = np.clip(xs, 0, N + 1); hi = np.clip(xs + L + 1, 0, N + 1)
    r = (pref[hi] - pref[lo]).astype(np.float64)
    X = len(r); S1 = r.sum(); S2 = (r * r).sum()
    assert abs(S1 - m * (L + 1)) < 1e-6
    V = S2 - S1 * S1 / X
    slack = L * (L + 1) / 2 - np.sum(r * (r - 1) / 2)
    ov = np.clip(np.minimum(xs + L, N) - np.maximum(xs, 0) + 1, 0, None)
    phi = m * ov / (N + 1)
    assert abs(phi.sum() - S1) < 1e-6 * max(1, S1)
    rbar = S1 / X
    q = np.sum((r - phi) ** 2)
    vramp = np.sum((phi - rbar) ** 2)
    c = np.sum((phi - rbar) * (r - phi))
    norm = L * L / N**0.25
    out = dict(m=m, L=L, gamma=(m - math.sqrt(N)) / N**0.25,
               v=V/norm, s=slack/norm, q=q/norm, vramp=vramp/norm,
               c=c/norm, Dcond=q/norm + 2*slack/norm,
               budget=V/norm + 2*slack/norm)
    assert abs(out['v'] - (out['vramp'] + out['q'] + 2*out['c'])) < 1e-9
    assert abs(out['Dcond'] + 2*out['c'] - (out['budget'] - out['vramp'])) < 1e-9
    return out

def rotation_stats(A, N, nrot=48):
    M = N + 1
    ind0 = np.zeros(M, dtype=np.int64); ind0[A] = 1
    rows = []
    for t in range(0, M, max(1, M // nrot)):
        ind = np.roll(ind0, t)
        r1 = stats_from_indicator(ind, N, 1.0)
        r2 = stats_from_indicator(ind, N, 2.0)
        rows.append(dict(t=int(t), c1=r1['c'], q1=r1['q'], s1=r1['s'],
                         D1=r1['Dcond'], v1=r1['v'],
                         c2=r2['c'], q2=r2['q'], s2=r2['s'],
                         D2=r2['Dcond'], v2=r2['v'],
                         gamma=r1['gamma'], budget1=r1['budget'],
                         vramp1=r1['vramp']))
    return rows

def tercile_compensation(rows):
    c1 = np.array([r['c1'] for r in rows]); s2 = np.array([r['s2'] for r in rows])
    s1 = np.array([r['s1'] for r in rows]); D1 = np.array([r['D1'] for r in rows])
    D2 = np.array([r['D2'] for r in rows])
    lo, hi = np.quantile(c1, [1/3, 2/3])
    bottom = c1 <= lo; top = c1 >= hi
    return dict(
        n=len(rows),
        D1_min=float(D1.min()), D1_med=float(np.median(D1)),
        D2_min=float(D2.min()), D2_med=float(np.median(D2)),
        s1_min=float(s1.min()), s2_min=float(s2.min()),
        c1_min=float(c1.min()), c1_max=float(c1.max()),
        delta_s2_bottom=float(s2[bottom].min() - s2.min()),
        s2_bottom_min=float(s2[bottom].min()),
        s2_top_min=float(s2[top].min()),
        s2_bottom_med=float(np.median(s2[bottom])),
        s2_top_med=float(np.median(s2[top])),
        corr_c1_s2=float(np.corrcoef(c1, s2)[0, 1]),
        corr_c1_s1=float(np.corrcoef(c1, s1)[0, 1]),
    )

# ---------- lag-filled control ----------
def lag_profile(B, L):
    """n_d for d=1..L, coverage, signed slack (unnormalized)."""
    B = np.sort(np.asarray(B, dtype=np.int64))
    diffs = B[None, :] - B[:, None]
    pos = diffs[(diffs > 0) & (diffs <= L)]
    n = np.bincount(pos, minlength=L + 1)[1:]
    w = np.arange(L, 0, -1, dtype=np.float64)   # L+1-d for d=1..L
    signed = float(np.sum(w * (1 - n)))
    return n, float(np.mean(n >= 1)), signed, int(np.sum(n * (n - 1) // 2))

def greedy_lag_fill(A, N, lam=1.0):
    L = int(round(lam * N**0.75))
    B = set(int(a) for a in A); added = []
    while True:
        n, cov, signed, coll = lag_profile(sorted(B), L)
        if cov >= 1.0 or len(added) > len(A):
            return sorted(B), added, L, cov, signed, coll
        missing = [d for d in range(1, L + 1) if n[d - 1] == 0]
        d = missing[0]
        # candidate x with x-d in B or x+d in B, minimizing new collisions
        best, bestcost = None, None
        Barr = np.array(sorted(B))
        for a in list(B):
            for x in (a + d, a - d):
                if x < 0 or x > N or x in B: continue
                newdiffs = np.abs(Barr - x); newdiffs = newdiffs[newdiffs > 0]
                cost = int(np.sum([1 for dd in newdiffs
                                   if dd <= L and n[dd - 1] >= 1]))
                if bestcost is None or cost < bestcost:
                    best, bestcost = x, cost
        assert best is not None, "no candidate to fill lag"
        B.add(best); added.append(best)

def control_report(A, N, label):
    L = int(round(N**0.75)); m = len(A)
    out = {}
    # Sidon itself
    ind = np.zeros(N + 1, dtype=np.int64); ind[A] = 1
    st = stats_from_indicator(ind, N, 1.0)
    n, cov, signed, coll = lag_profile(A, L)
    out['sidon'] = dict(m=int(m), coverage=cov, signed_s=st['s'],
                        Dcond=st['Dcond'], q=st['q'], v=st['v'], collisions=coll)
    assert signed >= 0 and coll == 0
    # greedy lag-filled
    B, added, L2, cov, signed, coll = greedy_lag_fill(A, N)
    indB = np.zeros(N + 1, dtype=np.int64); indB[np.array(B)] = 1
    stB = stats_from_indicator(indB, N, 1.0)
    out['lag_filled'] = dict(m=len(B), added=len(added), coverage=cov,
                             signed_s=stB['s'], Dcond=stB['Dcond'],
                             q=stB['q'], v=stB['v'], collisions=coll)
    # random same m
    rng = np.random.default_rng(7)
    R = np.sort(rng.choice(N + 1, size=m, replace=False))
    indR = np.zeros(N + 1, dtype=np.int64); indR[R] = 1
    stR = stats_from_indicator(indR, N, 1.0)
    n, cov, signed, coll = lag_profile(R, L)
    out['random'] = dict(m=int(m), coverage=cov, signed_s=stR['s'],
                         Dcond=stR['Dcond'], q=stR['q'], v=stR['v'],
                         collisions=coll)
    # arithmetic same m, same span
    AP = np.unique(np.round(np.linspace(0, N, m)).astype(np.int64))
    indAP = np.zeros(N + 1, dtype=np.int64); indAP[AP] = 1
    stAP = stats_from_indicator(indAP, N, 1.0)
    n, cov, signed, coll = lag_profile(AP, L)
    out['arithmetic'] = dict(m=int(len(AP)), coverage=cov, signed_s=stAP['s'],
                             Dcond=stAP['Dcond'], q=stAP['q'], v=stAP['v'],
                             collisions=coll)
    print(f"[{label}] controls lam=1 L={L}")
    for k, v in out.items():
        print(f"  {k:12s} m={v['m']} cov={v['coverage']:.3f} "
              f"signed_s={v['signed_s']:+.4f} Dcond={v['Dcond']:+.4f} "
              f"q={v['q']:.4f} v={v['v']:.4f} coll_pairs={v['collisions']}")
    return out

# ---------- small exact controls (checker positive/negative/boundary) ----------
def small_controls():
    # {0,1,3} Sidon, L=3: lags 1,2,3 each once -> signed slack 0 (boundary)
    n, cov, signed, coll = lag_profile([0, 1, 3], 3)
    assert cov == 1.0 and signed == 0 and coll == 0, (n, cov, signed)
    # {0,1,2,3} lag-filled, collisions -> signed slack < 0 (must reject)
    n, cov, signed, coll = lag_profile([0, 1, 2, 3], 3)
    assert cov == 1.0 and signed < 0 and coll > 0, (n, cov, signed)
    # {0,1,4} Sidon, L=4: lag 2,3 missing -> signed slack > 0 (accept side)
    n, cov, signed, coll = lag_profile([0, 1, 4], 4)
    assert signed > 0 and coll == 0, (n, cov, signed)
    print("small controls: {0,1,3} signed=0 boundary OK; "
          "{0,1,2,3} lag-filled signed<0 reject OK; {0,1,4} signed>0 OK")

def main():
    small_controls()
    results = {}
    for label, gen, ps in [("BC", bc_set, [101, 251, 499, 997]),
                           ("Singer", singer_set, [61, 127, 251, 499])]:
        results[label] = {}
        for p in ps:
            A, N = gen(p); assert_sidon(A)
            rows = rotation_stats(A, N, nrot=48)
            comp = tercile_compensation(rows)
            comp.update(p=p, m=int(len(A)), N=int(N),
                        gamma=rows[0]['gamma'], budget1=rows[0]['budget1'],
                        vramp1=rows[0]['vramp1'])
            results[label][str(p)] = comp
            print(f"{label} p={p} m={len(A)} N={N} gamma={comp['gamma']:.4f} "
                  f"D1min={comp['D1_min']:.3f} D2min={comp['D2_min']:.3f} "
                  f"s2min={comp['s2_min']:.3f} c1[{comp['c1_min']:.3f},{comp['c1_max']:.3f}] "
                  f"Delta_s2_bottom={comp['delta_s2_bottom']:+.3f} "
                  f"s2bot_med={comp['s2_bottom_med']:.3f} s2top_med={comp['s2_top_med']:.3f} "
                  f"corr(c1,s2)={comp['corr_c1_s2']:+.3f} corr(c1,s1)={comp['corr_c1_s1']:+.3f}",
                  flush=True)
    # controls at a mid scale each family
    A, N = bc_set(251); assert_sidon(A)
    results['controls_BC251'] = control_report(A, N, "BC251")
    A, N = singer_set(127); assert_sidon(A)
    results['controls_Singer127'] = control_report(A, N, "Singer127")
    # kill verdicts
    print("\n--- kill criteria ---")
    for label in ["BC", "Singer"]:
        ps = sorted(results[label].keys(), key=int)
        small, large = results[label][ps[0]], results[label][ps[-1]]
        k1 = (large['D1_min'] >= 0.7 * small['D1_min'] and large['D1_min'] >= 0.10
              and large['D2_min'] >= 0.7 * small['D2_min'] and large['D2_min'] >= 0.10)
        k2 = large['delta_s2_bottom'] >= 0.05 and large['corr_c1_s2'] < 0
        print(f"{label}: K1 {'SURVIVES' if k1 else 'KILLED'} "
              f"(D1min {small['D1_min']:.3f}->{large['D1_min']:.3f}, "
              f"D2min {small['D2_min']:.3f}->{large['D2_min']:.3f}); "
              f"K2 {'SURVIVES' if k2 else 'KILLED'} "
              f"(Delta={large['delta_s2_bottom']:+.3f}, corr={large['corr_c1_s2']:+.3f} at p={ps[-1]})")
        results[label]['K1_survives'] = bool(k1)
        results[label]['K2_survives'] = bool(k2)
    for key in ['controls_BC251', 'controls_Singer127']:
        lf = results[key]['lag_filled']
        print(f"{key}: lag-filled coverage={lf['coverage']:.3f} "
              f"signed_s={lf['signed_s']:+.4f} -> "
              f"{'REJECTED' if lf['signed_s'] < 0 else 'NOT REJECTED (control failure)'}; "
              f"Dcond={lf['Dcond']:+.4f}")
    print("\n--- control rotations: is K2 Sidon-specific? ---")
    results['control_rotations'] = control_rotations()
    print("\n--- missing-lag fraction trend ---")
    results['missing_lag'] = missing_lag_trend()
    import os
    outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json')
    with open(outpath, 'w') as fh:
        json.dump(results, fh, indent=2)
    print("wrote results.json")


def control_rotations():
    """Is K2 compensation Sidon-specific, or placement geometry?
    Same rotation analysis on random and arithmetic sets, same (m,N)."""
    out = {}
    for label, gen, p in [("BC251", bc_set, 251), ("Singer127", singer_set, 127)]:
        A, N = gen(p); m = len(A)
        rng = np.random.default_rng(11)
        R = np.sort(rng.choice(N + 1, size=m, replace=False))
        AP = np.unique(np.round(np.linspace(0, N, m)).astype(np.int64))
        for name, B in [("sidon", A), ("random", R), ("arithmetic", AP)]:
            rows = rotation_stats(B, N, nrot=48)
            comp = tercile_compensation(rows)
            out[f"{label}_{name}"] = comp
            print(f"{label} {name:12s} D1min={comp['D1_min']:.3f} D2min={comp['D2_min']:.3f} "
                  f"s2min={comp['s2_min']:+.3f} Delta={comp['delta_s2_bottom']:+.3f} "
                  f"corr(c1,s2)={comp['corr_c1_s2']:+.3f} corr(c1,s1)={comp['corr_c1_s1']:+.3f}")
    return out

def missing_lag_trend():
    """Missing-lag fraction M_L/L separates Sidon from random, but
    does it have a uniform eta>0?  Min/median over rotations."""
    out = {}
    for label, gen, ps in [("BC", bc_set, [101, 251, 499, 997]),
                           ("Singer", singer_set, [61, 127, 251, 499])]:
        for p in ps:
            A, N = gen(p); m = len(A); M = N + 1
            rng = np.random.default_rng(11)
            R = np.sort(rng.choice(N + 1, size=m, replace=False))
            for name, B in [("sidon", A), ("random", R)]:
                vals = {1.0: [], 2.0: []}
                ind0 = np.zeros(M, dtype=np.int64); ind0[B] = 1
                for t in range(0, M, max(1, M // 24)):
                    C = np.flatnonzero(np.roll(ind0, t))
                    for lam in (1.0, 2.0):
                        L = int(round(lam * N**0.75))
                        n, cov, signed, coll = lag_profile(C, L)
                        vals[lam].append(1 - cov)
                rec = dict(miss1_min=float(min(vals[1.0])),
                           miss1_med=float(np.median(vals[1.0])),
                           miss2_min=float(min(vals[2.0])),
                           miss2_med=float(np.median(vals[2.0])))
                out[f"{label}{p}_{name}"] = rec
                print(f"{label} p={p} {name:6s} missfrac lam1 min={rec['miss1_min']:.4f} "
                      f"med={rec['miss1_med']:.4f} | lam2 min={rec['miss2_min']:.4f} "
                      f"med={rec['miss2_med']:.4f}", flush=True)
    return out

if __name__ == '__main__':
    main()
