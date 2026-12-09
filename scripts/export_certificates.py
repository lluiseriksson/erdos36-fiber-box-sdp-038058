"""Offline generator (uses numpy/scipy) that exports 100%-exact-integer JSON.gz
certificates for Regime 0 (N=640) and Regime 1 (N=240) to be verified by the
zero-float pure-stdlib verify_zero_float.py."""
import gzip, json, time
from pathlib import Path
import numpy as np
from scipy.linalg import toeplitz

BASE = Path("/srv/work/lenovo-dell/hilo1-cycle36-erdos36")
DATA = BASE / "paper_pack" / "data"

def pack_lower_tri_int(L_int):
    d = L_int.shape[0]
    return [[int(L_int[i, j]) for j in range(i + 1)] for i in range(d)]

def build_and_factor_float(N, nu_num, wm_num, kap_num, mu_num, Q_param,
                           eta_num=None, gam_num=None, alp_num=None,
                           shift_num=0, L_scale=10**12):
    """Build exact unprojected matrices (scaled by 1/Q_param) in float64 to compute
    the Cholesky factor L of (S + 0.5*shift*I), then round L to L_scale."""
    M = N + 1; d_o = N // 2; m_w = d_o + 1
    D = 2.0 / N
    nu = np.array(nu_num, dtype=np.float64) / Q_param
    wm = np.array(wm_num, dtype=np.float64) / Q_param
    kap = kap_num / Q_param
    mu = mu_num / Q_param
    sh = shift_num / Q_param

    row0 = np.zeros(M); row0[0] = D * nu[0]; row0[1:] = 0.5 * D * nu[1:]
    K = toeplitz(row0)
    B_e = np.zeros((M, m_w))
    for j in range(d_o): B_e[j, j] = 1.0; B_e[N - j, j] = 1.0
    B_e[d_o, d_o] = 1.0
    B_o = np.zeros((M, d_o))
    for j in range(d_o): B_o[j, j] = 1.0; B_o[N - j, j] = -1.0

    diag_e = np.array([2.0 * wm[j] for j in range(d_o)] + [wm[d_o]])
    e_sum = np.array([2.0] * d_o + [1.0])
    S_e = np.diag(diag_e) + mu * np.outer(e_sum, e_sum) - B_e.T @ K @ B_e

    diag_o = np.array([2.0 * wm[j] for j in range(d_o)])
    x_vec = D * (np.arange(M, dtype=float) - N / 2.0)
    dx_o = B_o.T @ (D * x_vec)
    S_o = np.diag(diag_o) + kap * np.outer(dx_o, dx_o) - B_o.T @ K @ B_o

    # Half-shift inside L! Note: shifting wm by +sh adds +2*sh to diag_e[:d_o], +sh to diag_e[d_o], +2*sh to diag_o!
    add_e = np.array([2.0 * sh] * d_o + [sh])
    add_o = np.array([2.0 * sh] * d_o)
    L_e = np.linalg.cholesky(S_e + 0.5 * np.diag(add_e))
    L_e_int = np.rint(L_e * L_scale).astype(object)
    # Wait: use python ints via round!
    L_e_list = [[int(round(float(L_e[i, j]) * L_scale)) for j in range(i + 1)] for i in range(m_w)]

    if eta_num is not None:
        eta = np.array(eta_num, dtype=np.float64) / Q_param
        gam = gam_num / Q_param
        alp = alp_num / Q_param
        def t1(q):
            if 1 <= q <= N - 1: return 1.0
            if q == 0 or q == N: return 0.5
            return 0.0
        ell_full = np.zeros(M)
        for k in range(1, M):
            if eta[k] == 0.0: continue
            for p in range(M):
                ell_full[p] += eta[k] * 0.5 * D * (t1(p - k) - t1(p + k))
        ell_o = B_o.T @ ell_full
        d_s = d_o + 1
        S_s = np.zeros((d_s, d_s))
        S_s[0, 0] = gam
        S_s[0, 1:] = 0.5 * (ell_o - alp * dx_o)
        S_s[1:, 0] = S_s[0, 1:]
        S_s[1:, 1:] = S_o
        add_s = np.array([sh] + [2.0 * sh] * d_o)
        L_s = np.linalg.cholesky(S_s + 0.5 * np.diag(add_s))
        L_s_list = [[int(round(float(L_s[i, j]) * L_scale)) for j in range(i + 1)] for i in range(d_s)]
        return L_e_list, L_s_list
    else:
        L_o = np.linalg.cholesky(S_o + 0.5 * np.diag(add_o))
        L_o_list = [[int(round(float(L_o[i, j]) * L_scale)) for j in range(i + 1)] for i in range(d_o)]
        return L_e_list, L_o_list

t0 = time.time()
Q_param = 10**12
L_scale = 10**12

# --- Regime 0 (N = 640) ---
w0 = np.load(BASE / "witness_clean_N640.npz")
N0 = int(w0["N"])
nu0_num = [max(0, int(round(float(v) * Q_param))) for v in w0["nu"]]
diff0 = Q_param - sum(nu0_num)
# Absorb rounding diff into the largest entry so sum(nu0_num) == Q_param exactly!
k_peak0 = int(np.argmax(nu0_num))
nu0_num[k_peak0] += diff0
assert sum(nu0_num) == Q_param and all(v >= 0 for v in nu0_num)

shift0 = 5000  # 5000 / 10^12 = 5e-9! Total cost on box_sum=160 is only 8e-7!
wm0_raw = [max(0, int(round(float(v) * Q_param))) for v in w0["w_m"]]
wm0_num = [v + shift0 for v in wm0_raw]
kap0_num = int(round(float(w0["kappa"]) * Q_param))
mu0_num = 10 * Q_param  # mu = 10 exactly!

# Compute L on raw + 0.5*shift0 (which equals wm0_num - 0.5*shift0)!
Le0, Lo0 = build_and_factor_float(N0, nu0_num, wm0_raw, kap0_num, mu0_num, Q_param,
                                  shift_num=shift0, L_scale=L_scale)
cert0 = {
    "name": "regime0_symmetric_N640",
    "N": N0,
    "Q_param": Q_param,
    "L_scale": L_scale,
    "s_lo_num": 0, "s_lo_den": 1,
    "s_hi_num": 1, "s_hi_den": 300,
    "nu_num": nu0_num,
    "w_m_num": wm0_num,
    "kappa_num": kap0_num,
    "mu_num": mu0_num,
    "L_even": Le0,
    "L_odd": Lo0,
}
with gzip.open(DATA / "cert_regime0_N640.json.gz", "wt", encoding="utf-8") as f:
    json.dump(cert0, f, separators=(",", ":"))
print(f"Exported cert_regime0_N640.json.gz ({(DATA/'cert_regime0_N640.json.gz').stat().st_size} B) in {time.time()-t0:.2f}s")

# --- Regime 1 (N = 240) ---
t1_start = time.time()
w1 = np.load(BASE / "witness_r1_newton_N240.npz")
N1 = int(w1["N"])
nu1_num = [max(0, int(round(float(v) * Q_param))) for v in w1["nu_e"]]
eta1_num = [int(round(float(v) * Q_param)) for v in w1["eta"]]
# Clamp |eta1_num[k]| <= nu1_num[k] strictly!
for k in range(N1 + 1):
    if abs(eta1_num[k]) > nu1_num[k]:
        eta1_num[k] = nu1_num[k] if eta1_num[k] > 0 else -nu1_num[k]
eta1_num[0] = 0
diff1 = Q_param - sum(nu1_num)
k_peak1 = int(np.argmax(nu1_num))
nu1_num[k_peak1] += diff1
assert sum(nu1_num) == Q_param and all(abs(eta1_num[k]) <= nu1_num[k] for k in range(N1 + 1))

shift1 = 5000  # 5e-9!
wm1_raw = [max(0, int(round(float(v) * Q_param))) for v in w1["w_m"]]
wm1_num = [v + shift1 for v in wm1_raw]
kap1_num = int(round(float(w1["kappa"]) * Q_param))
gam1_raw = int(round(float(w1["gamma"]) * Q_param))
gam1_num = gam1_raw + shift1
alp1_num = int(round(float(w1["alpha"]) * Q_param))
mu1_num = 10 * Q_param

Le1, Ls1 = build_and_factor_float(N1, nu1_num, wm1_raw, kap1_num, mu1_num, Q_param,
                                  eta_num=eta1_num, gam_num=gam1_raw, alp_num=alp1_num,
                                  shift_num=shift1, L_scale=L_scale)
cert1 = {
    "name": "regime1_asymmetric_N240",
    "N": N1,
    "Q_param": Q_param,
    "L_scale": L_scale,
    "s_lo_num": 1, "s_lo_den": 300,
    "s_hi_num": 11, "s_hi_den": 50,
    "nu_num": nu1_num,
    "eta_num": eta1_num,
    "w_m_num": wm1_num,
    "kappa_num": kap1_num,
    "gamma_num": gam1_num,
    "alpha_num": alp1_num,
    "mu_num": mu1_num,
    "L_even": Le1,
    "L_schur": Ls1,
}
with gzip.open(DATA / "cert_regime1_N240.json.gz", "wt", encoding="utf-8") as f:
    json.dump(cert1, f, separators=(",", ":"))
print(f"Exported cert_regime1_N240.json.gz ({(DATA/'cert_regime1_N240.json.gz').stat().st_size} B) in {time.time()-t1_start:.2f}s")
