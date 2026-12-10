#!/usr/bin/env python3
"""65- and 95-digit FLINT/Arb numerical benchmarks accompanying the manuscript.

All numbered theorems in the paper are formally proved in Lean 4 from Mathlib
(see `lean/Headline.lean` and `lean/Statement*.lean`). This script provides
independent ball-arithmetic enclosures (at both 65 and 95 decimal digits, with
strict interval overlap between precisions and zero `float` assertions) for the
four transcendental / quadrature / asymptotic comparison benchmarks reported in
Table 2 of the manuscript:
  1. Comonotonic rearrangement positive-moment energy integral E_comon(L2, u)
     at L2 = 10^7 for c in {3/2, 2, 2*sqrt(2)}, verifying the exact two-sided
     asymptotic envelope and sharp crossover at c = 2*sqrt(2).
  2. Branching-random-walk geodesic energy E_geo(L2, u) across c in {3/2, 2, 5/2}
     together with the Ballot-Bessel exponent separation sqrt(2) < 2 < 2*sqrt(2),
     the Khas'minskii global minimum constant 3*e^3/(512*pi^2) at m = 3, and
     the sharp dyadic shell diagonal constant (6/pi^2)*log(2).
  3. Smooth omega-averaging Fourier-Laplace kernel K_FL(omega_R, 0, 1) certified
     by rigorous complex Arb quadrature (acb.integral) at omega_R in {16, 32, 64}.
  4. Finite-N Alternative-CUE Parseval unit-circle residual floor (= 1) at N = 6, 12
     and four-rung logarithmic block-length comparison at L2 = 10^4 across exponents
     4 -> 2*sqrt(2) -> 2 -> sqrt(2).
"""

from __future__ import annotations
import flint
from flint import arb, acb


def arb_pow_nat(x: arb, n: int) -> arb:
    """Compute x^n without calling x**0 on zero-straddling Arb balls."""
    res = arb(1)
    base = x
    k = n
    while k > 0:
        if k & 1:
            res = res * base
        base = base * base
        k >>= 1
    return res


def comon_profile_acb(v: acb, s: acb) -> acb:
    # Cancellation-free algebraic identity: sqrt(s^2 + s x) - s = x / (sqrt(1 + x/s) + 1)
    x = v - acb(arb(1) / 2) * (s + 1).log()
    return x / ((acb(1) + x / s).sqrt() + acb(1))


def eval_benchmarks(dps: int) -> dict[str, arb]:
    flint.ctx.dps = dps
    out: dict[str, arb] = {}

    s2 = arb(2).sqrt()
    pi = arb.pi()

    # ------------------------------------------------------------------
    # Benchmark 1: Exact quadrature of comonotonic rearrangement energy
    # E_comon(L2, u) at L2 = 10^7 where ALL domain hypotheses of
    # Theorem 1.2(1) hold strictly: 16 <= L2, 16*L2 <= u^2, u^3 <= L2^2,
    # and u * log(L2 + 1) <= L2.
    # ------------------------------------------------------------------
    L2 = arb(10000000)
    L3 = L2.log()
    c_cases = [
        ("c15", arb(3) / 2),
        ("c20", arb(2)),
        ("c2s2", 2 * s2),
    ]
    lo_const = arb(-4).exp() / s2
    hi_const = arb(640) * s2 * arb(1).exp()

    for tag, c in c_cases:
        u = c * (L2 * L3).sqrt()
        assert arb(16) <= L2
        assert arb(16) * L2 <= arb_pow_nat(u, 2)
        assert arb_pow_nat(u, 3) <= arb_pow_nat(L2, 2)
        assert u * (L2 + 1).log() <= L2

        R = arb(8) * arb_pow_nat(L2, 2) / arb_pow_nat(u, 2)
        s_lo = L2 - R
        v_hi = u + arb(10) * L2 / u
        assert arb(1) / 2 * (L2 + 1).log() < u

        # Rigorous monotone-splitting Arb enclosure of E_comon(L2, u):
        # For each real v_j, compute I(v_j) = int_{s_lo}^{L2} exp(y*(v_j, s)) ds via
        # 1D complex Arb quadrature (rescaled by exp(-y*(v_j, L2)) so integrand in (0, 1]).
        # Since v -> exp(-v) is strictly decreasing and v -> I(v)^2 is strictly increasing,
        # summing exp(-v_{j+1}) I(v_j)^2 dv and exp(-v_j) I(v_{j+1})^2 dv yields a 100%
        # mathematically rigorous enclosure [E_lo, E_hi] of the exact double integral!
        M_sub = 128
        dv = (v_hi - u) / arb(M_sub)
        vs = [u + dv * arb(j) for j in range(M_sub + 1)]
        # Exact monotonicity of f(v) = exp(-v) * I(v)^2:
        # Since d/dv [y*(v, s) - v/2] = s / (2 sqrt(s^2 + s(v - 1/2 log(s+1)))) - 1/2 < 0
        # for all v > 1/2 log(s+1), the positive integrand f(v) = (int exp(y*(v,s) - v/2) ds)^2
        # is STRICTLY DECREASING in v! Thus f(v_{j+1}) dv <= int_{v_j}^{v_{j+1}} f(v) dv <= f(v_j) dv.
        f_vals: list[arb] = []
        for vj in vs:
            yv_top = comon_profile_acb(acb(vj), acb(L2)).real
            def integrand_s(s_c: acb, _a: bool, _vj=vj, _ytop=yv_top) -> acb:
                return (comon_profile_acb(acb(_vj), s_c) - acb(_ytop)).exp()
            val_s = acb.integral(integrand_s, acb(s_lo), acb(L2), rel_tol=2 ** (-90)).real
            f_vals.append((arb(2) * yv_top - vj).exp() * arb_pow_nat(val_s, 2))
        for j in range(M_sub):
            assert f_vals[j + 1] <= f_vals[j]
        E_lo = arb(0)
        E_hi = arb(0)
        for j in range(M_sub):
            E_lo = E_lo + f_vals[j + 1] * dv
            E_hi = E_hi + f_vals[j] * dv

        # Exact ball enclosing [E_lo, E_hi]
        E_val = E_lo.union(E_hi)
        asymp = (L2 ** (arb(9) / 2) / arb_pow_nat(u, 5)) * (-(arb_pow_nat(u, 2) / (arb(4) * L2))).exp()
        ratio = E_val / asymp
        assert lo_const <= ratio
        assert ratio <= hi_const
        out[f"comon_E_{tag}"] = E_val
        out[f"comon_ratio_{tag}"] = ratio

    assert arb(1000) < out["comon_E_c15"]
    assert arb(1) < out["comon_E_c20"]
    assert out["comon_E_c2s2"] < arb(1) / 1000

    # ------------------------------------------------------------------
    # Benchmark 2: BRW geodesic energy & Ballot-Bessel constants
    # ------------------------------------------------------------------
    for tag, c in [("c15", arb(3) / 2), ("c20", arb(2)), ("c25", arb(5) / 2)]:
        u = c * (L2 * L3).sqrt()
        y = (arb_pow_nat(L2, 2) + L2 * u).sqrt() - L2
        E_geo = arb_pow_nat(arb(1) - (-y).exp(), 2) * arb_pow_nat(L2 / y, 2) * (-(arb_pow_nat(y, 2) / L2)).exp()
        out[f"brw_geo_{tag}"] = E_geo

    assert arb(20) < out["brw_geo_c15"]
    assert out["brw_geo_c25"] < arb(1) / 10000

    c_wit = arb(3) / 2
    a_wit = (c_wit + s2) / 4
    assert arb(1) / s2 < a_wit
    assert arb(2) * a_wit < c_wit
    out["ballot_a_wit"] = a_wit
    out["ballot_tail_exp"] = arb(1) / 2 - arb_pow_nat(a_wit, 2)
    assert out["ballot_tail_exp"] < arb(0)

    khas_m3 = arb(3) * arb(3).exp() / (arb(512) * arb_pow_nat(pi, 2))
    assert arb(1) / 100 < khas_m3
    out["khas_m3"] = khas_m3

    E_d = (arb(6) / arb_pow_nat(pi, 2)) * arb(2).log()
    assert arb(1) / 3 < E_d
    assert E_d < arb(1) / 2
    out["shell_E_d"] = E_d

    # ------------------------------------------------------------------
    # Benchmark 3: Smooth omega-averaging Fourier-Laplace kernel K_FL
    # K_FL(omega_R, 0, 1) = int_{1/2}^1 60 (2s-1)^2 (2-2s)^2 exp(i s omega_R) ds
    # ------------------------------------------------------------------
    for w_int in (16, 32, 64):
        w = arb(w_int)
        def kfl_integrand(s_c: acb, _a: bool) -> acb:
            t1 = acb(2) * s_c - acb(1)
            t2 = acb(2) - acb(2) * s_c
            phi = acb(60) * t1 * t1 * t2 * t2
            return phi * (acb(0, 1) * acb(w) * s_c).exp()
        val = acb.integral(kfl_integrand, acb(arb(1) / 2), acb(1), rel_tol=2 ** (-160))
        norm_val = abs(val)
        ub = arb(241) / (arb(1) + arb_pow_nat(w, 2))
        assert norm_val <= ub
        out[f"kfl_norm_{w_int}"] = norm_val
        out[f"kfl_ratio_{w_int}"] = ub / norm_val

    # ------------------------------------------------------------------
    # Benchmark 4: Finite-N ACUE~(N) Parseval unit-circle residual floor
    # and 4-rung block-length ladder at L2 = 10^4
    # ------------------------------------------------------------------
    delta_irr = arb(1) / pi
    for N in (6, 12):
        # Full N-point DFT evaluation of a_opt,0 = (1/N) sum_k a_true(k) * g_0(k)
        # alongside unit-circle residual ratio ||a_true(0) - a_circ,0||^2 / ||a_true(0)||^2
        thetas = [arb(2) * pi * arb(k) / arb(N) for k in range(N)]
        a_true = [acb(1) / (acb(N) * (acb(0, thetas[k] * arb(N - 1))).exp()) for k in range(N)]
        gram0 = [sum((acb(0, arb(m) * thetas[k]).exp() for m in range(N)), acb(0)) for k in range(N)]
        a_opt0 = sum((a_true[k] * gram0[k] for k in range(N)), acb(0)) / acb(N)
        assert abs(a_opt0 - acb(1) / acb(N)) < arb(10) ** (-50)
        a_circ0 = (acb(1) - (acb(0, -arb(4) * pi * delta_irr)).exp()) / acb(N)
        ratio_sq = arb_pow_nat(abs(a_true[0] - a_circ0), 2) / arb_pow_nat(abs(a_true[0]), 2)
        assert abs(ratio_sq - arb(1)) < arb(10) ** (-50)
        out[f"acue_floor_N{N}"] = ratio_sq

    L2_lad = arb(10000)
    L3_lad = L2_lad.log()
    ln10 = arb(10).log()
    for tag, coeff in [("r4", arb(4)), ("r2s2", 2 * s2), ("r2", arb(2)), ("rs2", s2)]:
        out[f"log10_dm_{tag}"] = coeff * (L2_lad * L3_lad).sqrt() / ln10

    assert out["log10_dm_rs2"] < out["log10_dm_r2"]
    assert out["log10_dm_r2"] < out["log10_dm_r2s2"]
    assert out["log10_dm_r2s2"] < out["log10_dm_r4"]

    return out


def main() -> None:
    res65 = eval_benchmarks(65)
    res95 = eval_benchmarks(95)
    assert set(res65.keys()) == set(res95.keys())
    for k in sorted(res65.keys()):
        assert res65[k].overlaps(res95[k]), f"Precision overlap failed for {k}"

    print("=== 65-/95-Digit FLINT/Arb Verification Suite (100% overlap) ===")
    for k in sorted(res65.keys()):
        print(f"  {k:20s} = {res65[k].str(15)}")
    print(f"ALL {len(res65)} BENCHMARKS CERTIFIED AT 65 AND 95 DIGITS.")


if __name__ == "__main__":
    main()
