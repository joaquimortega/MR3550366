# Blueprint
Formalization of C. Beltrán, J. Marzo, J. Ortega-Cerdà, *Energy and discrepancy of rotationally invariant determinantal point processes
in high dimensional spheres*, J. Complexity 37 (2016) 76–109. Namespace `HarmonicEnsemble`.

| Document | Lean files | Content of the paper |
|---|---|---|
| A_zonal | `Zonal` | Lemma 1, (7), rotation invariance |
| B_kernels | `Kernel/Reproducing`, `Kernel/Projection`, `Isotropic/Kernel` | §1.3, Definition 1, (13)–(15) |
| C_dpp | `Dpp` | Proposition 1, Corollary 1, (34) |
| D_integrals | `Special/Gamma`, `Special/JacobiIntegral`, `Special/ContinuousEnergy` | (5), (6), (11), (22), Lemma 2 |
| E_limits | `Special/HypergeometricLimit`, `Special/MehlerHeine`, `Special/BesselLimit` | (3), Remark 2, Propositions 5, 6, 7, Corollary 7 |
| F_jacobi | `Special/JacobiBounds` | Lemma 4, what is used of (2) |
| G_energy | `Energy/{Harmonic,Asymptotic,Logarithmic,Singular}` | Theorems 1–4, Corollaries 2–4 |
| H_isotropic | `Isotropic/{Energy,Optimal}` | Theorems 5–7, Remarks 3–5, Lemma 3, Corollary 8 |
| I_linear | `Linear/{CapVariance,Discrepancy,Smooth}` | Propositions 2, 3, Corollary 5 |
| J_separation | `Separation` | Proposition 4, Corollary 6 |

Imports: `Defs` → `Sphere/*` (vendored, proved) → `Zonal` → `Kernel/*`, `Dpp`, `Special/*` → `Energy/*`, `Isotropic/*`, `Linear/*`, `Separation`.
Notation: `a = d/2`, `b = d/2 - 1` (`= 1+λ, λ`), `P_L = jacobiPoly d L`, `n = π_L = dimPoly d L`, `κ = ω_{d-1}/ω_d = sphereArea (d-1) / sphereArea d`,
`w(t) = (1-t²)^{d/2-1}`, `μ = normSurface d`, `⟨x,y⟩ = sphInner x y`.
Not formalized: the asymptotic formula (2) with its phase (only its mean value is used, see F), (9), (10), Table 1, the figures and the other
results quoted for context, and Conjecture 1.
