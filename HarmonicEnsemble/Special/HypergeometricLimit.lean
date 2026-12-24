/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Special.JacobiIntegral
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation

/-!
# The function `F_L(s)` and its limit

Remark 2, Propositions 5 and 7 and Corollary 7 of the paper. The limit of `F_L(s)` is proved by
dominated convergence, with the bound (20) of Proposition 5.
-/

public section

open Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The quotient of (20). -/
@[expose] noncomputable def hypRatio (d L : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (-(L : ℝ)) * (ascPochhammer ℝ k).eval ((d : ℝ) + L) /
    ((ascPochhammer ℝ k).eval (d - s / 2 + L) * (ascPochhammer ℝ k).eval (-s / 2 - L))

/-- **Remark 2.** `F_L(s)` is a finite sum. -/
theorem hypF_eq_sum (d L : ℕ) (s : ℝ) : hypF d L s = ∑ k ∈ Finset.range (L + 1),
    hypRatio d L s k * ((ascPochhammer ℝ k).eval (((d : ℝ) - s) / 2) *
      (ascPochhammer ℝ k).eval (-s / 2) /
        ((ascPochhammer ℝ k).eval ((d : ℝ) / 2 + 1) * k.factorial)) := by
  sorry

/-- **Remark 2.** `F_L(0) = 1`. -/
theorem hypF_zero (d L : ℕ) : hypF d L 0 = 1 := by
  sorry

/-- **Remark 2.** `F_L(d) = 1`. -/
theorem hypF_self (d L : ℕ) : hypF d L d = 1 := by
  sorry

/-- **Proposition 5**, the inequality (20). -/
theorem hypRatio_mem_Ioc {L k : ℕ} (hk : k ≤ L) {s : ℝ} (hs : 0 < s) (hsd : s ≤ d) :
    hypRatio d L s k ∈ Ioc 0 1 := by
  sorry

/-- **Proposition 5**, the monotonicity in `k`. -/
theorem hypRatio_succ_lt {L k : ℕ} (hk : k < L) {s : ℝ} (hs : 0 < s) (hsd : s ≤ d) :
    hypRatio d L s (k + 1) < hypRatio d L s k := by
  sorry

/-- The quotient (20) tends to `1` when `L → ∞`. -/
theorem tendsto_hypRatio (d k : ℕ) (s : ℝ) :
    Tendsto (fun L ↦ hypRatio d L s k) atTop (𝓝 1) := by
  sorry

/-- The theorem of Gauss on `₂F₁(a, b; c; 1)`. -/
theorem genHypergeometric_gauss {a b c : ℝ} (hc : 0 < c) (hab : 0 < c - a - b) :
    genHypergeometric [a, b] [c] 1 =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  sorry

/-- The value of `₂F₁((d-s)/2, -s/2; d/2+1; 1)`. -/
theorem genHypergeometric_limit_eq (d : ℕ) {s : ℝ} (hs : -1 < s) :
    genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1 =
      Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s) /
        (Real.Gamma (1 + s / 2) * Real.Gamma (1 + (d + s) / 2)) := by
  sorry

/-- The inequalities after Proposition 5: `₂F₁((d-s)/2, -s/2; d/2+1; 1) ≤ F_L(s) ≤ 1` for
`0 < s < 2`. -/
theorem hypF_mem_Icc (L : ℕ) {s : ℝ} (hs : 0 < s) (hs2 : s < 2)
    (hsd : s ≤ d) :
    hypF d L s ∈ Icc (genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1) 1 := by
  sorry

/-- **Corollary 7.** -/
theorem tendsto_hypF {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun L ↦ hypF d L s) atTop
      (𝓝 (genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1)) := by
  sorry

/-- The derivative of `F_L` at `s = d`. -/
theorem hasDerivAt_hypF_self (hd : 1 ≤ d) (L : ℕ) :
    HasDerivAt (hypF d L) (-(1 / 2) * ∑ k ∈ Finset.Icc 1 L, hypRatio d L d k *
      ((ascPochhammer ℝ k).eval (-(d : ℝ) / 2) /
        ((ascPochhammer ℝ k).eval ((d : ℝ) / 2 + 1) * k))) d := by
  sorry

/-- The derivative of `F_L` at `s = 0`. -/
theorem hasDerivAt_hypF_zero (hd : 1 ≤ d) (L : ℕ) :
    HasDerivAt (hypF d L)
      (-((d : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 L, 1 / ((k : ℝ) * (d + 2 * k))) 0 := by
  sorry

/-- **Proposition 7**, the last two equalities: the derivative of
`₂F₁((d-s)/2, -s/2; d/2+1; 1)` at `s = d`. -/
theorem hasDerivAt_genHypergeometric_self (hd : 1 ≤ d) :
    HasDerivAt
      (fun s : ℝ ↦ genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1)
      (1 / 2 * (Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1))) d := by
  sorry

/-- **Proposition 7**, the series. -/
theorem hasSum_deriv_genHypergeometric_self (hd : 1 ≤ d) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ (k + 1)).eval (-(d : ℝ) / 2) /
        (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) * (1 / ((k : ℝ) + 1)))
      (-(Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1))) := by
  sorry

/-- **Proposition 7**, the limit. -/
theorem tendsto_deriv_hypF_self (hd : 1 ≤ d) :
    Tendsto (fun L ↦ deriv (hypF d L) d) atTop
      (𝓝 (1 / 2 * (Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)))) := by
  sorry

end HarmonicEnsemble
