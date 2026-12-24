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

## Implementation notes

* Summability comes from the theorem of Gauss of Tau Ceti, not from the asymptotics of `Γ`.
* The terms of the series of Proposition 7 are bounded by `(d/2)/(k+1)²`, weaker than the decay
  stated in the paper and enough here. The series is differentiated at `s = d` through the
  difference quotients, which are dominated on `[d - 1/2, d]` by a series `₂F₁(5/4, 1; 3; 1)`.
* NOTEBOOK: in the proof of Proposition 7 the paper has `πk^d` where the asymptotics of the product
  of the values of `Γ` is `πk^{d+1}`, and a factor `-1/2` is missing.
-/

public section

open Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The quotient of (20). -/
@[expose] noncomputable def hypRatio (d L : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (-(L : ℝ)) * (ascPochhammer ℝ k).eval ((d : ℝ) + L) /
    ((ascPochhammer ℝ k).eval (d - s / 2 + L) * (ascPochhammer ℝ k).eval (-s / 2 - L))

/-- The term of `₂F₁((d-s)/2, -s/2; d/2+1; 1)`. -/
private noncomputable def limTerm (d : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (((d : ℝ) - s) / 2) * (ascPochhammer ℝ k).eval (-s / 2) /
    ((ascPochhammer ℝ k).eval ((d : ℝ) / 2 + 1) * k.factorial)

private lemma hypF_eq_sum_limTerm (d L : ℕ) (s : ℝ) :
    hypF d L s = ∑ k ∈ Finset.range (L + 1), hypRatio d L s k * limTerm d s k := by
  rw [hypF, genHypergeometric_neg_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hypRatio, limTerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    one_pow, mul_one]
  ring

/-- **Remark 2.** `F_L(s)` is a finite sum. -/
theorem hypF_eq_sum (d L : ℕ) (s : ℝ) : hypF d L s = ∑ k ∈ Finset.range (L + 1),
    hypRatio d L s k * ((ascPochhammer ℝ k).eval (((d : ℝ) - s) / 2) *
      (ascPochhammer ℝ k).eval (-s / 2) /
        ((ascPochhammer ℝ k).eval ((d : ℝ) / 2 + 1) * k.factorial)) := by
  exact hypF_eq_sum_limTerm d L s

private lemma ascPochhammer_eval_zero_of_pos {k : ℕ} (hk : k ≠ 0) :
    (ascPochhammer ℝ k).eval 0 = 0 := by
  rw [ascPochhammer_eval_zero, ite_eq_right hk]

private lemma hypF_eq_one {d L : ℕ} {s : ℝ}
    (h : ∀ k, k ≠ 0 → limTerm d s k = 0) : hypF d L s = 1 := by
  rw [hypF_eq_sum_limTerm, Finset.sum_eq_single 0]
  · simp [hypRatio, limTerm]
  · intro k _ hk
    rw [h k hk, mul_zero]
  · simp

/-- **Remark 2.** `F_L(0) = 1`. -/
theorem hypF_zero (d L : ℕ) : hypF d L 0 = 1 := by
  refine hypF_eq_one fun k hk ↦ ?_
  simp [limTerm, ascPochhammer_eval_zero_of_pos hk]

/-- **Remark 2.** `F_L(d) = 1`. -/
theorem hypF_self (d L : ℕ) : hypF d L d = 1 := by
  refine hypF_eq_one fun k hk ↦ ?_
  simp [limTerm, ascPochhammer_eval_zero_of_pos hk]

/-- The quotient of two consecutive values of (20). -/
private lemma hypRatio_succ (d L : ℕ) (s : ℝ) (k : ℕ) :
    hypRatio d L s (k + 1) = hypRatio d L s k *
      ((-(L : ℝ) + k) * ((d : ℝ) + L + k) /
        (((d : ℝ) - s / 2 + L + k) * (-s / 2 - L + k))) := by
  simp only [hypRatio, ascPochhammer_succ_eval]
  rw [div_mul_div_comm]
  ring

private lemma hypRatio_zero (d L : ℕ) (s : ℝ) : hypRatio d L s 0 = 1 := by
  simp [hypRatio]

private lemma hypRatio_factor_mem {d L k : ℕ} (hk : k < L) {s : ℝ} (hs : 0 < s)
    (hsd : s ≤ d) :
    (-(L : ℝ) + k) * ((d : ℝ) + L + k) /
      (((d : ℝ) - s / 2 + L + k) * (-s / 2 - L + k)) ∈ Ioo (0 : ℝ) 1 := by
  have hkL : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < (L : ℝ) - k := by linarith
  have h2 : 0 < (d : ℝ) + L + k := by linarith
  have h3 : 0 < (d : ℝ) - s / 2 + L + k := by linarith
  have h4 : 0 < (L : ℝ) + s / 2 - k := by linarith
  have heq : (-(L : ℝ) + k) * ((d : ℝ) + L + k) /
      (((d : ℝ) - s / 2 + L + k) * (-s / 2 - L + k)) =
      ((L : ℝ) - k) * ((d : ℝ) + L + k) /
        (((d : ℝ) - s / 2 + L + k) * ((L : ℝ) + s / 2 - k)) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [heq]
  refine ⟨div_pos (mul_pos h1 h2) (mul_pos h3 h4), ?_⟩
  rw [div_lt_one (mul_pos h3 h4)]
  have h5 : 0 < s / 2 * ((d : ℝ) + 2 * k - s / 2) := mul_pos (by linarith) (by linarith)
  linear_combination h5

/-- **Proposition 5**, the inequality (20). -/
theorem hypRatio_mem_Ioc {L k : ℕ} (hk : k ≤ L) {s : ℝ} (hs : 0 < s) (hsd : s ≤ d) :
    hypRatio d L s k ∈ Ioc 0 1 := by
  induction k with
  | zero => simp [hypRatio_zero]
  | succ k ih =>
    have h := ih (by omega)
    have hr := hypRatio_factor_mem (d := d) (L := L) (k := k) (by omega) hs hsd
    rw [hypRatio_succ]
    exact ⟨mul_pos h.1 hr.1, (mul_le_mul h.2 hr.2.le hr.1.le zero_le_one).trans_eq (mul_one 1)⟩

/-- **Proposition 5**, the monotonicity in `k`. -/
theorem hypRatio_succ_lt {L k : ℕ} (hk : k < L) {s : ℝ} (hs : 0 < s) (hsd : s ≤ d) :
    hypRatio d L s (k + 1) < hypRatio d L s k := by
  rw [hypRatio_succ]
  exact mul_lt_of_lt_one_right (hypRatio_mem_Ioc hk.le hs hsd).1
    (hypRatio_factor_mem hk hs hsd).2

private lemma tendsto_add_div_add (a b : ℝ) :
    Tendsto (fun L : ℕ ↦ ((L : ℝ) + a) / ((L : ℝ) + b)) atTop (𝓝 1) := by
  have hb : Tendsto (fun L : ℕ ↦ (L : ℝ) + b) atTop atTop :=
    tendsto_atTop_add_const_right _ b tendsto_natCast_atTop_atTop
  have h : Tendsto (fun L : ℕ ↦ 1 + (a - b) / ((L : ℝ) + b)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hb)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with L hL
  rw [one_add_div hL.ne']
  ring

/-- The quotient (20) tends to `1` when `L → ∞`. -/
theorem tendsto_hypRatio (d k : ℕ) (s : ℝ) :
    Tendsto (fun L ↦ hypRatio d L s k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [hypRatio_zero]
  | succ k ih =>
    simp only [hypRatio_succ]
    have h1 := tendsto_add_div_add (-(k : ℝ)) (s / 2 - k)
    have h2 := tendsto_add_div_add ((d : ℝ) + k) ((d : ℝ) - s / 2 + k)
    have h := ih.mul (h1.mul h2)
    simp only [mul_one] at h
    refine h.congr fun L ↦ ?_
    rw [div_mul_div_comm]
    congr 1
    rw [← neg_div_neg_eq ((-(L : ℝ) + k) * ((d : ℝ) + L + k))]
    congr 1 <;> ring

/-- The theorem of Gauss for the real series. -/
private lemma hasSum_gauss {a b c : ℝ} (hc : 0 < c) (hab : 0 < c - a - b) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b /
        ((ascPochhammer ℝ k).eval c * k.factorial))
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  have h := (Complex.hasSum_coeff_regularizedGaussHGFunSeries_one (a := (a : ℂ))
    (b := (b : ℂ)) (c := (c : ℂ)) (by simpa using hab)).mul_left (Complex.Gamma c)
  have hcast (x : ℝ) (k : ℕ) : (ascPochhammer ℂ k).eval (x : ℂ) =
      (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) := by
    rw [← ascPochhammer_map Complex.ofRealHom, Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom x
  rw [← Complex.hasSum_ofReal]
  have hval : ((Real.Gamma c * Real.Gamma (c - a - b) /
      (Real.Gamma (c - a) * Real.Gamma (c - b)) : ℝ) : ℂ) =
      Complex.Gamma c * (Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b))) := by
    simp only [← Complex.ofReal_sub, Complex.Gamma_ofReal]
    push_cast
    ring
  rw [hval]
  refine h.congr_fun fun k ↦ ?_
  have hΓ : Real.Gamma (c + k) = (ascPochhammer ℝ k).eval c * Real.Gamma c :=
    Gamma_add_natCast
      (fun m hm ↦ by linarith [m.cast_nonneg (α := ℝ)]) k
  have hΓ' : Complex.Gamma ((c : ℂ) + k) =
      (((ascPochhammer ℝ k).eval c : ℝ) : ℂ) * Complex.Gamma c := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal, hΓ,
      Complex.Gamma_ofReal, Complex.ofReal_mul]
  have hΓ0 : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hc)
  have hP : (((ascPochhammer ℝ k).eval c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ascPochhammer_pos k c hc).ne'
  rw [Complex.regularizedGaussHGFunSeries, Complex.regularizedHGFunSeries_coeff,
    Complex.regularizedHGFunCoeff]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, hcast, hΓ']
  push_cast
  field_simp

/-- The theorem of Gauss on `₂F₁(a, b; c; 1)`. -/
theorem genHypergeometric_gauss {a b c : ℝ} (hc : 0 < c) (hab : 0 < c - a - b) :
    genHypergeometric [a, b] [c] 1 =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  rw [genHypergeometric, ← (hasSum_gauss hc hab).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_pow, mul_one]
  ring

/-- The value of `₂F₁((d-s)/2, -s/2; d/2+1; 1)`. -/
theorem genHypergeometric_limit_eq (d : ℕ) {s : ℝ} (hs : -1 < s) :
    genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1 =
      Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s) /
        (Real.Gamma (1 + s / 2) * Real.Gamma (1 + (d + s) / 2)) := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [genHypergeometric_gauss (by linarith) (by linarith)]
  congr 2
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

private lemma genHypergeometric_eq_tsum_limTerm (d : ℕ) (s : ℝ) :
    genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1 =
      ∑' k, limTerm d s k := by
  refine tsum_congr fun k ↦ ?_
  simp only [limTerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_pow,
    mul_one]
  ring

private lemma summable_limTerm (d : ℕ) {s : ℝ} (hs : -1 < s) : Summable (limTerm d s) := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact (hasSum_gauss (a := ((d : ℝ) - s) / 2) (b := -s / 2) (c := (d : ℝ) / 2 + 1)
    (by linarith) (by linarith)).summable

private lemma ascPochhammer_eval_nonneg' {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (add_nonneg hx k.cast_nonneg)

private lemma ascPochhammer_succ_eval_left (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval x = x * (ascPochhammer ℝ k).eval (x + 1) := by
  simp [ascPochhammer_succ_left, Polynomial.eval_comp]

private lemma limTerm_nonpos {d : ℕ} {s : ℝ} (hs : 0 < s) (hs2 : s < 2) (hsd : s ≤ d) (k : ℕ) :
    limTerm d s (k + 1) ≤ 0 := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (ascPochhammer ℝ (k + 1)).eval (-s / 2) ≤ 0 := by
    rw [ascPochhammer_succ_eval_left]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (ascPochhammer_eval_nonneg' (by linarith) k)
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (ascPochhammer_eval_nonneg' (by linarith) _) h1) (mul_nonneg
    (ascPochhammer_eval_nonneg' (by linarith) _) (Nat.cast_nonneg _))

/-- The inequalities after Proposition 5: `₂F₁((d-s)/2, -s/2; d/2+1; 1) ≤ F_L(s) ≤ 1` for
`0 < s < 2`. -/
theorem hypF_mem_Icc (L : ℕ) {s : ℝ} (hs : 0 < s) (hs2 : s < 2)
    (hsd : s ≤ d) :
    hypF d L s ∈ Icc (genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1) 1 := by
  have hsum : Summable (limTerm d s) := summable_limTerm d (by linarith)
  have h0 : limTerm d s 0 = 1 := by simp [limTerm]
  have hnp (k : ℕ) : limTerm d s (k + 1) ≤ 0 := limTerm_nonpos hs hs2 hsd k
  rw [genHypergeometric_eq_tsum_limTerm, hypF_eq_sum_limTerm]
  constructor
  · have htail : ∑' i, limTerm d s (i + (L + 1)) ≤ 0 := tsum_nonpos fun i ↦ hnp (i + L)
    have hsplit := hsum.sum_add_tsum_nat_add (L + 1)
    have hle : ∑ k ∈ Finset.range (L + 1), limTerm d s k ≤
        ∑ k ∈ Finset.range (L + 1), hypRatio d L s k * limTerm d s k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hr := hypRatio_mem_Ioc (Finset.mem_range_succ_iff.1 hk) hs hsd
      cases k with
      | zero => simp [hypRatio_zero]
      | succ k => exact le_mul_of_le_one_left (hnp k) hr.2
    linarith
  · rw [Finset.sum_range_succ', hypRatio_zero, h0, one_mul]
    refine add_le_of_nonpos_left (Finset.sum_nonpos fun k hk ↦ ?_)
    have hr := hypRatio_mem_Ioc (L := L) (k := k + 1) (by simp at hk; omega) hs hsd
    exact mul_nonpos_of_nonneg_of_nonpos hr.1.le (hnp k)

/-- **Corollary 7.** -/
theorem tendsto_hypF {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun L ↦ hypF d L s) atTop
      (𝓝 (genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1)) := by
  rw [genHypergeometric_eq_tsum_limTerm]
  have heq (L : ℕ) : hypF d L s =
      ∑' k, if k ≤ L then hypRatio d L s k * limTerm d s k else 0 := by
    rw [hypF_eq_sum_limTerm, tsum_eq_sum (s := Finset.range (L + 1))]
    · exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left (Finset.mem_range_succ_iff.1 hk)).symm
    · exact fun k hk ↦ ite_eq_right (by simpa [Finset.mem_range_succ_iff] using hk)
  simp only [heq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ |limTerm d s k|)
    (summable_limTerm d (by linarith)).abs (fun k ↦ ?_) (Eventually.of_forall fun L k ↦ ?_)
  · have h := (tendsto_hypRatio d k s).mul_const (limTerm d s k)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with L hL using (ite_eq_left hL).symm
  · split_ifs with h
    · have hr := hypRatio_mem_Ioc h hs hsd.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2
    · simp

private lemma hasDerivAt_ascPochhammer_succ_zero (k : ℕ) :
    HasDerivAt (fun x : ℝ ↦ (ascPochhammer ℝ (k + 1)).eval x) k.factorial 0 := by
  simp only [ascPochhammer_succ_eval_left]
  have h : DifferentiableAt ℝ (fun x : ℝ ↦ (ascPochhammer ℝ k).eval (x + 1)) 0 := by
    fun_prop
  refine ((hasDerivAt_id (0 : ℝ)).mul h.hasDerivAt).congr_deriv ?_
  simp [ascPochhammer_eval_one]

/-- The derivative of `(x(s))_{k+1} g(s)` at a point where `x` vanishes. -/
private lemma hasDerivAt_ascPochhammer_mul {x g : ℝ → ℝ} {x' s₀ : ℝ} (k : ℕ)
    (hx : HasDerivAt x x' s₀) (h0 : x s₀ = 0) (hg : DifferentiableAt ℝ g s₀) :
    HasDerivAt (fun s ↦ (ascPochhammer ℝ (k + 1)).eval (x s) * g s)
      (k.factorial * x' * g s₀) s₀ := by
  have h1 := (h0 ▸ hasDerivAt_ascPochhammer_succ_zero k).comp s₀ hx
  refine (h1.mul hg.hasDerivAt).congr_deriv ?_
  simp [h0]

private lemma ascPochhammer_eval_ne_zero_of_add_neg {x : ℝ} {k : ℕ}
    (h : ∀ i < k, x + i < 0) : (ascPochhammer ℝ k).eval x ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (ih fun i hi ↦ h i (by omega)) (h k (by omega)).ne

private lemma hypRatio_den_ne_zero {d L k : ℕ} (hd : 1 ≤ d) (hk : k ≤ L) {s : ℝ}
    (hs : 0 ≤ s) (hsd : s ≤ d) :
    (ascPochhammer ℝ k).eval ((d : ℝ) - s / 2 + L) *
      (ascPochhammer ℝ k).eval (-s / 2 - L) ≠ 0 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine mul_ne_zero (ascPochhammer_pos _ _ (by linarith)).ne'
    (ascPochhammer_eval_ne_zero_of_add_neg fun i hi ↦ ?_)
  have : (i : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : i + 1 ≤ L)
  linarith

private lemma differentiableAt_hypRatio {d L k : ℕ} (hd : 1 ≤ d) (hk : k ≤ L) {s : ℝ}
    (hs : 0 ≤ s) (hsd : s ≤ d) : DifferentiableAt ℝ (fun s ↦ hypRatio d L s k) s := by
  unfold hypRatio
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (hypRatio_den_ne_zero hd hk hs hsd)

private lemma sum_range_succ_eq_sum_Icc (f g : ℕ → ℝ) (L : ℕ) (h0 : f 0 = 0)
    (h : ∀ k, k + 1 ≤ L → f (k + 1) = g (k + 1)) :
    ∑ k ∈ Finset.range (L + 1), f k = ∑ k ∈ Finset.Icc 1 L, g k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, zero_add,
    zero_add, Finset.Ico_add_one_right_eq_Icc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact h m h2

/-- The derivative of `F_L` at `s = d`. -/
theorem hasDerivAt_hypF_self (hd : 1 ≤ d) (L : ℕ) :
    HasDerivAt (hypF d L) (-(1 / 2) * ∑ k ∈ Finset.Icc 1 L, hypRatio d L d k *
      ((ascPochhammer ℝ k).eval (-(d : ℝ) / 2) /
        ((ascPochhammer ℝ k).eval ((d : ℝ) / 2 + 1) * k))) d := by
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set f' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -(1 / 2) * (hypRatio d L d k *
    ((ascPochhammer ℝ k).eval (-(d : ℝ) / 2) /
      ((ascPochhammer ℝ k).eval ((d : ℝ) / 2 + 1) * k))) with hf'
  have hterm : ∀ k ∈ Finset.range (L + 1),
      HasDerivAt (fun s ↦ hypRatio d L s k * limTerm d s k) (f' k) d := by
    intro k hk
    have hkL := Finset.mem_range_succ_iff.1 hk
    cases k with
    | zero => simpa [hf', hypRatio_zero, limTerm] using hasDerivAt_const (d : ℝ) (1 : ℝ)
    | succ k =>
      have hx : HasDerivAt (fun s : ℝ ↦ ((d : ℝ) - s) / 2) (-1 / 2) d :=
        ((hasDerivAt_id (d : ℝ)).const_sub _).div_const 2
      set g : ℝ → ℝ := fun s ↦ hypRatio d L s (k + 1) * ((ascPochhammer ℝ (k + 1)).eval (-s / 2) /
        ((ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) * (k + 1).factorial)) with hg
      have hgd : DifferentiableAt ℝ g d :=
        (differentiableAt_hypRatio hd hkL hd' le_rfl).mul (by fun_prop)
      have h := hasDerivAt_ascPochhammer_mul k hx (by simp) hgd
      have heq : (fun s ↦ hypRatio d L s (k + 1) * limTerm d s (k + 1)) =
          fun s ↦ (ascPochhammer ℝ (k + 1)).eval (((d : ℝ) - s) / 2) * g s := by
        funext s
        simp only [hg, limTerm]
        ring
      rw [heq]
      refine h.congr_deriv ?_
      have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
      simp only [hf', hg, ite_eq_right (Nat.succ_ne_zero k), Nat.factorial_succ]
      push_cast
      field_simp
  have h := HasDerivAt.fun_sum hterm
  rw [show hypF d L = fun s ↦ ∑ k ∈ Finset.range (L + 1), hypRatio d L s k * limTerm d s k from
    funext (hypF_eq_sum_limTerm d L)]
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  exact sum_range_succ_eq_sum_Icc _ _ L (by simp [hf']) fun k _ ↦ by simp [hf']

private lemma ascPochhammer_mul_add (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval x * (x + k) = x * (ascPochhammer ℝ k).eval (x + 1) := by
  rw [← ascPochhammer_succ_eval, ascPochhammer_succ_eval_left]

private lemma hypRatio_at_zero {d L k : ℕ} (hd : 1 ≤ d) (hk : k ≤ L) : hypRatio d L 0 k = 1 := by
  have h := hypRatio_den_ne_zero hd hk (s := 0) le_rfl (Nat.cast_nonneg d)
  simp only [zero_div, sub_zero, neg_zero, zero_sub] at h
  simp only [hypRatio, zero_div, sub_zero, neg_zero, zero_sub]
  rw [mul_comm]
  exact div_self (mul_comm ((ascPochhammer ℝ k).eval ((d : ℝ) + L)) _ ▸ h)

/-- The derivative of `F_L` at `s = 0`. -/
theorem hasDerivAt_hypF_zero (hd : 1 ≤ d) (L : ℕ) :
    HasDerivAt (hypF d L)
      (-((d : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 L, 1 / ((k : ℝ) * (d + 2 * k))) 0 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set f' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else
    -((d : ℝ) / 2) * (1 / ((k : ℝ) * (d + 2 * k))) with hf'
  have hterm : ∀ k ∈ Finset.range (L + 1),
      HasDerivAt (fun s ↦ hypRatio d L s k * limTerm d s k) (f' k) 0 := by
    intro k hk
    have hkL := Finset.mem_range_succ_iff.1 hk
    cases k with
    | zero => simpa [hf', hypRatio_zero, limTerm] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | succ k =>
      have hx : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) 0 :=
        (hasDerivAt_neg (0 : ℝ)).div_const 2
      set g : ℝ → ℝ := fun s ↦ hypRatio d L s (k + 1) *
        ((ascPochhammer ℝ (k + 1)).eval (((d : ℝ) - s) / 2) /
          ((ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) * (k + 1).factorial)) with hg
      have hgd : DifferentiableAt ℝ g 0 :=
        (differentiableAt_hypRatio hd hkL le_rfl (Nat.cast_nonneg d)).mul (by fun_prop)
      have h := hasDerivAt_ascPochhammer_mul k hx (by simp) hgd
      have heq : (fun s ↦ hypRatio d L s (k + 1) * limTerm d s (k + 1)) =
          fun s ↦ (ascPochhammer ℝ (k + 1)).eval (-s / 2) * g s := by
        funext s
        simp only [hg, limTerm]
        ring
      rw [heq]
      refine h.congr_deriv ?_
      have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
      have hP : (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) ≠ 0 :=
        (ascPochhammer_pos _ _ (by positivity)).ne'
      have hquot : (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2) =
          (d : ℝ) / 2 * (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) /
            ((d : ℝ) / 2 + (k + 1 : ℕ)) := by
        rw [eq_div_iff (by positivity)]
        exact ascPochhammer_mul_add _ _
      have : (d : ℝ) / 2 + ((k : ℝ) + 1) ≠ 0 := by positivity
      have hden' : (d : ℝ) + 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [hf', hg, ite_eq_right (Nat.succ_ne_zero k), hypRatio_at_zero hd hkL, sub_zero,
        hquot, Nat.factorial_succ]
      push_cast
      generalize (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) = P at hP ⊢
      field_simp
  have h := HasDerivAt.fun_sum hterm
  rw [show hypF d L = fun s ↦ ∑ k ∈ Finset.range (L + 1), hypRatio d L s k * limTerm d s k from
    funext (hypF_eq_sum_limTerm d L)]
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  exact sum_range_succ_eq_sum_Icc _ _ L (by simp [hf']) fun k _ ↦ by simp [hf']

/-- **Proposition 7**, the last two equalities: the derivative of
`₂F₁((d-s)/2, -s/2; d/2+1; 1)` at `s = d`. -/
theorem hasDerivAt_genHypergeometric_self (hd : 1 ≤ d) :
    HasDerivAt
      (fun s : ℝ ↦ genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1)
      (1 / 2 * (Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1))) d := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set G : ℝ → ℝ := fun s ↦ Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s) /
    (Real.Gamma (1 + s / 2) * Real.Gamma (1 + ((d : ℝ) + s) / 2))
  have heq : (fun s : ℝ ↦ genHypergeometric [((d : ℝ) - s) / 2, -s / 2] [(d : ℝ) / 2 + 1] 1)
      =ᶠ[𝓝 (d : ℝ)] G := by
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < d by linarith)] with s hs
    exact genHypergeometric_limit_eq d hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (1 + s))
      (Real.Gamma (1 + d) * Real.digamma (1 + d)) d :=
    (hasDerivAt_Gamma_digamma (by positivity)).comp_const_add 1 (d : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (1 + s / 2))
      (Real.Gamma (1 + (d : ℝ) / 2) * Real.digamma (1 + (d : ℝ) / 2) * (1 / 2)) d := by
    have hΓ := hasDerivAt_Gamma_digamma (x := 1 + (d : ℝ) / 2) (by positivity)
    have := hΓ.comp (d : ℝ) (((hasDerivAt_id (d : ℝ)).div_const 2).const_add 1)
    exact this
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (1 + ((d : ℝ) + s) / 2))
      (Real.Gamma (1 + d) * Real.digamma (1 + d) * (1 / 2)) d := by
    have hx : 1 + ((d : ℝ) + d) / 2 = 1 + d := by ring
    have hΓ := hasDerivAt_Gamma_digamma (x := 1 + ((d : ℝ) + d) / 2) (by positivity)
    have := hΓ.comp (d : ℝ) ((((hasDerivAt_id (d : ℝ)).const_add (d : ℝ)).div_const 2).const_add 1)
    rwa [hx] at this
  have hA : Real.Gamma (1 + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hB : Real.Gamma (1 + (d : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hx : 1 + ((d : ℝ) + d) / 2 = 1 + d := by ring
  have h := (h1.const_mul (Real.Gamma (1 + (d : ℝ) / 2))).fun_div (h2.fun_mul h3)
    (by rw [hx]; exact mul_ne_zero hA hB)
  refine h.congr_deriv ?_
  rw [hx, add_comm (d : ℝ) 1, add_comm ((d : ℝ) / 2) 1]
  field_simp
  ring

/-- `|(-s/2)_n| / (d/2+1)_n ≤ (d/2) / (d/2+n)` for `0 ≤ s ≤ d`. -/
private lemma abs_ascPochhammer_div_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d)
    (n : ℕ) : |(ascPochhammer ℝ n).eval (-s / 2)| /
      (ascPochhammer ℝ n).eval ((d : ℝ) / 2 + 1) ≤ (d : ℝ) / 2 / ((d : ℝ) / 2 + n) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  induction n with
  | zero =>
    have : (d : ℝ) / 2 ≠ 0 := by positivity
    simp [div_self this]
  | succ n ih =>
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hf : |-s / 2 + n| ≤ (d : ℝ) / 2 + n := abs_le.2 ⟨by linarith, by linarith⟩
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul, mul_div_mul_comm]
    have h2 : |-s / 2 + n| / ((d : ℝ) / 2 + 1 + n) ≤ ((d : ℝ) / 2 + n) / ((d : ℝ) / 2 + 1 + n) :=
      div_le_div_of_nonneg_right hf (by positivity)
    refine (mul_le_mul ih h2 (by positivity) (by positivity)).trans_eq ?_
    have h3 : (d : ℝ) / 2 + n ≠ 0 := by positivity
    rw [div_mul_div_cancel₀ h3, Nat.cast_add_one]
    ring

/-- The terms of the series of Proposition 7. -/
private noncomputable def derivTerm (d k : ℕ) : ℝ :=
  (ascPochhammer ℝ (k + 1)).eval (-(d : ℝ) / 2) /
    (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) * (1 / ((k : ℝ) + 1))

private lemma summable_abs_derivTerm {d : ℕ} (hd : 1 ≤ d) :
    Summable fun k ↦ |derivTerm d k| := by
  have hsq : Summable fun k : ℕ ↦ (d : ℝ) / 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hsq
  have hP : 0 < (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) :=
    ascPochhammer_pos _ _ (by positivity)
  have h := abs_ascPochhammer_div_le hd (Nat.cast_nonneg d) le_rfl (k + 1)
  rw [derivTerm, abs_mul, abs_div, abs_of_pos hP,
    abs_of_pos (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)]
  have h' : (d : ℝ) / 2 / ((d : ℝ) / 2 + (k + 1 : ℕ)) ≤ (d : ℝ) / 2 / ((k + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_right (h.trans h') (by positivity)).trans_eq ?_
  push_cast
  field_simp

/-- The difference quotient at `s = d` of the term of degree `k + 1`. -/
private noncomputable def quotTerm (d : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  -(1 / 2) * ((ascPochhammer ℝ k).eval (((d : ℝ) - s) / 2 + 1) *
    ((ascPochhammer ℝ (k + 1)).eval (-s / 2) /
      (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1)) / (k + 1).factorial)

private lemma limTerm_succ_eq (d : ℕ) (s : ℝ) (k : ℕ) :
    limTerm d s (k + 1) = (s - d) * quotTerm d s k := by
  rw [limTerm, quotTerm, ascPochhammer_succ_eval_left (((d : ℝ) - s) / 2) k]
  ring

private lemma quotTerm_self (d k : ℕ) : quotTerm d d k = -(1 / 2) * derivTerm d k := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [quotTerm, derivTerm, sub_self, zero_div, zero_add, ascPochhammer_eval_one,
    Nat.factorial_succ]
  push_cast
  field_simp

private lemma norm_quotTerm_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) - 1 / 2 ≤ s)
    (hsd : s ≤ d) (k : ℕ) : ‖quotTerm d s k‖ ≤ (d : ℝ) / 4 *
      ((ascPochhammer ℝ k).eval (5 / 4) * (ascPochhammer ℝ k).eval 1 /
        ((ascPochhammer ℝ k).eval 3 * k.factorial)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx0 : 0 ≤ ((d : ℝ) - s) / 2 + 1 := by linarith
  have hx1 : (ascPochhammer ℝ k).eval (((d : ℝ) - s) / 2 + 1) ≤
      (ascPochhammer ℝ k).eval (5 / 4) := by
    have : ((d : ℝ) - s) / 2 + 1 ≤ 5 / 4 := by linarith
    clear hk
    induction k with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      exact mul_le_mul ih (by linarith) (add_nonneg hx0 n.cast_nonneg)
        (ascPochhammer_eval_nonneg' (by norm_num) n)
  have h3 : (ascPochhammer ℝ k).eval 3 * 2 = ((k + 2).factorial : ℝ) := by
    have h := ascPochhammer_mul_add 1 (k + 1)
    norm_num [ascPochhammer_eval_one] at h
    rw [ascPochhammer_succ_eval_left 2 k] at h
    norm_num at h
    rw [Nat.factorial_succ (k + 1)]
    push_cast
    linear_combination -h
  have hr := abs_ascPochhammer_div_le hd (s := s) (by linarith) hsd (k + 1)
  have hr' : (d : ℝ) / 2 / ((d : ℝ) / 2 + (k + 1 : ℕ)) ≤ (d : ℝ) / 2 / ((k : ℝ) + 1) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_left (by positivity))
  have hP : 0 < (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) :=
    ascPochhammer_pos _ _ (by positivity)
  have hfac : ((k + 2).factorial : ℝ) ≤ 2 * ((k : ℝ) + 1) * (k + 1).factorial := by
    rw [Nat.factorial_succ (k + 1)]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hx2 := ascPochhammer_eval_nonneg' hx0 k
  have h54 := ascPochhammer_eval_nonneg' (x := 5 / 4) (by norm_num) k
  rw [quotTerm, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), abs_div, abs_mul, abs_div,
    abs_of_pos hP, abs_of_nonneg hx2, Nat.abs_cast, ascPochhammer_eval_one,
    mul_div_mul_right _ _ (show (k.factorial : ℝ) ≠ 0 by positivity),
    show (ascPochhammer ℝ k).eval 3 = ((k + 2).factorial : ℝ) / 2 by linarith]
  calc 1 / 2 * ((ascPochhammer ℝ k).eval (((d : ℝ) - s) / 2 + 1) *
        (|(ascPochhammer ℝ (k + 1)).eval (-s / 2)| /
          (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1)) / (k + 1).factorial)
      ≤ 1 / 2 * ((ascPochhammer ℝ k).eval (5 / 4) * ((d : ℝ) / 2 / ((k : ℝ) + 1)) /
          (k + 1).factorial) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul hx1 (hr.trans hr') (by positivity) h54) (by positivity)) (by norm_num)
    _ = (d : ℝ) / 2 * (ascPochhammer ℝ k).eval (5 / 4) /
          (2 * ((k : ℝ) + 1) * (k + 1).factorial) := by
        field_simp
    _ ≤ (d : ℝ) / 2 * (ascPochhammer ℝ k).eval (5 / 4) / (k + 2).factorial :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = (d : ℝ) / 4 * ((ascPochhammer ℝ k).eval (5 / 4) / ((k + 2).factorial / 2)) := by ring

/-- **Proposition 7**, the series. -/
theorem hasSum_deriv_genHypergeometric_self (hd : 1 ≤ d) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ (k + 1)).eval (-(d : ℝ) / 2) /
        (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) * (1 / ((k : ℝ) + 1)))
      (-(Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum : Summable (derivTerm d) := (summable_abs_derivTerm hd).of_abs
  have hG := (hasDerivAt_genHypergeometric_self hd).tendsto_slope.mono_left
    (nhdsWithin_mono (d : ℝ) (show Iio (d : ℝ) ⊆ {(d : ℝ)}ᶜ from fun _ h ↦ ne_of_lt h))
  have hbound : Summable fun k : ℕ ↦ (d : ℝ) / 4 *
      ((ascPochhammer ℝ k).eval (5 / 4) * (ascPochhammer ℝ k).eval 1 /
        ((ascPochhammer ℝ k).eval 3 * k.factorial)) :=
    ((hasSum_gauss (a := 5 / 4) (b := 1) (c := 3) (by norm_num) (by norm_num)).summable).mul_left _
  have hnear : ∀ᶠ s in 𝓝[<] (d : ℝ), (d : ℝ) - 1 / 2 ≤ s ∧ s < d := by
    refine Eventually.and ?_ self_mem_nhdsWithin
    exact nhdsWithin_le_nhds (eventually_ge_nhds (by linarith))
  have hlim : Tendsto (fun s ↦ ∑' k, quotTerm d s k) (𝓝[<] (d : ℝ))
      (𝓝 (∑' k, -(1 / 2) * derivTerm d k)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_) ?_
    · rw [← quotTerm_self]
      have hc : Continuous fun s ↦ quotTerm d s k := by
        unfold quotTerm
        fun_prop
      exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [hnear] with s hs using fun k ↦ norm_quotTerm_le hd hs.1 hs.2.le k
  have hslope : Tendsto (fun s ↦ ∑' k, quotTerm d s k) (𝓝[<] (d : ℝ))
      (𝓝 (1 / 2 * (Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)))) := by
    refine hG.congr' ?_
    filter_upwards [hnear] with s hs
    have hval (t : ℝ) (ht : -1 < t) :
        genHypergeometric [((d : ℝ) - t) / 2, -t / 2] [(d : ℝ) / 2 + 1] 1 =
          1 + (t - d) * ∑' k, quotTerm d t k := by
      rw [genHypergeometric_eq_tsum_limTerm, (summable_limTerm d ht).tsum_eq_zero_add,
        ← tsum_mul_left]
      simp only [limTerm_succ_eq]
      simp [limTerm]
    rw [slope_def_field, hval s (by linarith [hs.1]), hval d (by linarith), sub_self, zero_mul,
      add_zero, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.2 hs.2.ne)]
  have h := tendsto_nhds_unique hlim hslope
  rw [tsum_mul_left] at h
  have hval : ∑' k, derivTerm d k =
      -(Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)) := by linarith
  exact hval ▸ hsum.hasSum

/-- **Proposition 7**, the limit. -/
theorem tendsto_deriv_hypF_self (hd : 1 ≤ d) :
    Tendsto (fun L ↦ deriv (hypF d L) d) atTop
      (𝓝 (1 / 2 * (Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hderiv (L : ℕ) : deriv (hypF d L) d =
      -(1 / 2) * ∑' k, if k < L then hypRatio d L d (k + 1) * derivTerm d k else 0 := by
    rw [(hasDerivAt_hypF_self hd L).deriv, tsum_eq_sum (s := Finset.range L)
      (fun k hk ↦ ite_eq_right (by simpa using hk))]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left (Finset.mem_range.1 hk), add_comm 1 k, derivTerm]
    have hP : (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) ≠ 0 :=
      (ascPochhammer_pos _ _ (by positivity)).ne'
    push_cast
    generalize (ascPochhammer ℝ (k + 1)).eval ((d : ℝ) / 2 + 1) = P at hP ⊢
    field_simp
  have hlim : Tendsto (fun L : ℕ ↦ ∑' k, if k < L then hypRatio d L d (k + 1) * derivTerm d k
      else 0) atTop (𝓝 (∑' k, derivTerm d k)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_abs_derivTerm hd) (fun k ↦ ?_)
      (Eventually.of_forall fun L k ↦ ?_)
    · have h := (tendsto_hypRatio d (k + 1) d).mul_const (derivTerm d k)
      rw [one_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop k] with L hL using (ite_eq_left hL).symm
    · split_ifs with h
      · have hr := hypRatio_mem_Ioc (d := d) (L := L) (k := k + 1) h (s := d)
          (by linarith) le_rfl
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hr.2
      · simp
  simp only [hderiv]
  have h := hlim.const_mul (-(1 / 2) : ℝ)
  have hval : ∑' k, derivTerm d k =
      -(Real.digamma (d + 1) - Real.digamma ((d : ℝ) / 2 + 1)) :=
    (hasSum_deriv_genHypergeometric_self hd).tsum_eq
  rwa [hval, neg_mul_neg] at h

end HarmonicEnsemble
