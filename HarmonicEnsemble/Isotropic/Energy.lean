/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Dpp
public import HarmonicEnsemble.Isotropic.Kernel
public import HarmonicEnsemble.Special.ContinuousEnergy
public import HarmonicEnsemble.Special.JacobiIntegral

/-!
# The energy of the isotropic processes

Theorems 5 and 6, Remark 3, Lemma 3 and Corollary 8 of the paper.

## Implementation notes

* Theorem 5 is true without the hypothesis `0 < s` (only `s < d` is used). The function `g` is not
  assumed measurable: it is replaced by `t ↦ K(γ(t), e)` for a continuous curve `γ`.
* Lemma 3 is proved as in the paper, by the recurrence of the Gegenbauer polynomials; the base row
  `Q_{k,0} = Q_{0,0}` is treated first.
* Remark 5: the increment in `L` of the sum of Corollary 8 is `a_L (π_L + π_{L-1})`, and the sum is
  evaluated by summation of the asymptotic expansion.
* NOTEBOOK: for `s` an even integer and `k ≥ j + s/2` the formula (24) of Remark 3 is `0/0`; it is
  stated here for `k ≤ j`.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d n : ℕ}

/-- A kernel that depends only on `⟨x, y⟩` is a measurable function of `⟨x, y⟩` if it is
measurable. -/
private theorem exists_measurable_eq (hd : 1 ≤ d) {K : Sph d → Sph d → ℂ}
    (hK : Measurable (Function.uncurry K)) {g : ℝ → ℂ} (hg : ∀ x y, K x y = g (sphInner x y)) :
    ∃ g' : ℝ → ℂ, Measurable g' ∧ ∀ x y, K x y = g' (sphInner x y) := by
  obtain ⟨e⟩ := nonempty_sph d
  obtain ⟨f, ⟨he, hf, hef⟩, -⟩ := exists_isONPair hd e e
  set τ : ℝ → ℝ := fun t ↦ (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) with hτ
  have hτc : Continuous τ := continuous_subtypeVal.comp continuous_projIcc
  set v : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun t ↦
    τ t • (e : EuclideanSpace ℝ (Fin (d + 1))) + √(1 - τ t ^ 2) • f with hv
  have hτ1 : ∀ t, τ t ^ 2 ≤ 1 := fun t ↦ by
    have := (projIcc (-1 : ℝ) 1 (by norm_num) t).property
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 this)
  have hvn : ∀ t, ‖v t‖ = 1 := fun t ↦ by
    have h : ‖v t‖ ^ 2 = 1 := by
      rw [hv, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hef, norm_smul,
        norm_smul, he, hf, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (sub_nonneg.2 (hτ1 t))]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  set γ : ℝ → Sph d := fun t ↦ ⟨v t, mem_sphere_zero_iff_norm.2 (hvn t)⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    exact (hτc.smul continuous_const).add
      ((continuous_const.sub (hτc.pow 2)).sqrt.smul continuous_const)
  refine ⟨fun t ↦ K (γ t) e, hK.comp (hγ.measurable.prodMk measurable_const), fun x y ↦ ?_⟩
  have hinner : sphInner (γ (sphInner x y)) e = sphInner x y := by
    have h1 : τ (sphInner x y) = sphInner x y := by
      rw [hτ]
      exact congrArg Subtype.val (projIcc_of_mem _ (sphInner_mem_Icc x y))
    change inner ℝ (v (sphInner x y)) (e : EuclideanSpace ℝ (Fin (d + 1))) = sphInner x y
    rw [hv]
    dsimp only
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, real_inner_comm, hef, h1]
    ring
  change K x y = K (γ (sphInner x y)) e
  rw [hg, hg, hinner]

/-- **Theorem 5.** The expected energy of the process of an isotropic projection kernel, for
all `s < d`. -/
theorem integral_rieszEnergy_isotropic (hd : 1 ≤ d) {K : Sph d → Sph d → ℂ}
    (hK : IsProjectionKernel K) (hn : HasTrace K n) {g : ℝ → ℂ}
    (hg : ∀ x y, K x y = g (sphInner x y)) {s : ℝ} (hsd : s < d) :
    ∫ x, rieszEnergy s x ∂dppMeasure K n = contEnergy d s * (n : ℝ) ^ 2 -
      sphereArea (d - 1) / (sphereArea d * 2 ^ (s / 2)) * ∫ t in Ioo (-1 : ℝ) 1,
        ‖g t‖ ^ 2 * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) / (1 - t) ^ (s / 2) := by
  obtain ⟨e⟩ := nonempty_sph d
  set μ := normSurface d
  obtain ⟨g', hg'm, hg'⟩ := exists_measurable_eq hd hK.measurable hg
  have hdiag : ∀ x, K x x = n := fun x ↦ by
    have h : ∀ x, K x x = g 1 := fun x ↦ by rw [hg, sphInner_self]
    have h2 := hn.2
    simp only [h, integral_const, probReal_univ, one_smul] at h2
    rw [h, h2]
  have hbound : ∀ x y, ‖K x y‖ ^ 2 ≤ (n : ℝ) ^ 2 := fun x y ↦ by
    have h := hK.norm_sq_le x y
    rwa [hdiag, hdiag, Complex.natCast_re, ← sq] at h
  set F : ℝ → ℝ := fun t ↦ (2 - 2 * t) ^ (-s / 2) with hF
  set G : ℝ → ℝ := fun t ↦ ‖g' t‖ ^ 2 * F t with hG
  have hFm : Measurable F := (measurable_const.sub (measurable_id.const_mul 2)).pow_const _
  have hGm : Measurable G := (hg'm.norm.pow_const 2).mul hFm
  have hFi : Integrable (fun p : Sph d × Sph d ↦ F (sphInner p.1 p.2)) (μ.prod μ) := by
    rw [integrable_prod_sphInner_iff e hFm]
    simpa only [inv_dist_rpow_eq] using integrable_inv_dist_rpow hd hsd e
  have hGi : Integrable (fun p : Sph d × Sph d ↦ G (sphInner p.1 p.2)) (μ.prod μ) := by
    refine (hFi.const_mul ((n : ℝ) ^ 2)).mono'
      (hGm.comp continuous_sphInner.measurable).aestronglyMeasurable (Eventually.of_forall
        fun p ↦ ?_)
    have h0 : 0 ≤ F (sphInner p.1 p.2) :=
      Real.rpow_nonneg (by linarith [(sphInner_mem_Icc p.1 p.2).2]) _
    rw [hG]
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0), ← hg']
    exact mul_le_mul_of_nonneg_right (hbound _ _) h0
  have hV : ∫ p, F (sphInner p.1 p.2) ∂(μ.prod μ) = contEnergy d s := by
    rw [integral_prod _ hFi]
    simp only [contEnergy, inv_dist_rpow_eq, hF, μ]
  have hW : ∫ p, G (sphInner p.1 p.2) ∂(μ.prod μ) =
      sphereArea (d - 1) / (sphereArea d * 2 ^ (s / 2)) * ∫ t in Ioo (-1 : ℝ) 1,
        ‖g t‖ ^ 2 * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) / (1 - t) ^ (s / 2) := by
    rw [integral_prod_sphInner e hGm, integral_sphInner hd e hGm, ← div_div,
      div_eq_mul_one_div (sphereArea (d - 1) / sphereArea d), mul_assoc,
      ← integral_const_mul (1 / (2 : ℝ) ^ (s / 2))]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [ht.2]
    obtain ⟨y, hy⟩ : ∃ y : Sph d, sphInner y e = t := by
      obtain ⟨f, ⟨he, hf, hef⟩, -⟩ := exists_isONPair hd e e
      have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h : ‖t • (e : EuclideanSpace ℝ (Fin (d + 1))) + √(1 - t ^ 2) • f‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hef, norm_smul,
          norm_smul, he, hf, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          Real.sq_sqrt ht2]
        ring
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h)⟩, ?_⟩
      change inner ℝ (t • (e : EuclideanSpace ℝ (Fin (d + 1))) + √(1 - t ^ 2) • f)
        (e : EuclideanSpace ℝ (Fin (d + 1))) = t
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he, real_inner_comm, hef]
      ring
    have hgg : g' t = g t := by rw [← hy, ← hg', hg]
    have h2 : F t = 1 / (2 : ℝ) ^ (s / 2) / (1 - t) ^ (s / 2) := by
      rw [hF]
      dsimp only
      rw [show 2 - 2 * t = 2 * (1 - t) by ring, Real.mul_rpow zero_le_two h1t.le, neg_div,
        Real.rpow_neg zero_le_two, Real.rpow_neg h1t.le]
      ring
    simp only [hG, hgg, h2]
    ring
  have hρ : ∀ p : Sph d × Sph d, intensityTwo K p / dist p.1 p.2 ^ s =
      (n : ℝ) ^ 2 * F (sphInner p.1 p.2) - G (sphInner p.1 p.2) := fun p ↦ by
    rw [intensityTwo, hdiag, hdiag, Complex.natCast_re, div_eq_mul_inv, inv_dist_rpow_eq, hG]
    dsimp only
    rw [← hg', hF]
    ring
  rw [integral_rieszEnergy_dppMeasure hK hn]
  simp only [hρ]
  rw [integral_sub (hFi.const_mul _) hGi, integral_const_mul, hV, hW, mul_comm]

/-- `(x - i)_i = (-1)^i (1 - x)_i`. -/
private theorem ascPochhammer_eval_sub_natCast (x : ℝ) (i : ℕ) :
    (ascPochhammer ℝ i).eval (x - i) = (-1) ^ i * (ascPochhammer ℝ i).eval (1 - x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (ascPochhammer ℝ (i + 1)).eval (x - (i + 1 : ℕ)) =
        (x - (i + 1 : ℕ)) * (ascPochhammer ℝ i).eval (x - i) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      congr 2
      push_cast
      ring
    rw [h, ih, ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring

/-- `(x - i)_j (1 - x - j)_i = (x)_j (1 - x)_i`. -/
private theorem ascPochhammer_eval_shift (x : ℝ) (i j : ℕ) :
    (ascPochhammer ℝ j).eval (x - i) * (ascPochhammer ℝ i).eval (1 - x - j) =
      (ascPochhammer ℝ j).eval x * (ascPochhammer ℝ i).eval (1 - x) := by
  have hmul : ∀ (a b : ℕ) (y : ℝ), (ascPochhammer ℝ (a + b)).eval y =
      (ascPochhammer ℝ a).eval y * (ascPochhammer ℝ b).eval (y + a) := fun a b y ↦ by
    rw [← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
  have h1 := hmul i j (x - i)
  have h2 := hmul j i (x - i)
  rw [add_comm, h1, sub_add_cancel, ascPochhammer_eval_sub_natCast] at h2
  have h3 : (ascPochhammer ℝ i).eval (x - i + j) =
      (-1) ^ i * (ascPochhammer ℝ i).eval (1 - x - j) := by
    rw [show x - i + j = (x + j) - i by ring, ascPochhammer_eval_sub_natCast,
      show 1 - (x + j) = 1 - x - j by ring]
  rw [h3] at h2
  have h4 : ((-1 : ℝ) ^ i) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine mul_left_cancel₀ h4 ?_
  linear_combination (-1 : ℝ) * h2

/-- The algebraic identity between the terms of the two sums in Remark 3. -/
private theorem term_identity {A B C D E F G H I J M N O P Q R T U V W X Y : ℝ}
    (hF : F ≠ 0) (hG : G ≠ 0) (hH : H ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hE : E ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) :
    N / C * (O / D) * (C / V * (R * T / (A * X * Y) *
        (I * Y * (U * J) * (D * M) / (W * (B * H)) * (P * Q / E)))) =
      I * J * M * (P * G) * (O * F) * (N * F) / (W * V * G * H * F ^ 2) *
        (R * (T * (U * Q)) / (A * (B * E)) / X) := by
  field_simp

/-- The integral of the product of two Gegenbauer polynomials in **Remark 3**, for `k ≤ j`. If `s`
is an even number the formula of the paper has no meaning for `k ≥ j + s/2`. -/
theorem integral_gegenbauerPoly_mul_div (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {k j : ℕ} (hkj : k ≤ j) :
    ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
        ((gegenbauerPoly d k).eval t * (gegenbauerPoly d j).eval t) =
      2 ^ (d - 1 - s / 2) * Real.Gamma ((d - s) / 2) * Real.Gamma ((d : ℝ) / 2) *
          Real.Gamma ((2 * j + s) / 2) * Real.Gamma (d - 1 + j) * Real.Gamma (d - 1 + k) /
        (Real.Gamma (j + 1) * Real.Gamma (k + 1) * Real.Gamma (s / 2) *
          Real.Gamma ((2 * d + 2 * j - s) / 2) * Real.Gamma ((d : ℝ) - 1) ^ 2) *
        genHypergeometric [-(k : ℝ), k + d - 1, (d - s) / 2, 1 - s / 2]
          [(d : ℝ) / 2, d - s / 2 + j, 1 - s / 2 - j] 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have ha : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by linarith
  have hρ : (-1 : ℝ) < (d : ℝ) / 2 - 1 - s / 2 := by linarith
  set c : ℕ → ℝ := fun m ↦
    (ascPochhammer ℝ m).eval ((d : ℝ) - 1) / (ascPochhammer ℝ m).eval ((d : ℝ) / 2) with hc
  have hC : ∀ t : ℝ, (1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
        ((gegenbauerPoly d k).eval t * (gegenbauerPoly d j).eval t) =
      c k * c j * ((1 - t) ^ ((d : ℝ) / 2 - 1 - s / 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
        ((Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) k).eval t *
          (Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) j).eval t)) := fun t ↦ by
    rw [gegenbauerPoly_eq_jacobi hd1, gegenbauerPoly_eq_jacobi hd1, Polynomial.eval_C_mul,
      Polynomial.eval_C_mul]
    simp only [hc]
    ring
  simp only [hC]
  rw [integral_const_mul, integral_one_sub_rpow_mul_jacobi_mul_jacobi _ ha hρ ha ha,
    genHypergeometric_neg_natCast]
  have hP : (Polynomial.jacobi ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) k).eval 1 =
      (ascPochhammer ℝ k).eval ((d : ℝ) / 2) / k.factorial := by
    rw [Polynomial.eval_one_jacobi, ← Polynomial.eval_eq_smeval, Rat.smul_def,
      sub_add_cancel]
    push_cast
    ring
  have hG : ∀ (x : ℝ), 0 < x → ∀ m : ℕ,
      Real.Gamma (x + m) = (ascPochhammer ℝ m).eval x * Real.Gamma x := fun x hx m ↦
    Gamma_add_natCast (fun i h ↦ by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith) m
  have hd1' : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hds : (0 : ℝ) < (d - s) / 2 := by linarith
  have hdsj : (0 : ℝ) < d - s / 2 + j := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hs2 : (0 : ℝ) < s / 2 := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by linarith
  rw [show (2 * (j : ℝ) + s) / 2 = s / 2 + j by ring,
    show (2 * (d : ℝ) + 2 * j - s) / 2 = d - s / 2 + j by ring,
    hG _ hs2, hG _ hd1', hG _ hd1', Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, hP,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≤ j := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hkj
  have hq : (ascPochhammer ℝ i).eval (1 - s / 2 - j) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, hm, h⟩
    have : (m : ℝ) + 1 ≤ j := by exact_mod_cast hm.trans_le hij
    linarith
  have hshift : (ascPochhammer ℝ j).eval (s / 2 - i) = (ascPochhammer ℝ j).eval (s / 2) *
      (ascPochhammer ℝ i).eval (1 - s / 2) / (ascPochhammer ℝ i).eval (1 - s / 2 - j) := by
    rw [eq_div_iff hq]
    exact ascPochhammer_eval_shift _ _ _
  have hsum1 : (d : ℝ) / 2 - 1 - s / 2 + i + 1 = (d - s) / 2 + i := by ring
  have hsum2 : (d : ℝ) / 2 - 1 + ((d : ℝ) / 2 - 1 - s / 2 + i) + j + 2 =
      d - s / 2 + j + i := by ring
  have hsum3 : (d : ℝ) / 2 - 1 - ((d : ℝ) / 2 - 1 - s / 2 + i) = s / 2 - i := by ring
  have hsum4 : (d : ℝ) / 2 - 1 + j + 1 = d / 2 + j := by ring
  have h2pow : (2 : ℝ) ^ ((d : ℝ) / 2 - 1 + ((d : ℝ) / 2 - 1 - s / 2 + i) + 1) =
      2 ^ ((d : ℝ) - 1 - s / 2) * 2 ^ i := by
    rw [show (d : ℝ) / 2 - 1 + ((d : ℝ) / 2 - 1 - s / 2 + i) + 1 = (d - 1 - s / 2) + i by ring,
      Real.rpow_add two_pos, Real.rpow_natCast]
  rw [hsum1, hsum2, hsum3, hsum4, h2pow, hG _ hds, hG _ hdsj, hG _ hd2, hshift,
    show (k : ℝ) + ((d : ℝ) / 2 - 1) + ((d : ℝ) / 2 - 1) + 1 = k + d - 1 by ring,
    sub_add_cancel]
  have h1 : Real.Gamma ((d : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hd1').ne'
  have h2 : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs2).ne'
  have h3 : Real.Gamma (d - s / 2 + j) ≠ 0 := (Real.Gamma_pos_of_pos hdsj).ne'
  have h4 : (ascPochhammer ℝ i).eval ((d : ℝ) / 2) ≠ 0 := (ascPochhammer_pos _ _ hd2).ne'
  have h5 : (ascPochhammer ℝ i).eval (d - s / 2 + j) ≠ 0 := (ascPochhammer_pos _ _ hdsj).ne'
  have h6 : (ascPochhammer ℝ k).eval ((d : ℝ) / 2) ≠ 0 := (ascPochhammer_pos _ _ hd2).ne'
  have h7 : (ascPochhammer ℝ j).eval ((d : ℝ) / 2) ≠ 0 := (ascPochhammer_pos _ _ hd2).ne'
  simp only [hc, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_pow]
  exact term_identity h1 h2 h3 h4 h5 h6 h7 hq (by positivity) (by positivity) (by positivity)
    (by positivity)

/-- The integral `Q_{k,j}^d` of section 3.2.1. -/
@[expose] noncomputable def integralQ (d k j : ℕ) : ℝ :=
  ∫ t in Ioo (-1 : ℝ) 1, (1 - t) ^ ((d : ℝ) / 2 - 2) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
    ((gegenbauerPoly d k).eval t * (gegenbauerPoly d j).eval t)

/-- `Q_{0,0} = 2^{d-2} B(d/2, d/2-1)`. -/
theorem integralQ_zero_zero (hd : 3 ≤ d) : integralQ d 0 0 =
    2 ^ ((d : ℝ) - 2) * ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h := integral_one_sub_rpow_mul_jacobi (α := 0) (β := (d : ℝ) / 2 - 1)
    (ρ := (d : ℝ) / 2 - 2) (by norm_num) (by linarith) (by linarith) 0
  simp only [Polynomial.jacobi_zero, Polynomial.eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
    one_mul, CharP.cast_eq_zero, add_zero, ascPochhammer_zero] at h
  simp only [integralQ, gegenbauerPoly, Polynomial.gegenbauer_zero, Polynomial.eval_one, mul_one]
  rw [h, ProbabilityTheory.beta, show (d : ℝ) / 2 - 1 + ((d : ℝ) / 2 - 2) + 1 = d - 2 by ring,
    show (d : ℝ) / 2 - 2 + 1 = d / 2 - 1 by ring, sub_add_cancel,
    show (d : ℝ) / 2 - 1 + ((d : ℝ) / 2 - 2) + 2 = d / 2 + (d / 2 - 1) by ring]
  ring

/-- **Remark 4.** `ω_{d-1}/(2 ω_d) Q_{0,0} = V_2(𝕊^d) = (d-1)/(2d-4)`. -/
theorem contEnergy_two (hd : 3 ≤ d) :
    sphereArea (d - 1) / (2 * sphereArea d) * integralQ d 0 0 = contEnergy d 2 ∧
      contEnergy d 2 = ((d : ℝ) - 1) / (2 * d - 4) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have h2d : (2 : ℝ) < d := by linarith
  constructor
  · rw [contEnergy_eq_beta hd1 h2d, integralQ_zero_zero hd,
      show ((d : ℝ) - 2) / 2 + 1 = d / 2 by ring, show (d : ℝ) / 2 - 2 / 2 = d / 2 - 1 by ring,
      show (d : ℝ) - 2 - 1 = (d - 2) - 1 by ring, Real.rpow_sub two_pos ((d : ℝ) - 2),
      Real.rpow_one]
    ring
  · rw [contEnergy_eq hd1 h2d, show (d : ℝ) - 2 / 2 = d - 1 by ring]
    set x : ℝ := ((d : ℝ) - 1) / 2 with hx
    have hx0 : 0 < x := by rw [hx]; linarith
    have hdup := Real.Gamma_mul_Gamma_add_half x
    rw [show x + 1 / 2 = (d : ℝ) / 2 by rw [hx]; ring,
      show 2 * x = (d : ℝ) - 1 by rw [hx]; ring,
      show 1 - ((d : ℝ) - 1) = 2 - d by ring] at hdup
    have h1 : Real.Gamma (((d : ℝ) + 1) / 2) = x * Real.Gamma x := by
      rw [← Real.Gamma_add_one hx0.ne', hx]
      congr 1
      ring
    have h2 : Real.Gamma ((d : ℝ) / 2) = ((d : ℝ) / 2 - 1) * Real.Gamma (((d : ℝ) - 2) / 2) := by
      rw [show ((d : ℝ) - 2) / 2 = d / 2 - 1 by ring,
        ← Real.Gamma_add_one (by linarith : (d : ℝ) / 2 - 1 ≠ 0), sub_add_cancel]
    have h3 : (2 : ℝ) ^ ((d : ℝ) - 2 - 1) * 2 ^ (2 - (d : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_add two_pos, show (d : ℝ) - 2 - 1 + (2 - d) = -1 by ring,
        Real.rpow_neg_one, one_div]
    have hG : Real.Gamma ((d : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have key : Real.Gamma x * Real.Gamma (((d : ℝ) - 2) / 2) =
        Real.Gamma ((d : ℝ) - 1) * 2 ^ (2 - (d : ℝ)) * √Real.pi / ((d : ℝ) / 2 - 1) := by
      rw [eq_div_iff (by linarith : (d : ℝ) / 2 - 1 ≠ 0), ← hdup, h2]
      ring
    have hy : (2 : ℝ) ^ (2 - (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have : (d : ℝ) / 2 - 1 ≠ 0 := by linarith
    rw [h1, mul_assoc x, key, eq_div_of_mul_eq hy h3, hx]
    rw [show (2 : ℝ) * d - 4 = 4 * (d / 2 - 1) by ring]
    field_simp
    ring

/-- `k B_k = (k+d-2) B_{k-1}` for `B_k = binom(d+k-2, k)`. -/
private theorem choose_rec (hd : 2 ≤ d) (m : ℕ) :
    ((m : ℝ) + 1) * ((d + (m + 1) - 2).choose (m + 1) : ℝ) =
      (m + d - 1) * ((d + m - 2).choose m : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (d + m - 2) m
  rw [show d + m - 2 + 1 = d + (m + 1) - 2 by omega] at h
  have h' := congrArg (fun n : ℕ ↦ (n : ℝ)) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h'
  rw [Nat.cast_sub (by omega : 2 ≤ d + (m + 1))] at h'
  push_cast at h'
  linear_combination (-1 : ℝ) * h'

private theorem integralQ_comm (d k j : ℕ) : integralQ d k j = integralQ d j k := by
  simp only [integralQ, mul_comm ((gegenbauerPoly d k).eval _)]

private theorem integralQ_eq_jacobiMeasure (d k j : ℕ) : integralQ d k j =
    ∫ t, (gegenbauerPoly d k * gegenbauerPoly d j).eval t
      ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 2) ((d : ℝ) / 2 - 1) := by
  rw [Polynomial.integral_jacobiMeasure, integralQ]
  simp only [Polynomial.eval_mul, smul_eq_mul]

/-- `∫ (1 - t) C_m C_j` for the weight of `Q` is the scalar product of `C_m` and `C_j`. -/
private theorem integral_one_sub_mul_gegenbauer (hd : 3 ≤ d) (m j : ℕ) :
    ∫ t, ((1 - Polynomial.X) * (gegenbauerPoly d m * gegenbauerPoly d j)).eval t
      ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 2) ((d : ℝ) / 2 - 1) =
    if m = j then
      (d - 2) / (2 * m + d - 1) * ((d + m - 2).choose m : ℝ) * integralQ d 0 0 else 0 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : sphereArea (d - 1) / sphereArea d ≠ 0 :=
    (div_pos (sphereArea_pos _) (sphereArea_pos _)).ne'
  have h := integral_gegenbauerPoly_mul (d := d) (by omega) m j
  have hw : ∫ t, ((1 - Polynomial.X) * (gegenbauerPoly d m * gegenbauerPoly d j)).eval t
        ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 2) ((d : ℝ) / 2 - 1) =
      ∫ t in Ioo (-1 : ℝ) 1, (gegenbauerPoly d m).eval t * (gegenbauerPoly d j).eval t *
        (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) := by
    rw [Polynomial.integral_jacobiMeasure]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 ≤ 1 + t := by linarith [ht.1]
    have h3 : (1 - t) ^ ((d : ℝ) / 2 - 1) = (1 - t) ^ ((d : ℝ) / 2 - 2) * (1 - t) := by
      nth_rewrite 3 [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add h1]
      congr 1
      ring
    simp only [smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X]
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2, h3]
    ring
  -- `κ Q_{0,0} = (d-1)/(d-2)`
  have hq : sphereArea (d - 1) / sphereArea d * integralQ d 0 0 = (d - 1) / (d - 2) := by
    obtain ⟨h1, h2⟩ := contEnergy_two hd
    rw [h2] at h1
    have h3 : (d : ℝ) - 2 ≠ 0 := by linarith
    have h5 : ((d : ℝ) - 1) / (d - 2) = 2 * (((d : ℝ) - 1) / (2 * d - 4)) := by
      rw [show (2 : ℝ) * d - 4 = 2 * (d - 2) by ring]
      field_simp
    rw [h5, ← h1]
    ring
  rw [hw]
  refine mul_left_cancel₀ hκ (h.trans ?_)
  split_ifs
  · have h3 : (d : ℝ) - 2 ≠ 0 := by linarith
    have h6 : (2 : ℝ) * m + d - 1 ≠ 0 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact (show (0 : ℝ) < 2 * m + d - 1 by linarith).ne'
    rw [show sphereArea (d - 1) / sphereArea d * ((d - 2) / (2 * m + d - 1) *
          ((d + m - 2).choose m : ℝ) * integralQ d 0 0) =
        (d - 2) / (2 * m + d - 1) * ((d + m - 2).choose m : ℝ) *
          (sphereArea (d - 1) / sphereArea d * integralQ d 0 0) by ring, hq]
    field_simp
  · rw [mul_zero]

/-- The recursion of `Q_{k,j}` for `k = 1`. -/
private theorem integralQ_one (hd : 3 ≤ d) (j : ℕ) :
    integralQ d 1 j = (d - 1) * integralQ d 0 j -
      if 0 = j then (d - 2) * integralQ d 0 0 else 0 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hint := Polynomial.integrable_eval_jacobiMeasure (α := (d : ℝ) / 2 - 2)
    (β := (d : ℝ) / 2 - 1) (by linarith) (by linarith)
  have h1 : gegenbauerPoly d 1 * gegenbauerPoly d j =
      Polynomial.C ((d : ℝ) - 1) * (gegenbauerPoly d 0 * gegenbauerPoly d j -
        (1 - Polynomial.X) * (gegenbauerPoly d 0 * gegenbauerPoly d j)) := by
    have h : gegenbauerPoly d 1 = Polynomial.C ((d : ℝ) - 1) * Polynomial.X := by
      rw [gegenbauerPoly, Polynomial.gegenbauer_one,
        show 2 * (((d : ℝ) - 1) / 2) = d - 1 by ring]
    have h0 : gegenbauerPoly d 0 = 1 := Polynomial.gegenbauer_zero _
    rw [h, h0]
    ring
  rw [integralQ_eq_jacobiMeasure, h1]
  simp only [Polynomial.eval_C_mul, Polynomial.eval_sub (p := gegenbauerPoly d 0 * _)]
  rw [integral_const_mul, integral_sub (hint _) (hint _), integral_one_sub_mul_gegenbauer hd,
    ← integralQ_eq_jacobiMeasure]
  split_ifs
  · have h2 : (d : ℝ) - 1 ≠ 0 := by linarith
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      mul_one]
    field_simp
  · ring

/-- The recursion of `Q_{k,j}` for `k = m + 2`. -/
private theorem integralQ_add_two (hd : 3 ≤ d) (m j : ℕ) :
    ((m : ℝ) + 2) * integralQ d (m + 2) j =
      (2 * m + d + 1) * integralQ d (m + 1) j - (m + d - 1) * integralQ d m j -
        if m + 1 = j then (d - 2) * ((d + (m + 1) - 2).choose (m + 1) : ℝ) * integralQ d 0 0
        else 0 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hint := Polynomial.integrable_eval_jacobiMeasure (α := (d : ℝ) / 2 - 2)
    (β := (d : ℝ) / 2 - 1) (by linarith) (by linarith)
  have hsub : ∀ p q : Polynomial ℝ, Integrable (fun t ↦ p.eval t - q.eval t)
      (Polynomial.jacobiMeasure ((d : ℝ) / 2 - 2) ((d : ℝ) / 2 - 1)) := fun p q ↦
    (hint p).sub (hint q)
  have h1 : Polynomial.C ((m : ℝ) + 2) * (gegenbauerPoly d (m + 2) * gegenbauerPoly d j) =
      Polynomial.C (2 * (m : ℝ) + d + 1) * (gegenbauerPoly d (m + 1) * gegenbauerPoly d j -
          (1 - Polynomial.X) * (gegenbauerPoly d (m + 1) * gegenbauerPoly d j)) -
        Polynomial.C ((m : ℝ) + d - 1) * (gegenbauerPoly d m * gegenbauerPoly d j) := by
    rw [← mul_assoc, gegenbauerPoly_succ_succ]
    ring
  have h2 := congrArg (fun p : Polynomial ℝ ↦ ∫ t, p.eval t
    ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 2) ((d : ℝ) / 2 - 1)) h1
  simp only [Polynomial.eval_sub, Polynomial.eval_C_mul] at h2
  rw [integral_const_mul,
    integral_sub ((hsub _ _).const_mul _) ((hint _).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (hint _) (hint _),
    integral_one_sub_mul_gegenbauer hd] at h2
  simp only [← integralQ_eq_jacobiMeasure] at h2
  rw [h2]
  split_ifs
  · have h3 : (2 : ℝ) * ((m + 1 : ℕ) : ℝ) + d - 1 = 2 * m + d + 1 := by
      push_cast
      ring
    have h4 : (2 : ℝ) * m + d + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact (show (0 : ℝ) < 2 * m + d + 1 by linarith).ne'
    rw [h3]
    field_simp
    ring
  · ring

/-- Claim 1 of the proof of Lemma 3: `Q_{k,0} = Q_{0,0}`. -/
private theorem integralQ_right_zero (hd : 3 ≤ d) (k : ℕ) :
    integralQ d k 0 = integralQ d 0 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      rw [integralQ_one hd, ite_eq_left rfl]
      ring
    | m + 2 =>
      have h := integralQ_add_two hd m 0
      rw [ih (m + 1) (by omega), ih m (by omega), ite_eq_right (by omega), sub_zero] at h
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      refine mul_left_cancel₀ h2 (h.trans ?_)
      ring

/-- `Q_{k,j} = binom(d+min(k,j)-2, min(k,j)) Q_{0,0}`. -/
private theorem integralQ_eq_min (hd : 3 ≤ d) (k j : ℕ) :
    integralQ d k j = ((d + min k j - 2).choose (min k j) : ℝ) * integralQ d 0 0 := by
  have hd2 : 2 ≤ d := by omega
  have h0 : ∀ j, integralQ d 0 j = integralQ d 0 0 := fun j ↦ by
    rw [integralQ_comm, integralQ_right_zero hd]
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    match k with
    | 0 => simp [h0 j]
    | 1 =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [integralQ_right_zero hd]
      rw [integralQ_one hd, h0, ite_eq_right (by omega), sub_zero, min_eq_left (by omega),
        show d + 1 - 2 = d - 1 by omega, Nat.choose_one_right, Nat.cast_sub (by omega),
        Nat.cast_one]
    | m + 2 =>
      have h := integralQ_add_two hd m j
      rw [ih (m + 1) (by omega), ih m (by omega)] at h
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      refine mul_left_cancel₀ hm (h.trans ?_)
      have r1 := choose_rec hd2 m
      have r2 := choose_rec hd2 (m + 1)
      rw [show m + 1 + 1 = m + 2 by omega] at r2
      push_cast at r2
      rcases lt_trichotomy (m + 1) j with hj | hj | hj
      · rw [ite_eq_right hj.ne, min_eq_left (show m + 2 ≤ j by omega), min_eq_left hj.le,
          min_eq_left (show m ≤ j by omega)]
        linear_combination (integralQ d 0 0) * r1 - (integralQ d 0 0) * r2
      · subst hj
        rw [ite_eq_left rfl, min_eq_right (show m + 1 ≤ m + 2 by omega), min_self,
          min_eq_left (show m ≤ m + 1 by omega)]
        linear_combination (integralQ d 0 0) * r1
      · rw [ite_eq_right hj.ne', min_eq_right (show j ≤ m + 2 by omega),
          min_eq_right (show j ≤ m + 1 by omega), min_eq_right (show j ≤ m by omega)]
        ring

/-- **Lemma 3.** -/
theorem integralQ_eq (hd : 3 ≤ d) {k j : ℕ} (hkj : k ≤ j) :
    integralQ d k j = ((d + k - 2).choose k : ℝ) * integralQ d 0 0 ∧
      integralQ d j k = ((d + k - 2).choose k : ℝ) * integralQ d 0 0 := by
  refine ⟨?_, ?_⟩
  · rw [integralQ_eq_min hd, min_eq_left hkj]
  · rw [integralQ_eq_min hd, min_eq_right hkj]

/-- The sum of Theorem 6. -/
@[expose] noncomputable def energySum (d : ℕ) (a : ℕ →₀ ℝ) : ℝ :=
  ∑ l ∈ a.support, a l * ((d + l - 2).choose l : ℝ) *
    (a l + 2 * ∑ j ∈ a.support with l < j, a j)

/-- The double sum with the minimum is `energySum`. -/
theorem sum_sum_min (s : Finset ℕ) (x B : ℕ → ℝ) :
    ∑ k ∈ s, ∑ j ∈ s, x k * x j * B (min k j) =
      ∑ l ∈ s, x l * B l * (x l + 2 * ∑ j ∈ s with l < j, x j) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h ↦ lt_irrefl m (hm m h)
    have h1 : ∀ k ∈ s, x k * x m * B (min k m) = x k * B k * x m := fun k hk ↦ by
      rw [min_eq_left (hm k hk).le]
      ring
    have h2 : ∀ k ∈ s, x m * x k * B (min m k) = x k * B k * x m := fun k hk ↦ by
      rw [min_eq_right (hm k hk).le]
      ring
    have h3 : ∀ l ∈ s, x l * B l * (x l + 2 * ∑ j ∈ insert m s with l < j, x j) =
        x l * B l * (x l + 2 * ∑ j ∈ s with l < j, x j) + 2 * (x l * B l * x m) := fun l hl ↦ by
      rw [Finset.filter_insert, ite_eq_left (hm l hl), Finset.sum_insert (by simp [hms])]
      ring
    have h4 : (insert m s).filter (fun j ↦ m < j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact lt_irrefl _
      · exact (hm j hj).not_gt
    simp only [Finset.sum_insert hms]
    rw [h4, Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_congr rfl h3, Finset.sum_add_distrib, ih, ← Finset.mul_sum, min_self,
      Finset.sum_empty]
    ring

/-- **Theorem 6.** The expected energy for `s = 2` and `d ≥ 3`. -/
theorem integral_rieszEnergy_two (hd : 3 ≤ d) {a : ℕ →₀ ℝ} (ha : IsIsotropicCoeff d n a) :
    ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d a) n =
      contEnergy d 2 * ((n : ℝ) ^ 2 - energySum d a) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hK, hn⟩ := ha.isProjectionKernel (by omega)
  rw [integral_rieszEnergy_isotropic hd1 hK hn (g := fun t ↦ (isotropicFun d a t : ℂ))
    (fun _ _ ↦ rfl) (s := 2) (by linarith), show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hint := Polynomial.integrable_eval_jacobiMeasure (α := (d : ℝ) / 2 - 2)
    (β := (d : ℝ) / 2 - 1) (by linarith) (by linarith)
  have hI : ∫ t in Ioo (-1 : ℝ) 1, ‖(isotropicFun d a t : ℂ)‖ ^ 2 *
        (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) / (1 - t) ^ (1 : ℝ) =
      energySum d a * integralQ d 0 0 := by
    set p : Polynomial ℝ := ∑ k ∈ a.support, Polynomial.C (a k) * gegenbauerPoly d k with hp
    have hpe : ∀ t, p.eval t = isotropicFun d a t := fun t ↦ by
      simp only [hp, isotropicFun, Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_C_mul]
    have h1 : ∫ t in Ioo (-1 : ℝ) 1, ‖(isotropicFun d a t : ℂ)‖ ^ 2 *
          (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) / (1 - t) ^ (1 : ℝ) =
        ∫ t, (p * p).eval t
          ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 2) ((d : ℝ) / 2 - 1) := by
      rw [Polynomial.integral_jacobiMeasure]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 ≤ 1 + t := by linarith [ht.1]
      have h3 : (1 - t) ^ ((d : ℝ) / 2 - 1) = (1 - t) ^ ((d : ℝ) / 2 - 2) * (1 - t) := by
        nth_rewrite 3 [← Real.rpow_one (1 - t)]
        rw [← Real.rpow_add h1]
        congr 1
        ring
      simp only [smul_eq_mul, Polynomial.eval_mul, hpe, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.rpow_one]
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2, h3]
      field_simp
    have h2 : p * p = ∑ k ∈ a.support, ∑ j ∈ a.support,
        Polynomial.C (a k * a j) * (gegenbauerPoly d k * gegenbauerPoly d j) := by
      rw [hp, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.C_mul]
      ring
    have h3 : ∫ t, (p * p).eval t
          ∂Polynomial.jacobiMeasure ((d : ℝ) / 2 - 2) ((d : ℝ) / 2 - 1) =
        ∑ k ∈ a.support, ∑ j ∈ a.support, a k * a j * integralQ d k j := by
      simp only [h2, Polynomial.eval_finsetSum, Polynomial.eval_C_mul]
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ (hint _).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hint _).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integralQ_eq_jacobiMeasure]
    rw [h1, h3, energySum,
      ← sum_sum_min a.support (fun k ↦ a k) (fun m ↦ ((d + m - 2).choose m : ℝ)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integralQ_eq_min hd]
    ring
  rw [hI, ← (contEnergy_two hd).1]
  ring

/-- **Corollary 8.** -/
theorem integral_rieszEnergy_two_harmonicEnsemble (hd : 3 ≤ d) (L : ℕ) :
    ∫ x, rieszEnergy 2 x ∂harmonicEnsemble d L = contEnergy d 2 * ((dimPoly d L : ℝ) ^ 2 -
      ∑ l ∈ Finset.range (L + 1), (2 * l + d - 1) / (d - 1) * ((d + l - 2).choose l : ℝ) *
        ((2 * l + d - 1) / (d - 1) +
          2 * ∑ j ∈ Finset.Icc (l + 1) L, (2 * (j : ℝ) + d - 1) / (d - 1))) := by
  have hd2 : 2 ≤ d := by omega
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [harmonicEnsemble, ← isotropicKernel_harmonicCoeff hd2,
    integral_rieszEnergy_two hd (isIsotropicCoeff_harmonicCoeff hd2 L), energySum]
  have hv : ∀ l ∈ Finset.range (L + 1), harmonicCoeff d L l = (2 * l + d - 1) / (d - 1) :=
    fun l hl ↦ by rw [harmonicCoeff, Finsupp.indicator_of_mem hl]
  have hs : (harmonicCoeff d L).support = Finset.range (L + 1) := by
    refine Finset.Subset.antisymm (Finsupp.support_indicator_subset _ _) fun l hl ↦ ?_
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [Finsupp.mem_support_iff, hv l hl]
    exact (div_pos (by linarith) (by linarith)).ne'
  rw [hs]
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hf : (Finset.range (L + 1)).filter (fun j ↦ l < j) = Finset.Icc (l + 1) L := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hv l hl, hf]
  congr 3
  refine Finset.sum_congr rfl fun j hj ↦ hv j ?_
  rw [Finset.mem_range]
  have := (Finset.mem_Icc.1 hj).2
  omega

/-- The increment of the double sum with the minimum. -/
private theorem sum_sum_min_range_succ (c B : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), c k * c j * B (min k j) -
        ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range m, c k * c j * B (min k j) =
      c m * (c m * B m + 2 * ∑ k ∈ Finset.range m, c k * B k) := by
  have h1 : ∀ k ∈ Finset.range m, c k * c m * B (min k m) = c m * (c k * B k) := fun k hk ↦ by
    rw [min_eq_left (Finset.mem_range.1 hk).le]
    ring
  have h2 : ∀ k ∈ Finset.range m, c m * c k * B (min m k) = c m * (c k * B k) := fun k hk ↦ by
    rw [min_eq_right (Finset.mem_range.1 hk).le]
    ring
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib, min_self]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum]
  ring

/-- `(n+1)^{d+2} - n^{d+2} ∼ (d+2) n^{d+1}`. -/
private theorem tendsto_pow_sub_pow_div (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (d + 2) - (n : ℝ) ^ (d + 2)) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 (d + 2)) := by
  have h : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (d + 2), (1 + 1 / (n : ℝ)) ^ i) atTop
      (𝓝 (∑ i ∈ Finset.range (d + 2), ((1 : ℝ) + 0) ^ i)) :=
    tendsto_finsetSum _ fun i _ ↦
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).pow i
  simp only [add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_ofNat] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h1 := geom_sum_mul (1 + 1 / (n : ℝ)) (d + 2)
  rw [add_sub_cancel_left] at h1
  have h2 : (1 + 1 / (n : ℝ)) ^ (d + 2) = ((n : ℝ) + 1) ^ (d + 2) / (n : ℝ) ^ (d + 2) := by
    rw [← div_pow, add_div, div_self hn']
  rw [h2] at h1
  have h3 : ∑ i ∈ Finset.range (d + 2), (1 + 1 / (n : ℝ)) ^ i =
      (((n : ℝ) + 1) ^ (d + 2) / (n : ℝ) ^ (d + 2) - 1) * n := by
    rw [← h1]
    field_simp
  rw [h3]
  field_simp
  ring

/-- Summation of an asymptotic expansion: if `T_{n+1} - T_n ∼ A (d+2) n^{d+1}` then
`T_n ∼ A n^{d+2}`. -/
private theorem tendsto_div_pow_of_increment (d : ℕ) {T : ℕ → ℝ} (hT : T 0 = 0) {A : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ (T (n + 2) - T (n + 1)) / ((n : ℝ) + 1) ^ (d + 1)) atTop
      (𝓝 (A * (d + 2)))) :
    Tendsto (fun n : ℕ ↦ T n / (n : ℝ) ^ (d + 2)) atTop (𝓝 A) := by
  set g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (d + 2) - (n : ℝ) ^ (d + 2)
  have hgpos : ∀ n, 0 ≤ g n := fun n ↦
    sub_nonneg.2 (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _)
  set f : ℕ → ℝ := fun n ↦ T (n + 1) - T n - A * g n with hf
  have hfg : f =o[atTop] g := by
    have hg0 : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
      refine Eventually.of_forall fun n ↦ (sub_pos.2 ?_).ne'
      exact pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg n) (by omega)
    rw [isLittleO_iff_tendsto' (hg0.mono fun n hn h ↦ absurd h hn),
      ← tendsto_add_atTop_iff_nat 1]
    have h2 : Tendsto (fun n : ℕ ↦ g (n + 1) / ((n : ℝ) + 1) ^ (d + 1)) atTop (𝓝 (d + 2)) := by
      refine ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_sub_pow_div d)).congr fun n ↦ ?_
      simp only [g, Nat.cast_add, Nat.cast_one]
    have h3 := (h1.div h2 (by positivity)).sub_const A
    rw [mul_div_cancel_right₀ _ (by positivity : (d : ℝ) + 2 ≠ 0), sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hg0] with n hn
    have h7 : ((n : ℝ) + 1) ^ (d + 1) ≠ 0 := by positivity
    simp only [hf, Pi.div_apply]
    rw [div_div_div_cancel_right₀ h7]
    simp only [sub_div, mul_div_cancel_right₀ _ hn]
  have hgsum : ∀ n, ∑ i ∈ Finset.range n, g i = (n : ℝ) ^ (d + 2) := fun n ↦ by
    have h := Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ (d + 2)) n
    simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero] at h
    rw [zero_pow (by omega), sub_zero] at h
    exact h
  have hfsum : ∀ n, ∑ i ∈ Finset.range n, f i = T n - A * (n : ℝ) ^ (d + 2) := fun n ↦ by
    have h := Finset.sum_range_sub T n
    rw [hT, sub_zero] at h
    simp only [hf]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, hgsum]
  have h := (hfg.sum_range hgpos (by
    simp only [hgsum]
    exact (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  have h' := h.add_const A
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ^ (d + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn)
  change _ = T n / (n : ℝ) ^ (d + 2)
  rw [hfsum, hgsum, sub_div, mul_div_cancel_right₀ _ hn', sub_add_cancel]

/-- The sum of Corollary 8 is asymptotically `8 L^{d+2} / ((d-1) (d+2) d!)`. -/
private theorem tendsto_sum_sum_min (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (2 * (k : ℝ) + d - 1) / (d - 1) * ((2 * (j : ℝ) + d - 1) / (d - 1)) *
          ((d + min k j - 2).choose (min k j) : ℝ)) / (n : ℝ) ^ (d + 2)) atTop
      (𝓝 (8 / ((d - 1) * (d + 2) * d.factorial))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  set c : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + d - 1) / (d - 1) with hc
  set B : ℕ → ℝ := fun k ↦ ((d + k - 2).choose k : ℝ)
  set T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
    c k * c j * B (min k j) with hT
  set A : ℝ := 8 / ((d - 1) * (d + 2) * d.factorial) with hA
  have hπ : ∀ n, ∑ k ∈ Finset.range (n + 1), c k * B k = dimPoly d n := fun n ↦ by
    have h := sum_gegenbauerPoly_eq hd2 n 1
    rw [div_mul_cancel₀ _ (eval_one_jacobiPoly_pos d n).ne'] at h
    simpa only [eval_one_gegenbauerPoly hd2] using h
  have hΔ : ∀ n, T (n + 2) - T (n + 1) = c (n + 1) * (dimPoly d (n + 1) + dimPoly d n) := by
    intro n
    simp only [hT]
    rw [sum_sum_min_range_succ c B (n + 1), hπ n, ← hπ (n + 1),
      Finset.sum_range_succ _ (n + 1), hπ n]
    ring
  -- the limits
  have h0 : ∀ a : ℝ, Tendsto (fun n : ℕ ↦ a / ((n : ℝ) + 1)) atTop (𝓝 0) := fun a ↦ by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
    rw [mul_zero] at this
    exact this.congr fun n ↦ by ring
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hc1 : Tendsto (fun n : ℕ ↦ c (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 (2 / (d - 1))) := by
    have h := (h0 1).const_add (2 / ((d : ℝ) - 1))
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [hc]
    push_cast
    field_simp
    ring
  have hp := tendsto_dimPoly_div_pow (d := d) hd1
  have hp1 : Tendsto (fun n : ℕ ↦ (dimPoly d (n + 1) : ℝ) / ((n : ℝ) + 1) ^ d) atTop
      (𝓝 (2 / d.factorial)) := by
    exact_mod_cast (tendsto_add_atTop_iff_nat 1).2 hp
  have hp0 : Tendsto (fun n : ℕ ↦ (dimPoly d n : ℝ) / ((n : ℝ) + 1) ^ d) atTop
      (𝓝 (2 / d.factorial)) := by
    have h := hp.mul (hr.pow d)
    rw [one_pow, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [div_pow]
    field_simp
  refine tendsto_div_pow_of_increment d (by simp) ?_
  have h4 : 2 / ((d : ℝ) - 1) * (2 / d.factorial + 2 / d.factorial) = A * (d + 2) := by
    have h5 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h6 : (d.factorial : ℝ) ≠ 0 := by positivity
    rw [hA]
    field_simp
    ring
  rw [← h4]
  refine (hc1.mul (hp1.add hp0)).congr fun n ↦ ?_
  rw [hΔ, pow_succ]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Remark 5.** The asymptotic expansion for `s = 2`, from Corollary 8. -/
theorem isLittleO_integral_rieszEnergy_two (hd : 3 ≤ d) :
    (fun L : ℕ ↦ ∫ x, rieszEnergy 2 x ∂harmonicEnsemble d L - contEnergy d 2 *
      ((dimPoly d L : ℝ) ^ 2 - 4 * (dimPoly d L : ℝ) ^ (1 + 2 / (d : ℝ)) / ((d + 2) * (d - 1)) *
        ((d.factorial : ℝ) / 2) ^ (2 / (d : ℝ)))) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) ^ (1 + 2 / (d : ℝ)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set c : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + d - 1) / (d - 1) with hc
  set S : ℕ → ℝ := fun L ↦ ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
    c k * c j * ((d + min k j - 2).choose (min k j) : ℝ) with hS
  set p : ℝ := 1 + 2 / (d : ℝ) with hp
  set A : ℝ := 8 / ((d - 1) * (d + 2) * d.factorial) with hA
  set D : ℝ := 4 / ((d + 2) * (d - 1)) * ((d.factorial : ℝ) / 2) ^ (2 / (d : ℝ)) with hD
  have hE : ∀ L, ∫ x, rieszEnergy 2 x ∂harmonicEnsemble d L =
      contEnergy d 2 * ((dimPoly d L : ℝ) ^ 2 - S L) := fun L ↦ by
    have hv : ∀ l ∈ Finset.range (L + 1), harmonicCoeff d L l = c l :=
      fun l hl ↦ by rw [harmonicCoeff, Finsupp.indicator_of_mem hl]
    have hs : (harmonicCoeff d L).support = Finset.range (L + 1) := by
      refine Finset.Subset.antisymm (Finsupp.support_indicator_subset _ _) fun l hl ↦ ?_
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      rw [Finsupp.mem_support_iff, hv l hl]
      exact (div_pos (by linarith) (by linarith)).ne'
    rw [harmonicEnsemble, ← isotropicKernel_harmonicCoeff hd2,
      integral_rieszEnergy_two hd (isIsotropicCoeff_harmonicCoeff hd2 L), energySum, hs, hS]
    dsimp only
    rw [sum_sum_min (Finset.range (L + 1)) c fun m ↦ ((d + m - 2).choose m : ℝ)]
    congr 2
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hv l hl, Finset.sum_congr rfl fun j hj ↦ hv j (Finset.mem_filter.1 hj).1]
  have hS1 : Tendsto (fun L : ℕ ↦ S L / ((L : ℝ) + 1) ^ (d + 2)) atTop (𝓝 A) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 (tendsto_sum_sum_min hd)).congr fun L ↦ ?_
    simp only [hS, hc, Nat.cast_add, Nat.cast_one]
  have hr : Tendsto (fun L : ℕ ↦ ((L : ℝ) + 1) / L) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [add_div, div_self (Nat.cast_ne_zero.2 hn)]
  have h2f : (0 : ℝ) < 2 / d.factorial := by positivity
  have hπ := (tendsto_dimPoly_div_pow (d := d) hd1).rpow_const (p := p) (Or.inl h2f.ne')
  have hlim : Tendsto (fun L : ℕ ↦ S L / (dimPoly d L : ℝ) ^ p) atTop
      (𝓝 (A * 1 ^ (d + 2) / (2 / d.factorial) ^ p)) := by
    refine ((hS1.mul (hr.pow (d + 2))).div hπ (Real.rpow_pos_of_pos h2f _).ne').congr' ?_
    filter_upwards [eventually_ne_atTop 0] with L hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
    have h1 : ((L : ℝ) ^ d) ^ p = (L : ℝ) ^ (d + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL'.le, ← Real.rpow_natCast]
      congr 1
      have : (d : ℝ) ≠ 0 := by positivity
      rw [hp, Nat.cast_add, Nat.cast_ofNat]
      field_simp
    have h2 : (0 : ℝ) < (dimPoly d L : ℝ) ^ p :=
      Real.rpow_pos_of_pos (by exact_mod_cast dimPoly_pos d L) _
    have h3 : ((L : ℝ) + 1) ^ (d + 2) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity), h1, div_pow]
    field_simp
  have hval : A * 1 ^ (d + 2) / (2 / d.factorial) ^ p = D := by
    have h1 : (d.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (2 / (d.factorial : ℝ)) ^ p =
        2 / d.factorial / ((d.factorial : ℝ) / 2) ^ (2 / (d : ℝ)) := by
      rw [hp, Real.rpow_add h2f, Real.rpow_one, div_eq_mul_inv (2 / (d.factorial : ℝ)),
        ← Real.inv_rpow (by positivity), inv_div]
    have h4 : ((d.factorial : ℝ) / 2) ^ (2 / (d : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [h3, one_pow, mul_one, hA, hD]
    field_simp
    ring
  rw [hval] at hlim
  have hpos : ∀ L : ℕ, (0 : ℝ) < (dimPoly d L : ℝ) ^ p := fun L ↦
    Real.rpow_pos_of_pos (by exact_mod_cast dimPoly_pos d L) _
  rw [isLittleO_iff_tendsto' (Eventually.of_forall fun L h ↦ absurd h (hpos L).ne')]
  have h := (hlim.sub_const D).const_mul (-contEnergy d 2)
  rw [sub_self, mul_zero] at h
  refine h.congr fun L ↦ ?_
  have h2 := (hpos L).ne'
  rw [hE, hD]
  field_simp
  ring

end HarmonicEnsemble
