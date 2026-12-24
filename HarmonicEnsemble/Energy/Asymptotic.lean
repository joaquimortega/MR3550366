/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Energy.Harmonic
public import HarmonicEnsemble.Special.HypergeometricLimit

/-!
# The asymptotic expansion of the Riesz energy, `0 < s < d`

Theorem 2 and Corollary 2 of the paper.

## Implementation notes

The limit of `F_L(s)` is taken from Corollary 7 and the theorem of Gauss; the paper uses
Proposition 6, which gives the same limit.

NOTEBOOK: a minus sign is missing in one display of the proof of Theorem 2.

NOTEBOOK: the paper compares `ℰ(s, n)` with `ℰ(s, π_{L+1})` and needs `s > d - 1` in Corollary 2.
Since `ℰ(s, n) / (n (n - 1))` increases with `n` (remove one point and average), the bound holds for
all `0 < s < d`. The general step is `minRieszEnergy_le_of_le_dimPoly`; Corollary 4 uses it too.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace HarmonicEnsemble

variable {d : ℕ}

/-- The constant `C_{s,d}` of Theorem 2, formula (8). -/
@[expose] noncomputable def constRiesz (s : ℝ) (d : ℕ) : ℝ :=
  2 ^ (s - s / d) * contEnergy d s * (d.factorial : ℝ) ^ (-1 + s / d) *
    (d * Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma ((1 + s) / 2) * Real.Gamma (d - s / 2)) /
      (√Real.pi * Real.Gamma (1 + s / 2) * Real.Gamma (1 + (s + d) / 2))

/-- The check of the constant (8). -/
private theorem constRiesz_eq (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    constRiesz s d = 2 ^ ((d : ℝ) - 1 - s) * (sphereArea (d - 1) / sphereArea d) *
        (Real.Gamma ((d - s) / 2) / (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2))) *
      (2 / d.factorial / (1 / Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2) *
      (1 / (2 / d.factorial) ^ (s / d)) *
      (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s) /
        (Real.Gamma (1 + s / 2) * Real.Gamma (1 + (d + s) / 2))) := by
  have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hd2 : (0 : ℝ) < d / 2 := by linarith
  have hf : (0 : ℝ) < d.factorial := Nat.cast_pos.2 (Nat.factorial_pos d)
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h1 : Real.Gamma (1 + (d : ℝ) / 2) = d / 2 * Real.Gamma ((d : ℝ) / 2) := by
    rw [add_comm, Real.Gamma_add_one hd2.ne']
  have h2 : Real.Gamma (1 + s) =
      2 ^ s * Real.Gamma ((1 + s) / 2) * Real.Gamma (1 + s / 2) / √Real.pi := by
    rw [eq_div_iff hπ, mul_comm, sqrt_pi_mul_Gamma, add_sub_cancel_left,
      show (1 + s + 1) / 2 = 1 + s / 2 by ring]
    ring
  have e1 : (2 : ℝ) ^ (s - s / d) = 2 ^ s / 2 ^ (s / d) := Real.rpow_sub two_pos _ _
  have e2 : (d.factorial : ℝ) ^ (-1 + s / d) = (d.factorial : ℝ) ^ (s / d) / d.factorial := by
    rw [Real.rpow_add hf, Real.rpow_neg_one, inv_mul_eq_div]
  have e3 : (2 / (d.factorial : ℝ)) ^ (s / d) = 2 ^ (s / d) / (d.factorial : ℝ) ^ (s / d) :=
    Real.div_rpow zero_le_two hf.le _
  have e4 : (2 : ℝ) ^ ((d : ℝ) - s - 1) = 2 ^ ((d : ℝ) - 1 - s) := by rw [sub_right_comm]
  rw [constRiesz, contEnergy_eq hd hsd, sphereArea_div hd, e1, e2, e3, e4,
    show (d : ℝ) / 2 + 1 = 1 + d / 2 by ring, show 1 + (s + (d : ℝ)) / 2 = 1 + (d + s) / 2 by ring,
    h2, h1]
  have h3 := (Real.Gamma_pos_of_pos hd2).ne'
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < d - s / 2)).ne'
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 + s / 2)).ne'
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 + (d + s) / 2)).ne'
  have h7 : (d.factorial : ℝ) ^ (s / d) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  have h8 : (2 : ℝ) ^ (s / d) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp
  exact div_self (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((d : ℝ) * 2 - s) / 2)).ne'

/-- The three limits in the proof of Theorem 2, and the value of the constant (8). -/
private theorem tendsto_energy_quotient (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Tendsto (fun L : ℕ ↦ 2 ^ ((d : ℝ) - 1 - s) * (sphereArea (d - 1) / sphereArea d) *
        (Real.Gamma ((d - s) / 2) / (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2))) *
      ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1 ^ 2) *
      (constL s d L / (dimPoly d L : ℝ) ^ (s / d)) * hypF d L s) atTop
      (𝓝 (constRiesz s d)) := by
  have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hd0 : (0 : ℝ) < d := by linarith
  have : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < 2 / d.factorial := by positivity
  have hπ := tendsto_dimPoly_div_pow hd
  have hP : Tendsto (fun L : ℕ ↦ (jacobiPoly d L).eval 1 / (L : ℝ) ^ ((d : ℝ) / 2)) atTop
      (𝓝 (1 / Real.Gamma ((d : ℝ) / 2 + 1))) := by
    have h := (tendsto_Gamma_div ((d : ℝ) / 2 + 1) 1).div_const (Real.Gamma ((d : ℝ) / 2 + 1))
    refine h.congr fun L ↦ ?_
    rw [eval_one_jacobiPoly_eq, add_sub_cancel_right]
    simp only [add_assoc]
    ring
  have hA : Tendsto (fun L : ℕ ↦ (dimPoly d L : ℝ) / (jacobiPoly d L).eval 1 ^ 2) atTop
      (𝓝 (2 / d.factorial / (1 / Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2)) := by
    refine (hπ.div (hP.pow 2) (by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
    have e : ((L : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (L : ℝ) ^ d := by
      rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_natCast (L : ℝ) d]
      congr 1
      push_cast
      ring
    rw [Pi.div_apply, div_pow, e, div_div_div_cancel_right₀ (pow_ne_zero _ hL0.ne')]
  have hB : Tendsto (fun L : ℕ ↦ constL s d L / (dimPoly d L : ℝ) ^ (s / d)) atTop
      (𝓝 (1 / (2 / d.factorial) ^ (s / d))) := by
    refine ((tendsto_constL_div d s).div (hπ.rpow_const (p := s / d) (Or.inl hf.ne'))
      (Real.rpow_pos_of_pos hf _).ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
    have e : ((L : ℝ) ^ d) ^ (s / d) = (L : ℝ) ^ s := by
      rw [← Real.rpow_natCast_mul hL0.le, mul_div_cancel₀ _ hd0.ne']
    rw [Pi.div_apply, Real.div_rpow (Nat.cast_nonneg _) (by positivity), e,
      div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hL0 _).ne']
  have h := (((tendsto_const_nhds (x := 2 ^ ((d : ℝ) - 1 - s) *
    (sphereArea (d - 1) / sphereArea d) * (Real.Gamma ((d - s) / 2) /
      (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2))))).mul hA).mul hB).mul
    (tendsto_hypF hs hsd)
  rw [genHypergeometric_limit_eq d (by linarith)] at h
  convert h using 2
  exact constRiesz_eq hd hs hsd

/-- **Theorem 2.** `𝔼 E_s = V_s n² - C_{s,d} n^{1+s/d} + o(n^{1+s/d})`, `n = π_L`. -/
theorem isLittleO_integral_rieszEnergy {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    (fun L : ℕ ↦ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L -
      (contEnergy d s * (dimPoly d L : ℝ) ^ 2 -
        constRiesz s d * (dimPoly d L : ℝ) ^ (1 + s / d))) =o[atTop]
      fun L ↦ (dimPoly d L : ℝ) ^ (1 + s / d) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    rw [h, Nat.cast_zero] at hsd
    exact lt_asymm hs hsd
  set K : ℝ := 2 ^ ((d : ℝ) - 1 - s) * (sphereArea (d - 1) / sphereArea d) *
    (Real.Gamma ((d - s) / 2) / (Real.Gamma (1 + (d : ℝ) / 2) * Real.Gamma (1 + s / 2)))
  set T : ℕ → ℝ := fun L ↦ K * ((dimPoly d L : ℝ) / (jacobiPoly d L).eval 1 ^ 2) *
    (constL s d L / (dimPoly d L : ℝ) ^ (s / d)) * hypF d L s with hT
  have hTlim : Tendsto T atTop (𝓝 (constRiesz s d)) := tendsto_energy_quotient hd hs hsd
  have h0 : Tendsto (fun L ↦ constRiesz s d - T L) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := constRiesz s d)).sub hTlim
  have key := (isBigO_refl (fun L : ℕ ↦ (dimPoly d L : ℝ) ^ (1 + s / d)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).2 h0)
  simp only [mul_one] at key
  refine key.congr_left fun L ↦ ?_
  have hπ : (0 : ℝ) < dimPoly d L := Nat.cast_pos.2 (dimPoly_pos d L)
  have hq : (dimPoly d L : ℝ) ^ (s / d) ≠ 0 := (Real.rpow_pos_of_pos hπ _).ne'
  rw [integral_rieszEnergy_harmonicEnsemble hd L (by linarith) hsd, Real.rpow_add hπ,
    Real.rpow_one]
  simp only [hT, K]
  field_simp
  ring

/-- `(1 - 1/n) / (1 - 1/m) → 1` when `n ≤ m`. -/
theorem tendsto_quotient {m : ℕ → ℕ} (hm : ∀ n, n ≤ m n) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / n / (((m n : ℝ) - 1) / m n)) atTop (𝓝 1) := by
  have hmtop : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have h2 := h1.div (h1.comp hmtop) one_ne_zero
  rwa [div_one] at h2

/-- The energy is nonnegative. -/
private theorem rieszEnergy_nonneg {n : ℕ} (s : ℝ) (x : Fin n → Sph d) : 0 ≤ rieszEnergy s x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    inv_nonneg.2 (Real.rpow_nonneg dist_nonneg s)

private theorem minRieszEnergy_nonneg (d : ℕ) (s : ℝ) (n : ℕ) : 0 ≤ minRieszEnergy d s n :=
  Real.iInf_nonneg fun x ↦ rieszEnergy_nonneg s x.val

private theorem minRieszEnergy_le {n : ℕ} (s : ℝ) {x : Fin n → Sph d}
    (hx : Function.Injective x) : minRieszEnergy d s n ≤ rieszEnergy s x :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact rieszEnergy_nonneg s y.val⟩
    (⟨x, hx⟩ : {x : Fin n → Sph d // Function.Injective x})

/-- There are `n` different points on the sphere. -/
private theorem nonempty_injective (hd : 1 ≤ d) (n : ℕ) :
    Nonempty {x : Fin n → Sph d // Function.Injective x} := by
  have : Infinite (Sph d) := by
    have h1 : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hd
    obtain ⟨v⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    refine Set.infinite_coe_iff.2 ((isPreconnected_sphere h1 _ _).infinite_of_nontrivial ?_)
    refine ⟨v, v.property, -v, by simp, fun h ↦ ?_⟩
    exact ne_neg_of_mem_unit_sphere ℝ v (Subtype.ext h)
  exact ⟨⟨_, ((Infinite.natEmbedding (Sph d)).injective.comp Fin.val_injective :
    Function.Injective fun i : Fin n ↦ Infinite.natEmbedding (Sph d) i.val)⟩⟩

/-- The minimal energy is at most the expected energy. -/
theorem minRieszEnergy_le_integral (hd : 1 ≤ d) (L : ℕ) {s : ℝ} (hsd : s < d + 2) :
    minRieszEnergy d s (dimPoly d L) ≤ ∫ x, rieszEnergy s x ∂harmonicEnsemble d L := by
  have : NeZero d := ⟨by omega⟩
  have hae : ∀ᵐ x ∂harmonicEnsemble d L, Function.Injective x :=
    ae_injective_dppMeasure (isProjectionKernel_harmonicKernel hd L) (hasTrace_harmonicKernel d L)
  calc minRieszEnergy d s (dimPoly d L)
      = ∫ _, minRieszEnergy d s (dimPoly d L) ∂harmonicEnsemble d L := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ _ := integral_mono_ae (integrable_const _)
        (integrable_rieszEnergy_harmonicEnsemble hd L hsd)
        (hae.mono fun x hx ↦ minRieszEnergy_le s hx)

/-- Removing one point, and summing over the removed point. -/
private theorem sum_rieszEnergy_succAbove {n : ℕ} (s : ℝ) (x : Fin (n + 1) → Sph d) :
    ∑ i : Fin (n + 1), rieszEnergy s (x ∘ i.succAbove) = (n - 1) * rieszEnergy s x := by
  set g : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun a b ↦ if b ≠ a then (dist (x a) (x b) ^ s)⁻¹ else 0 with hg
  have hself : ∀ a, g a a = 0 := fun a ↦ by simp [hg]
  have hE : rieszEnergy s x = ∑ a, ∑ b, g a b := by
    simp only [rieszEnergy, Finset.sum_filter, hg]
  have hi : ∀ i : Fin (n + 1), rieszEnergy s (x ∘ i.succAbove) =
      (∑ a, ∑ b, g a b) - ∑ b, g i b - ∑ a, g a i := by
    intro i
    have h1 : rieszEnergy s (x ∘ i.succAbove) =
        ∑ a : Fin n, ∑ b : Fin n, g (i.succAbove a) (i.succAbove b) := by
      simp only [rieszEnergy, Finset.sum_filter, hg, Function.comp_apply,
        ne_eq, Fin.succAbove_right_inj]
    have h2 : ∀ a, ∑ b : Fin n, g a (i.succAbove b) = ∑ b, g a b - g a i := fun a ↦ by
      rw [Fin.sum_univ_succAbove (g a) i]
      ring
    rw [h1]
    simp only [h2]
    rw [Finset.sum_sub_distrib,
      Fin.sum_univ_succAbove (fun a ↦ ∑ b, g a b) i,
      Fin.sum_univ_succAbove (fun a ↦ g a i) i, hself]
    ring
  simp only [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun i a ↦ g a i), hE]
  push_cast
  ring

/-- The inequality between `ℰ(s, n)` and `ℰ(s, n + 1)`, from removing one point. -/
private theorem minRieszEnergy_step (hd : 1 ≤ d) (s : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) + 1) * minRieszEnergy d s n ≤ ((n : ℝ) - 1) * minRieszEnergy d s (n + 1) := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have := nonempty_injective hd (n + 1)
  rw [mul_comm ((n : ℝ) - 1), ← div_le_iff₀ hn1]
  refine le_ciInf fun x ↦ ?_
  rw [div_le_iff₀ hn1, mul_comm (rieszEnergy s x.val), ← sum_rieszEnergy_succAbove]
  have h := Finset.card_nsmul_le_sum Finset.univ
    (fun i : Fin (n + 1) ↦ rieszEnergy s (x.val ∘ i.succAbove)) (minRieszEnergy d s n)
    fun i _ ↦ minRieszEnergy_le s (x.property.comp Fin.succAbove_right_injective)
  simpa using h

/-- A configuration of at most one point has no energy. -/
private theorem minRieszEnergy_of_le_one (d : ℕ) (s : ℝ) {n : ℕ} (hn : n ≤ 1) :
    minRieszEnergy d s n = 0 := by
  have h : ∀ x : Fin n → Sph d, rieszEnergy s x = 0 := fun x ↦ by
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    exact absurd (Subsingleton.elim j i) (Finset.mem_filter.1 hj).2
  simp only [minRieszEnergy, h, Real.iInf_const_zero]

/-- The minimal energy `ℰ(s, n)` increases with `n`. -/
theorem minRieszEnergy_mono (hd : 1 ≤ d) (s : ℝ) :
    Monotone (minRieszEnergy d s) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases le_or_gt n 1 with hn | hn
  · rw [minRieszEnergy_of_le_one d s hn]
    exact minRieszEnergy_nonneg d s _
  have h := minRieszEnergy_step hd s n hn
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := minRieszEnergy_nonneg d s (n + 1)
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity : (0 : ℝ) < n + 1)
  exact mul_le_mul_of_nonneg_right (by linarith) h0

/-- `ℰ(s, n) / (n (n - 1))` increases with `n`. -/
theorem minRieszEnergy_mul_le (hd : 1 ≤ d) (s : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (n : ℝ) * (n - 1) * minRieszEnergy d s m ≤ (m : ℝ) * (m - 1) * minRieszEnergy d s n := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) * (m - 1) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      exact mul_nonneg (by positivity) (by linarith)
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    rcases le_or_gt n 1 with hn | hn
    · rw [minRieszEnergy_of_le_one d s (hmn.trans hn), mul_zero]
      exact mul_nonneg hm0 (minRieszEnergy_nonneg d s _)
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < n - 1 := by linarith
    have hstep := minRieszEnergy_step hd s n hn
    refine le_of_mul_le_mul_left ?_ h1
    push_cast
    rw [add_sub_cancel_right]
    calc ((n : ℝ) - 1) * (((n : ℝ) + 1) * n * minRieszEnergy d s m)
        = ((n : ℝ) + 1) * ((n : ℝ) * (n - 1) * minRieszEnergy d s m) := by ring
      _ ≤ ((n : ℝ) + 1) * ((m : ℝ) * (m - 1) * minRieszEnergy d s n) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (m : ℝ) * (m - 1) * (((n : ℝ) + 1) * minRieszEnergy d s n) := by ring
      _ ≤ (m : ℝ) * (m - 1) * (((n : ℝ) - 1) * minRieszEnergy d s (n + 1)) :=
          mul_le_mul_of_nonneg_left hstep hm0
      _ = _ := by ring

/-! ### From `n = π_L` to all `n` -/

/-- For each `n` the least `π_L` that is at least `n` is `n (1 + o(1))`, and `L → ∞`. -/
private theorem exists_dimPoly_ge (hd : 1 ≤ d) :
    ∃ l : ℕ → ℕ, (∀ n, n ≤ dimPoly d (l n)) ∧ Tendsto l atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (dimPoly d (l n) : ℝ) / n) atTop (𝓝 1) := by
  have hex : ∀ n : ℕ, ∃ L, n ≤ dimPoly d L := fun n ↦ by
    obtain ⟨c, C, hc, -, h⟩ := exists_dimPoly_bounds hd
    obtain ⟨L, hL⟩ := exists_nat_ge ((n : ℝ) / c)
    refine ⟨L, Nat.cast_le.1 (le_trans ?_ (h L).1)⟩
    rw [div_le_iff₀' hc] at hL
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg L)) (by omega))
  set l : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hspec : ∀ n, n ≤ dimPoly d (l n) := fun n ↦ Nat.find_spec (hex n)
  have hltop : Tendsto l atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [eventually_gt_atTop (dimPoly d M)] with n hn
    refine le_of_not_gt fun h ↦ ?_
    exact absurd ((hspec n).trans (dimPoly_mono d h.le)) (not_le.2 hn)
  refine ⟨l, hspec, hltop, ?_⟩
  have hratio : Tendsto (fun L : ℕ ↦ (dimPoly d (L + 1) : ℝ) / dimPoly d L) atTop (𝓝 1) := by
    have h : Tendsto (fun L : ℕ ↦ ((L + 1 : ℕ) : ℝ) / L) atTop (𝓝 1) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
      push_cast
      field_simp
    simpa using tendsto_dimPoly_div hd one_pos h
  have hpred : Tendsto (fun n ↦ l n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hltop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hratio.comp hpred) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (Nat.cast_pos.2 hn), one_mul]
    exact Nat.cast_le.2 (hspec n)
  · filter_upwards [eventually_gt_atTop 1, hltop.eventually_gt_atTop 0] with n _ hln
    have hlt : dimPoly d (l n - 1) < n :=
      not_le.1 (Nat.find_min (hex n) (Nat.sub_one_lt hln.ne'))
    rw [Function.comp_apply, Nat.sub_add_cancel hln]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 (dimPoly_pos d _))
      (Nat.cast_le.2 hlt.le)

/-- The passage from `n = π_L` to all `n`, used in Corollaries 2 and 4. Suppose that
`ℰ(s, π_L) ≤ M(π_L) + o(π_L^p)` with `p ≤ 2`, and that the main term `M` is stable:
`n(n-1)/(m(m-1)) M(m) ≤ M(n) + o(n^p)` when `n ≤ m` and `m/n → 1`. Then
`ℰ(s, n) ≤ M(n) + o(n^p)` for all `n`. -/
theorem minRieszEnergy_le_of_le_dimPoly (hd : 1 ≤ d) (s : ℝ) {p : ℝ} (hp : p ≤ 2)
    (M : ℕ → ℝ)
    (hπ : ∀ ε > 0, ∀ᶠ L in atTop,
      minRieszEnergy d s (dimPoly d L) ≤ M (dimPoly d L) + ε * (dimPoly d L : ℝ) ^ p)
    (hM : ∀ m : ℕ → ℕ, (∀ n, n ≤ m n) → Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 1) →
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (n - 1) / (m n * (m n - 1)) * M (m n) ≤ M n + ε * (n : ℝ) ^ p) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ p) ∧
      ∀ n : ℕ, minRieszEnergy d s n ≤ M n + r n := by
  refine ⟨fun n ↦ max 0 (minRieszEnergy d s n - M n), ?_, fun n ↦ ?_⟩
  swap
  · linarith [le_max_right 0 (minRieszEnergy d s n - M n)]
  refine isLittleO_iff.2 fun ε hε ↦ ?_
  obtain ⟨l, hl, hltop, hlim⟩ := exists_dimPoly_ge hd
  filter_upwards [hltop.eventually (hπ (ε / 2) (half_pos hε)),
    hM _ hl hlim (ε / 2) (half_pos hε), eventually_ge_atTop 2] with n h1 h2 hn
  set m := dimPoly d (l n)
  have hnm : n ≤ m := hl n
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmm : (0 : ℝ) < m * (m - 1) := mul_pos hm0 (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  set q : ℝ := (n : ℝ) * (n - 1) / (m * (m - 1)) with hq
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hn0.le (by linarith)) hmm.le
  have h3 : minRieszEnergy d s n ≤ q * minRieszEnergy d s m := by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ hmm, mul_comm]
    exact minRieszEnergy_mul_le hd s hnm
  have h4 : q * (m : ℝ) ^ p ≤ (n : ℝ) ^ p := by
    have hq1 : q ≤ (n : ℝ) ^ (2 : ℝ) / (m : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two, hq, div_le_div_iff₀ hmm (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hn0.le hm0.le) (sub_nonneg.2 hmn)]
    have h5 : (m : ℝ) ^ (p - 2) ≤ (n : ℝ) ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hn0 hmn (by linarith)
    rw [Real.rpow_sub hm0, Real.rpow_sub hn0, div_le_div_iff₀ (by positivity)
      (by positivity)] at h5
    refine (mul_le_mul_of_nonneg_right hq1 (Real.rpow_nonneg hm0.le _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h6 : minRieszEnergy d s n - M n ≤ ε * (n : ℝ) ^ p := by
    have h7 := mul_le_mul_of_nonneg_left h1 hq0
    have h8 := mul_le_mul_of_nonneg_left h4 (half_pos hε).le
    nlinarith
  have h9 : (0 : ℝ) ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn0.le _
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg h9]
  exact max_le (mul_nonneg hε.le h9) h6

/-- **Corollary 2.** For all `n`, and not only for `n = π_L`,
`ℰ(s, n) ≤ V_s n² - C_{s,d} n^{1+s/d} + o(n^{1+s/d})`. The paper has `d - 1 < s < d`; the inequality
holds for `0 < s < d`. -/
theorem minRieszEnergy_le_asymptotic {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 + s / d)) ∧ ∀ n : ℕ,
      minRieszEnergy d s n ≤
        contEnergy d s * (n : ℝ) ^ 2 - constRiesz s d * (n : ℝ) ^ (1 + s / d) + r n := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    rw [h, Nat.cast_zero] at hsd
    exact lt_asymm hs hsd
  have hd0 : (0 : ℝ) < d := hs.trans hsd
  set p : ℝ := 1 + s / d with hp
  have hp2 : p ≤ 2 := by
    have := (div_le_one hd0).2 hsd.le
    linarith
  have hV : 0 ≤ contEnergy d s := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    inv_nonneg.2 (Real.rpow_nonneg dist_nonneg s)
  refine minRieszEnergy_le_of_le_dimPoly hd s hp2
    (fun n ↦ contEnergy d s * (n : ℝ) ^ 2 - constRiesz s d * (n : ℝ) ^ p) (fun ε hε ↦ ?_)
    fun m hm hlim ε hε ↦ ?_
  · filter_upwards [(isLittleO_integral_rieszEnergy hs hsd).def hε] with L hL
    have hπ : (0 : ℝ) ≤ dimPoly d L := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hπ _)] at hL
    have h := (le_abs_self _).trans hL
    rw [← hp] at h
    linarith [minRieszEnergy_le_integral hd L (s := s) (by linarith)]
  · have hq := tendsto_quotient hm
    have hρ : Tendsto (fun n : ℕ ↦ constRiesz s d *
        (1 - ((n : ℝ) - 1) / n / (((m n : ℝ) - 1) / m n) * ((m n : ℝ) / n) ^ (p - 2)))
        atTop (𝓝 0) := by
      have h := (hq.mul (hlim.rpow_const (p := p - 2) (Or.inl one_ne_zero))).const_sub 1
      rw [Real.one_rpow, mul_one, sub_self] at h
      simpa using h.const_mul (constRiesz s d)
    filter_upwards [hρ.eventually_le_const hε, eventually_ge_atTop 2] with n hn hn2
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hmn : (n : ℝ) ≤ m n := by exact_mod_cast hm n
    have hn0 : (0 : ℝ) < n := by linarith
    have hm0 : (0 : ℝ) < m n := by linarith
    have hm1 : (m n : ℝ) - 1 ≠ 0 := by
      have : (0 : ℝ) < (m n : ℝ) - 1 := by linarith
      exact this.ne'
    set q : ℝ := (n : ℝ) * (n - 1) / (m n * (m n - 1)) with hqdef
    have h3 : q * (m n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [hqdef, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hm0 (by linarith))]
      nlinarith [mul_nonneg (mul_nonneg hn0.le hm0.le) (sub_nonneg.2 hmn)]
    have h4 : q * (m n : ℝ) ^ p = (n : ℝ) ^ p *
        (((n : ℝ) - 1) / n / (((m n : ℝ) - 1) / m n) * ((m n : ℝ) / n) ^ (p - 2)) := by
      rw [Real.div_rpow hm0.le hn0.le, Real.rpow_sub hm0, Real.rpow_sub hn0, Real.rpow_two,
        Real.rpow_two, hqdef]
      have : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      field_simp
    have h5 := mul_le_mul_of_nonneg_left h3 hV
    have h6 := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hn0.le p)
    calc q * (contEnergy d s * (m n : ℝ) ^ 2 - constRiesz s d * (m n : ℝ) ^ p)
        = contEnergy d s * (q * (m n : ℝ) ^ 2) - constRiesz s d * (q * (m n : ℝ) ^ p) := by ring
      _ ≤ _ := by rw [h4]; linear_combination h5 + h6

/-! ### Two limits for the cases `s = 0` and `s = d` -/

/-- `ψ(L + a) - log L → 0`. -/
theorem tendsto_digamma_natCast_add_sub_log (a : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.digamma (L + a) - Real.log L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ) + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun L : ℕ ↦ Real.log (L + a) - Real.log L) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat a).const_add 1
    rw [add_zero] at h
    have h' := h.log one_ne_zero
    rw [Real.log_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0, h1.eventually_gt_atTop 0] with L hL hLa
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    rw [← Real.log_div hLa.ne' hL0, add_div, div_self hL0]
  have h := (Real.tendsto_digamma_sub_log_atTop.comp h1).add h2
  rw [add_zero] at h
  refine h.congr fun L ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- `log π_L = d log L + log (2 / d!) + o(1)`. -/
theorem tendsto_log_dimPoly_sub (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ Real.log (dimPoly d L) - d * Real.log L) atTop
      (𝓝 (Real.log (2 / d.factorial))) := by
  have hf : (0 : ℝ) < 2 / d.factorial := by positivity
  refine ((tendsto_dimPoly_div_pow hd).log hf.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hπ : (dimPoly d L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (dimPoly_pos d L).ne'
  rw [Real.log_div hπ (pow_ne_zero _ hL0), Real.log_pow]

end HarmonicEnsemble
