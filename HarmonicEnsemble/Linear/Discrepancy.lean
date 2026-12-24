/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Linear.CapVariance

/-!
# The spherical cap discrepancy of the harmonic ensemble

Corollary 5 of the paper.

## Implementation notes

The paper refers to the argument of Beck: Chernoff's inequality for the number of points of one
cap, with the variance of Proposition 2, and a union bound over a finite family of caps that
approximates all the caps. Here the centres of the family are a maximal `δ/2`-separated set,
`δ = L^{-(d+1)}`, and the radii are the multiples of `δ`. No measurability of the discrepancy is
used.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d : ℕ}

/-! ### The number of points of one cap -/

/-- `𝔼 n_A = π_L μ(A)`. -/
private theorem integral_countIn_harmonic (hd : 1 ≤ d) (L : ℕ) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    ∫ x, countIn A x ∂harmonicEnsemble d L = dimPoly d L * (normSurface d).real A := by
  have : NeZero d := ⟨by omega⟩
  set φ : Sph d → ℂ := A.indicator fun _ ↦ 1 with hφ
  have e : ∀ x : Fin (dimPoly d L) → Sph d, linStat φ x = (countIn A x : ℂ) := fun x ↦ by
    unfold countIn linStat
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : x j ∈ A <;> simp [hφ, h]
  have hint : Integrable (fun x ↦ harmonicKernel d L x x * φ x) (normSurface d) := by
    simp_rw [harmonicKernel_self]
    exact ((integrable_const (1 : ℂ)).indicator hA).const_mul _
  have h := integral_linStat_dppMeasure (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L) hint
  simp_rw [e, harmonicKernel_self] at h
  rw [integral_complex_ofReal, integral_const_mul, hφ, integral_indicator_const _ hA,
    Complex.real_smul, mul_one] at h
  exact_mod_cast h

/-- Chernoff's inequality at the scale `L^{(d-1)/2} log L`. -/
private theorem measure_countIn_dev_le (hd : 1 ≤ d) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ L : ℕ, 2 ≤ L →
    ∀ (k : ℕ) (z : Sph d) (r : ℝ),
      harmonicEnsemble d L {x | (C₁ + k) * (√((L : ℝ) ^ (d - 1)) * Real.log L) ≤
          |countIn (cap z r) x - dimPoly d L * (normSurface d).real (cap z r)|} ≤
        ENNReal.ofReal (2 * ((L : ℝ) ^ k)⁻¹) := by
  obtain ⟨C₁, hC₁, hV⟩ := variance_countIn_cap_le_log hd
  refine ⟨C₁, hC₁, fun L hL k z r ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hA : MeasurableSet (cap z r) := (isOpen_cap z r).measurableSet
  set s : ℝ := √((L : ℝ) ^ (d - 1))
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (one_le_pow₀ (by linarith))
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hs2 : (L : ℝ) ^ (d - 1) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have h := measure_le_abs_countIn_sub_le (isProjectionKernel_harmonicKernel hd L)
    (hasTrace_harmonicKernel d L) hA (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ hs1)
    ((C₁ + k) * (s * Real.log L))
  rw [← harmonicEnsemble, integral_countIn_harmonic hd L hA] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  rw [← Real.exp_log (pow_pos hL0 k), ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
  have hv := hV L hL z r
  rw [hs2] at hv
  have h1 : s⁻¹ ^ 2 * variance (countIn (cap z r)) (harmonicEnsemble d L) ≤
      C₁ * Real.log L := by
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq ?_
    field_simp
  have h2 : s⁻¹ * ((C₁ + k) * (s * Real.log L)) = C₁ * Real.log L + k * Real.log L := by
    field_simp
  linarith

/-! ### The net of caps -/

/-- A `δ/2`-net of the sphere with `≤ C δ^{-d}` points. -/
private theorem exists_net (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ Z : Finset (Sph d), (Z.card : ℝ) ≤ C * (δ ^ d)⁻¹ ∧
      ∀ z : Sph d, ∃ z' ∈ Z, dist z z' ≤ δ / 2 := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, C, hc, -, hcap⟩ := exists_normSurface_cap_bounds hd
  refine ⟨4 ^ d / c, by positivity, fun δ hδ hδ1 ↦ ?_⟩
  let P : ℕ → Prop := fun n ↦ ∃ Z : Finset (Sph d), Z.card = n ∧
    (Z : Set (Sph d)).Pairwise fun a b ↦ δ / 2 < dist a b
  have hcount : ∀ Z : Finset (Sph d), (Z : Set (Sph d)).Pairwise (fun a b ↦ δ / 2 < dist a b) →
      (Z.card : ℝ) ≤ 4 ^ d / c * (δ ^ d)⁻¹ := by
    intro Z hZ
    have hdisj : (Z : Set (Sph d)).PairwiseDisjoint fun a ↦ cap a (δ / 4) := by
      intro a ha b hb hab
      refine Set.disjoint_left.2 fun w hwa hwb ↦ ?_
      have h1 : geoDist a w < δ / 4 := hwa
      have h2 : geoDist b w < δ / 4 := hwb
      rw [geoDist_comm] at h2
      have h3 := geoDist_triangle a w b
      have h4 := dist_le_geoDist a b
      have h5 : δ / 2 < dist a b := hZ ha hb hab
      linarith
    have hsum : ∑ a ∈ Z, (normSurface d).real (cap a (δ / 4)) ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj fun a _ ↦ (isOpen_cap a _).measurableSet]
      exact measureReal_le_one
    have hle : (Z.card : ℝ) * (c * (δ / 4) ^ d) ≤ 1 := by
      refine le_trans ?_ hsum
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a _ ↦ (hcap a _ (by positivity) (by linarith)).1
    have e : 4 ^ d / c * (δ ^ d)⁻¹ = 1 / (c * (δ / 4) ^ d) := by
      rw [div_pow]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact hle
  set N : ℕ := ⌊4 ^ d / c * (δ ^ d)⁻¹⌋₊
  have hP0 : P 0 := ⟨∅, rfl, by simp⟩
  obtain ⟨Z, hZc, hZ⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) hP0
  refine ⟨Z, hcount Z hZ, fun z ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hz : z ∉ Z := fun h ↦ by
    have := hcon z h
    rw [dist_self] at this
    linarith
  have : Std.Symm fun a b : Sph d ↦ δ / 2 < dist a b := ⟨fun a b h ↦ by rwa [dist_comm]⟩
  have hZ' : (insert z Z : Set (Sph d)).Pairwise fun a b ↦ δ / 2 < dist a b :=
    Set.pairwise_insert_of_symm.2 ⟨hZ, fun b hb _ ↦ hcon b hb⟩
  rw [← Finset.coe_insert] at hZ'
  have hcard : (insert z Z).card = Nat.findGreatest P N + 1 := by
    rw [Finset.card_insert_of_notMem hz, hZc]
  have hle : (insert z Z).card ≤ N := Nat.le_floor (hcount _ hZ')
  have hP : P (Nat.findGreatest P N + 1) := ⟨insert z Z, hcard, hZ'⟩
  have := Nat.le_findGreatest (hcard ▸ hle) hP
  omega

/-- The measure of an annulus of width `b - a` is at most `κ (b - a)`. -/
private theorem normSurface_cap_le_add (hd : 1 ≤ d) (z : Sph d) {a b : ℝ} (hab : a ≤ b) :
    (normSurface d).real (cap z b) ≤
      (normSurface d).real (cap z a) + sphereArea (d - 1) / sphereArea d * (b - a) := by
  have : NeZero d := ⟨by omega⟩
  set κ : ℝ := sphereArea (d - 1) / sphereArea d
  have hκ : 0 ≤ κ := div_nonneg (sphereArea_pos _).le (sphereArea_pos _).le
  set S : Set (Sph d) := {w | geoDist z w ∈ Ico a b}
  have hSm : MeasurableSet S := (continuous_geoDist z).measurable measurableSet_Ico
  have hsub : cap z b ⊆ cap z a ∪ S := fun w hw ↦ by
    rcases lt_or_ge (geoDist z w) a with h | h
    · exact .inl h
    · exact .inr ⟨h, hw⟩
  have hμS : normSurface d S ≤ ENNReal.ofReal (κ * (b - a)) := by
    have e : normSurface d S = ∫⁻ x, (Ico a b).indicator 1 (geoDist z x) ∂normSurface d := by
      rw [← lintegral_indicator_one hSm]
      rfl
    rw [e, lintegral_geoDist hd z (measurable_one.indicator measurableSet_Ico),
      ENNReal.ofReal_mul hκ]
    refine mul_le_mul_right ?_ _
    rw [← Real.volume_Ico, ← lintegral_indicator_one measurableSet_Ico]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun θ ↦ ?_)
    by_cases h : θ ∈ Ico a b
    · simp only [indicator_of_mem h, Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_one.2 ((le_abs_self _).trans ?_)
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
    · simp [indicator_of_notMem h]
  have hμS' : (normSurface d).real S ≤ κ * (b - a) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hκ (sub_nonneg.2 hab)) hμS
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

private theorem countIn_mono {n : ℕ} {A B : Set (Sph d)} (h : A ⊆ B) (x : Fin n → Sph d) :
    countIn A x ≤ countIn B x := by
  unfold countIn linStat
  exact Finset.sum_le_sum fun j _ ↦
    indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) (x j)

/-- Every cap is between two caps of the net, with radii differing by at most `3δ`. -/
private theorem exists_caps_of_net {Z : Finset (Sph d)} {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ z : Sph d, ∃ z' ∈ Z, dist z z' ≤ δ / 2) (z : Sph d) (r : ℝ) :
    ∃ z' ∈ Z, ∃ i j : ℕ, i ≤ j ∧ j ≤ ⌈4 / δ⌉₊ + 1 ∧ (j : ℝ) * δ - i * δ ≤ 3 * δ ∧
      cap z' (i * δ) ⊆ cap z r ∧ cap z r ⊆ cap z' (j * δ) := by
  -- the radius may be taken in `[0, 4]`
  obtain ⟨ρ, hρ0, hρ4, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 4 ∧ cap z r = cap z ρ := by
    refine ⟨max 0 (min r 4), le_max_left _ _, max_le (by norm_num) (min_le_right _ _), ?_⟩
    ext w
    have h0 := geoDist_nonneg z w
    have h4 : geoDist z w < 4 := (geoDist_le_pi z w).trans_lt Real.pi_lt_four
    change geoDist z w < r ↔ geoDist z w < max 0 (min r 4)
    rw [lt_max_iff, lt_min_iff]
    exact ⟨fun h ↦ .inr ⟨h, h4⟩, fun h ↦ h.elim (fun h ↦ absurd h0 (not_le.2 h)) (·.1)⟩
  obtain ⟨z', hz', hdist⟩ := hZ z
  have hzz : geoDist z z' ≤ δ := by
    have := geoDist_le_two_mul_dist z z'
    linarith
  set m : ℕ := ⌊ρ / δ⌋₊
  set M : ℕ := ⌈ρ / δ⌉₊
  have hm1 : (m : ℝ) * δ ≤ ρ := (le_div_iff₀ hδ).1 (Nat.floor_le (by positivity))
  have : ρ < (m + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  have hM1 : ρ ≤ M * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have hmM : m ≤ M := Nat.floor_le_ceil _
  have hMm : M ≤ m + 1 := Nat.ceil_le_floor_add_one _
  have hM4 : M ≤ ⌈4 / δ⌉₊ := Nat.ceil_le_ceil (div_le_div_of_nonneg_right hρ4 hδ.le)
  refine ⟨z', hz', m - 1, M + 1, by omega, by omega, ?_, ?_, ?_⟩
  · have h : M + 1 ≤ (m - 1) + 3 := by omega
    have h' : ((M + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 3 := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' hδ.le
    linarith
  · intro w hw
    have hw' : geoDist z' w < ((m - 1 : ℕ) : ℝ) * δ := hw
    rw [hρ]
    change geoDist z w < ρ
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hw'
      simp only [zero_tsub, Nat.cast_zero, zero_mul] at hw'
      exact absurd (geoDist_nonneg z' w) (not_le.2 hw')
    · rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hw'
      have := geoDist_triangle z z' w
      linarith
  · intro w hw
    rw [hρ] at hw
    have hw' : geoDist z w < ρ := hw
    change geoDist z' w < ((M + 1 : ℕ) : ℝ) * δ
    have := geoDist_triangle z' z w
    rw [geoDist_comm z' z] at this
    push_cast
    linarith

/-! ### Corollary 5 -/

/-- If the caps of the net have the right number of points, then the discrepancy is small. -/
private theorem capDiscrepancy_le_of_net (hd : 1 ≤ d) {n : ℕ} (hn : 0 < n)
    {Z : Finset (Sph d)} {δ u : ℝ} (hδ : 0 < δ)
    (hZ : ∀ z : Sph d, ∃ z' ∈ Z, dist z z' ≤ δ / 2) (x : Fin n → Sph d)
    (h : ∀ z' ∈ Z, ∀ k ≤ ⌈4 / δ⌉₊ + 1,
      |countIn (cap z' (k * δ)) x - n * (normSurface d).real (cap z' (k * δ))| < u) :
    capDiscrepancy x ≤ u / n + sphereArea (d - 1) / sphereArea d * (3 * δ) := by
  have : Nonempty (Sph d) := nonempty_sph d
  set κ : ℝ := sphereArea (d - 1) / sphereArea d
  have hκ : 0 ≤ κ := div_nonneg (sphereArea_pos _).le (sphereArea_pos _).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ciSup_le fun A ↦ ?_
  obtain ⟨z', hz', i, j, hij, hj, hwidth, hsub1, hsub2⟩ := exists_caps_of_net hδ hZ A.1 A.2
  have : NeZero d := ⟨by omega⟩
  have h1 := abs_lt.1 (h z' hz' i (hij.trans hj))
  have h2 := abs_lt.1 (h z' hz' j hj)
  have c1 := countIn_mono hsub1 x
  have c2 := countIn_mono hsub2 x
  have m1 := measureReal_mono (μ := normSurface d) hsub1
  have m2 := measureReal_mono (μ := normSurface d) hsub2
  have hij' : (i : ℝ) * δ ≤ j * δ := by gcongr
  have m3 := normSurface_cap_le_add hd z' hij'
  have m4 := mul_le_mul_of_nonneg_left hwidth hκ
  have m5 : (normSurface d).real (cap z' (j * δ)) - (normSurface d).real (cap z' (i * δ)) ≤
      κ * (3 * δ) := by linarith
  have n1 := mul_le_mul_of_nonneg_left m1 hn'.le
  have n2 := mul_le_mul_of_nonneg_left m2 hn'.le
  have n5 := mul_le_mul_of_nonneg_left m5 hn'.le
  have e : countIn (cap A.1 A.2) x / n - (normSurface d).real (cap A.1 A.2) =
      (countIn (cap A.1 A.2) x - n * (normSurface d).real (cap A.1 A.2)) / n := by
    field_simp
  have e' : u / n + κ * (3 * δ) = (u + n * (κ * (3 * δ))) / n := by
    field_simp
  rw [e, e', abs_div, abs_of_pos hn']
  refine div_le_div_of_nonneg_right (abs_le.2 ?_) hn'.le
  constructor <;> linarith

/-- The number of the caps of the net is small compared with the Chernoff bound. -/
private theorem net_union_bound {L d q p : ℕ} (hL : 2 ≤ L) {card N C₃ D M : ℝ}
    (hD : 0 < D) (hM : 0 < M) (hcard0 : 0 ≤ card)
    (hcard : card ≤ C₃ * (L : ℝ) ^ ((d + 1) * (d + 1))) (hN0 : 0 < N)
    (hN : N ≤ D * (L : ℝ) ^ d) (hp : (d : ℝ) * M ≤ p) (hq : 2 * C₃ * D ^ M ≤ 2 ^ q) :
    card * (2 * ((L : ℝ) ^ ((d + 1) * (d + 1) + p + q))⁻¹) ≤ N ^ (-M) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hNM : N ^ M ≤ D ^ M * (L : ℝ) ^ p := by
    refine (Real.rpow_le_rpow hN0.le hN hM.le).trans ?_
    rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_natCast_mul hL0.le,
      ← Real.rpow_natCast (L : ℝ) p]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hp)
      (by positivity)
  have hC₃ : 0 ≤ C₃ :=
    nonneg_of_mul_nonneg_left (hcard0.trans hcard) (by positivity)
  have key : card * 2 * N ^ M ≤ (L : ℝ) ^ ((d + 1) * (d + 1) + p + q) := by
    calc card * 2 * N ^ M
        ≤ C₃ * (L : ℝ) ^ ((d + 1) * (d + 1)) * 2 * (D ^ M * (L : ℝ) ^ p) := by
          gcongr
      _ = (L : ℝ) ^ ((d + 1) * (d + 1)) * (L : ℝ) ^ p * (2 * C₃ * D ^ M) := by ring
      _ ≤ (L : ℝ) ^ ((d + 1) * (d + 1)) * (L : ℝ) ^ p * (L : ℝ) ^ q :=
          mul_le_mul_of_nonneg_left (hq.trans (pow_le_pow_left₀ zero_le_two hL' q))
            (by positivity)
      _ = (L : ℝ) ^ ((d + 1) * (d + 1) + p + q) := by rw [← pow_add, ← pow_add]
  rw [Real.rpow_neg hN0.le, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

/-- The bound given by the net, at the scale `L^{-(d+1)/2} log L`. -/
private theorem scale_bound {d L : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L) {c K κ n : ℝ} (hc : 0 < c)
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hn : c * (L : ℝ) ^ d ≤ n) (hn0 : 0 < n) :
    K * (√((L : ℝ) ^ (d - 1)) * Real.log L) / n + κ * (3 * ((L : ℝ) ^ (d + 1))⁻¹) ≤
      (K / c + 3 * κ / Real.log 2) * ((L : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * Real.log L) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log two_pos hL'
  have hpow1 : (1 : ℝ) ≤ L ^ (d + 1) := one_le_pow₀ (by linarith)
  set w : ℝ := √((L : ℝ) ^ (d + 1)) with hw
  have hw1 : 1 ≤ w := Real.one_le_sqrt.2 hpow1
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  have hrw : (L : ℝ) ^ (-(((d : ℝ) + 1) / 2)) = w⁻¹ := by
    rw [Real.rpow_neg hL0.le, hw, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hL0.le]
    push_cast
    ring_nf
  have hsw : √((L : ℝ) ^ (d - 1)) * w = L ^ d := by
    rw [hw, ← Real.sqrt_mul (by positivity), ← pow_add,
      show d - 1 + (d + 1) = d * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  have h1 : K * (√((L : ℝ) ^ (d - 1)) * Real.log L) / n ≤ K / c * (w⁻¹ * Real.log L) := by
    rw [div_le_iff₀ hn0]
    have hX : 0 ≤ K / c * (w⁻¹ * Real.log L) :=
      mul_nonneg (div_nonneg hK hc.le)
        (mul_nonneg (inv_nonneg.2 hw0.le) (hlog2.le.trans hlogL))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn hX)
    rw [← hsw]
    field_simp
  have h2 : κ * (3 * ((L : ℝ) ^ (d + 1))⁻¹) ≤ 3 * κ / Real.log 2 * (w⁻¹ * Real.log L) := by
    have hδw : ((L : ℝ) ^ (d + 1))⁻¹ ≤ w⁻¹ := by
      refine inv_anti₀ hw0 ?_
      have := Real.mul_self_sqrt (zero_le_one.trans hpow1)
      rw [← hw] at this
      exact (le_mul_of_one_le_left hw0.le hw1).trans_eq this
    have h3 : w⁻¹ * Real.log 2 ≤ w⁻¹ * Real.log L :=
      mul_le_mul_of_nonneg_left hlogL (inv_nonneg.2 hw0.le)
    have h4 := mul_le_mul_of_nonneg_left h3
      (div_nonneg (mul_nonneg zero_le_three hκ) hlog2.le)
    have e : 3 * κ / Real.log 2 * (w⁻¹ * Real.log 2) = κ * (3 * w⁻¹) := by field_simp
    have := mul_le_mul_of_nonneg_left hδw (mul_nonneg zero_le_three hκ)
    linarith
  rw [hrw, add_mul]
  exact add_le_add h1 h2

/-- **Corollary 5.** For each `M > 0` there is `C` such that
`𝔻(x) ≤ C L^{-(d+1)/2} log L` with probability at least `1 - n^{-M}`, `n = π_L`. -/
theorem measure_capDiscrepancy_gt_le (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      harmonicEnsemble d L
          {x | C * ((L : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * Real.log L) < capDiscrepancy x} ≤
        ENNReal.ofReal ((dimPoly d L : ℝ) ^ (-M)) := by
  obtain ⟨C₁, hC₁, hdev⟩ := measure_countIn_dev_le hd
  obtain ⟨C₄, hC₄, hnet⟩ := exists_net hd
  obtain ⟨c, C, hc, hC, hdim⟩ := exists_dimPoly_bounds hd
  set κ : ℝ := sphereArea (d - 1) / sphereArea d
  have hκ : 0 ≤ κ := div_nonneg (sphereArea_pos _).le (sphereArea_pos _).le
  set D : ℝ := C * 2 ^ d
  set C₃ : ℝ := C₄ * 7
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (2 * C₃ * D ^ M) (one_lt_two (α := ℝ))
  set p : ℕ := ⌈(d : ℝ) * M⌉₊
  set k : ℕ := (d + 1) * (d + 1) + p + q
  refine ⟨(C₁ + k) / c + 3 * κ / Real.log 2, by positivity, fun L hL ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set δ : ℝ := ((L : ℝ) ^ (d + 1))⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  have hpow1 : (1 : ℝ) ≤ L ^ (d + 1) := one_le_pow₀ (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hpow1
  obtain ⟨Z, hZcard, hZ⟩ := hnet δ hδ hδ1
  set u : ℝ := (C₁ + k) * (√((L : ℝ) ^ (d - 1)) * Real.log L) with hu
  set F := Z ×ˢ Finset.range (⌈4 / δ⌉₊ + 2) with hF
  set B : Set (Fin (dimPoly d L) → Sph d) := ⋃ a ∈ F, {x | u ≤
    |countIn (cap a.1 (a.2 * δ)) x - dimPoly d L * (normSurface d).real (cap a.1 (a.2 * δ))|}
  have hn0 : 0 < dimPoly d L := dimPoly_pos d L
  -- the event is contained in the union over the net
  have hsub : {x : Fin (dimPoly d L) → Sph d | ((C₁ + k) / c + 3 * κ / Real.log 2) *
      ((L : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * Real.log L) < capDiscrepancy x} ⊆ B := by
    intro x hx
    by_contra hxB
    refine absurd (show _ < capDiscrepancy x from hx) (not_lt.2 ?_)
    have hgood : ∀ z' ∈ Z, ∀ j ≤ ⌈4 / δ⌉₊ + 1,
        |countIn (cap z' (j * δ)) x - dimPoly d L * (normSurface d).real (cap z' (j * δ))| <
          u := by
      intro z' hz' j hj
      by_contra hc'
      refine hxB (mem_biUnion (x := (z', j)) ?_ (not_lt.1 hc'))
      exact Finset.mem_product.2 ⟨hz', Finset.mem_range.2 (by omega)⟩
    refine (capDiscrepancy_le_of_net hd hn0 hδ hZ x hgood).trans ?_
    have hn : c * (L : ℝ) ^ d ≤ dimPoly d L :=
      le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL0.le (by linarith) d) hc.le) (hdim L).1
    exact scale_bound hd hL hc (by positivity) hκ hn (by exact_mod_cast hn0)
  -- the union bound
  have hcardF : (F.card : ℝ) ≤ C₃ * (L : ℝ) ^ ((d + 1) * (d + 1)) := by
    have hN : ((⌈4 / δ⌉₊ + 2 : ℕ) : ℝ) ≤ 7 * (L : ℝ) ^ (d + 1) := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 4 / δ by positivity)
      have e : 4 / δ = 4 * (L : ℝ) ^ (d + 1) := by rw [hδdef, div_inv_eq_mul]
      push_cast
      linarith
    have hZ' : (Z.card : ℝ) ≤ C₄ * (L : ℝ) ^ ((d + 1) * d) := by
      rwa [hδdef, inv_pow, inv_inv, ← pow_mul] at hZcard
    rw [hF, Finset.card_product, Finset.card_range, Nat.cast_mul]
    refine (mul_le_mul hZ' hN (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [Nat.mul_succ (d + 1) d, pow_add]
    ring
  have hN : (dimPoly d L : ℝ) ≤ D * (L : ℝ) ^ d := by
    refine (hdim L).2.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le
  have hfinal := net_union_bound (L := L) (d := d) (q := q) (p := p) hL
    (card := F.card) (N := dimPoly d L) (C₃ := C₃) (D := D) (M := M) (by positivity) hM
    (Nat.cast_nonneg _) hcardF (by exact_mod_cast hn0) hN (Nat.le_ceil _) hq.le
  calc harmonicEnsemble d L _ ≤ harmonicEnsemble d L B := measure_mono hsub
    _ ≤ ∑ _a ∈ F, ENNReal.ofReal (2 * ((L : ℝ) ^ k)⁻¹) :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun a _ ↦ hdev L hL k a.1 (a.2 * δ))
    _ = ENNReal.ofReal (F.card * (2 * ((L : ℝ) ^ k)⁻¹)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

/-- The discrepancy is at most `1`. -/
private theorem capDiscrepancy_le_one (hd : 1 ≤ d) {n : ℕ} (x : Fin n → Sph d) :
    capDiscrepancy x ≤ 1 := by
  have : Nonempty (Sph d) := nonempty_sph d
  have : NeZero d := ⟨by omega⟩
  refine ciSup_le fun A ↦ ?_
  have h0 : 0 ≤ countIn (cap A.1 A.2) x := by
    unfold countIn linStat
    exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h1 : countIn (cap A.1 A.2) x ≤ n := by
    refine (countIn_mono (subset_univ _) x).trans_eq ?_
    simp [countIn, linStat]
  have h2 : countIn (cap A.1 A.2) x / n ≤ 1 := div_le_one_of_le₀ h1 (Nat.cast_nonneg _)
  have h3 : 0 ≤ countIn (cap A.1 A.2) x / n := div_nonneg h0 (Nat.cast_nonneg _)
  have h4 : (normSurface d).real (cap A.1 A.2) ≤ 1 := measureReal_le_one
  have h5 : 0 ≤ (normSurface d).real (cap A.1 A.2) := measureReal_nonneg
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Corollary 5** in terms of `n = π_L`: `𝔻(x) ≤ C n^{-(1 + 1/d)/2} log n`. -/
theorem measure_capDiscrepancy_gt_le_dimPoly (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      harmonicEnsemble d L
          {x | C * ((dimPoly d L : ℝ) ^ (-(1 / 2 * (1 + 1 / (d : ℝ)))) *
            Real.log (dimPoly d L)) < capDiscrepancy x} ≤
        ENNReal.ofReal ((dimPoly d L : ℝ) ^ (-M)) := by
  obtain ⟨C₀, hC₀, h⟩ := measure_capDiscrepancy_gt_le hd hM
  obtain ⟨c, C, hc, hC, hdim⟩ := exists_dimPoly_bounds hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set e : ℝ := 1 / 2 * (1 + 1 / (d : ℝ)) with he
  have he0 : 0 ≤ e := by positivity
  set D : ℝ := C * 2 ^ d
  set K : ℝ := 1 + |Real.log c| / Real.log 2 with hK
  have : 0 < K := by positivity
  have htwo : ∀ L : ℕ, 1 ≤ L → 2 ≤ dimPoly d L := fun L hL ↦ by
    have h1 : dimPoly d 0 < dimPoly d 1 := by
      have e1 := dimPoly_eq hd 1
      rw [Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_one, mul_one,
        div_mul_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)] at e1
      rw [dimPoly_zero]
      have : (1 : ℝ) < dimPoly d 1 := by rw [e1]; linarith
      exact_mod_cast this
    rw [dimPoly_zero] at h1
    exact h1.trans_le (dimPoly_mono d hL)
  set n₁ : ℝ := (dimPoly d 1 : ℝ)
  have hn₁2 : (2 : ℝ) ≤ n₁ := Nat.ofNat_le_cast.2 (htwo 1 le_rfl)
  set Y : ℝ := n₁ ^ (-e) * Real.log n₁
  have hY0 : 0 < Y := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.log_pos (by linarith))
  refine ⟨max (C₀ * (D ^ e * K)) Y⁻¹, lt_max_of_lt_right (inv_pos.2 hY0), fun L hL ↦ ?_⟩
  set n : ℝ := (dimPoly d L : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 (htwo L hL)
  have hn0 : 0 < n := by linarith
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos hn2
  have hZ0 : 0 ≤ n ^ (-e) * Real.log n :=
    mul_nonneg (Real.rpow_nonneg hn0.le _) (hlog2.le.trans hlogn)
  rcases hL.lt_or_eq with h2 | h1
  swap
  · subst h1
    have hemp : {x : Fin (dimPoly d 1) → Sph d | max (C₀ * (D ^ e * K)) Y⁻¹ *
        (n ^ (-e) * Real.log n) < capDiscrepancy x} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦
        absurd (show _ < capDiscrepancy x from hx) (not_lt.2 ?_)
      refine (capDiscrepancy_le_one hd x).trans ?_
      have h3 : Y⁻¹ * Y = 1 := inv_mul_cancel₀ hY0.ne'
      exact h3.symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ0)
    rw [hemp, measure_empty]
    exact zero_le
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast h2
  have hL0 : (0 : ℝ) < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine le_trans (measure_mono fun x hx ↦
    show _ < capDiscrepancy x from lt_of_le_of_lt ?_ hx) (h L h2)
  -- compare the two scales
  have hup : n ≤ D * (L : ℝ) ^ d := by
    refine (hdim L).2.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le
  have hlow : c * (L : ℝ) ^ d ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL0.le (by linarith) d) hc.le) (hdim L).1
  have hde : (d : ℝ) * e = ((d : ℝ) + 1) / 2 := by
    rw [he]; field_simp
  have h3 : (L : ℝ) ^ (-(((d : ℝ) + 1) / 2)) ≤ D ^ e * n ^ (-e) := by
    have h4 := Real.rpow_le_rpow hn0.le hup he0
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hL0.le, hde] at h4
    rw [Real.rpow_neg hL0.le, Real.rpow_neg hn0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hn0 _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hL0 _),
      mul_comm ((L : ℝ) ^ _)]
    exact h4
  have h5 : Real.log L ≤ K * Real.log n := by
    have h6 := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at h6
    have h7 : Real.log L ≤ d * Real.log L := le_mul_of_one_le_left hlogL hd'
    have h8 : |Real.log c| ≤ |Real.log c| / Real.log 2 * Real.log n := by
      have := mul_le_mul_of_nonneg_left hlogn (div_nonneg (abs_nonneg (Real.log c)) hlog2.le)
      rwa [div_mul_cancel₀ _ hlog2.ne'] at this
    have h9 := neg_le_abs (Real.log c)
    rw [hK, add_mul, one_mul]
    linarith
  have h10 : (L : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * Real.log L ≤
      D ^ e * K * (n ^ (-e) * Real.log n) := by
    refine (mul_le_mul h3 h5 hlogL (by positivity)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left h10 hC₀.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hZ0

end HarmonicEnsemble
