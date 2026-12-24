/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicEnsemble.Isotropic.Energy

/-!
# The harmonic kernel is optimal for `s = 2`

Theorem 7 of the paper.

## Implementation notes

The paper builds a finite sequence of coefficients from `b` to `a`, each step along one vector
`w_{ij} = B_i⁻¹ e_i - B_j⁻¹ e_j`, `B_k = binom(d+k-2, k)`. Here `a - b` is written at once as a
positive combination of the vectors `w_{ij}`, `i ∈ supp a \ supp b`, `j ∈ supp b \ supp a`.
-/

public section

open MeasureTheory Set Filter Topology

namespace HarmonicEnsemble

variable {d n : ℕ}

/-- `binom(d+k-2, k)` increases strictly with `k` for `d ≥ 3`. -/
private theorem strictMono_choose (hd : 3 ≤ d) :
    StrictMono fun k : ℕ ↦ ((d + k - 2).choose k : ℝ) := by
  refine strictMono_nat_of_lt_succ fun k ↦ Nat.cast_lt.2 ?_
  rw [show d + (k + 1) - 2 = d + k - 2 + 1 by omega, Nat.choose_succ_succ']
  exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

/-- `energySum` as a double sum over any set containing the support. -/
private theorem energySum_eq_sum_sum (a : ℕ →₀ ℝ) {s : Finset ℕ} (hs : a.support ⊆ s) :
    energySum d a = ∑ k ∈ s, ∑ j ∈ s,
      a k * a j * ((d + min k j - 2).choose (min k j) : ℝ) := by
  have h := sum_sum_min a.support (fun k ↦ a k) (fun m ↦ ((d + m - 2).choose m : ℝ))
  rw [energySum, ← h]
  have h0 : ∀ k ∉ a.support, a k = 0 := fun k hk ↦ Finsupp.notMem_support_iff.1 hk
  refine Finset.sum_subset_zero_on_sdiff hs (fun k hk ↦ ?_) fun k _ ↦ ?_
  · exact Finset.sum_eq_zero fun j _ ↦ by rw [h0 k (Finset.mem_sdiff.1 hk).2]; ring
  · exact Finset.sum_subset hs fun j _ hj ↦ by rw [h0 j hj]; ring

/-- The components of `M (a - b)`, `M_{kl} = B_{min(k,l)}`, are nonnegative, and positive on the
support `I` of the positive part. They are a positive combination of those of the `M w_{ij}`,
`w_{ij} = B_i⁻¹ e_i - B_j⁻¹ e_j`. -/
private theorem pos_of_sum_mul_eq {B α β : ℕ → ℝ} (hBmono : StrictMono B) (hBpos : ∀ k, 0 < B k)
    {I J : Finset ℕ} (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j) (hα : ∀ i ∈ I, 0 < α i)
    (hβ : ∀ j ∈ J, 0 < β j) {m : ℝ} (hm : 0 < m) (hmI : ∑ i ∈ I, α i * B i = m)
    (hmJ : ∑ j ∈ J, β j * B j = m) (hJ : J.Nonempty) (k : ℕ) :
    0 ≤ ∑ i ∈ I, α i * B (min k i) - ∑ j ∈ J, β j * B (min k j) ∧
      (k ∈ I → 0 < ∑ i ∈ I, α i * B (min k i) - ∑ j ∈ J, β j * B (min k j)) := by
  set w : ℕ → ℕ → ℝ := fun i j ↦ B (min k i) / B i - B (min k j) / B j with hw
  have hMx : ∑ i ∈ I, α i * B (min k i) - ∑ j ∈ J, β j * B (min k j) =
      m⁻¹ * ∑ i ∈ I, ∑ j ∈ J, (α i * B i) * (β j * B j) * w i j := by
    have e : ∀ i j, (α i * B i) * (β j * B j) * w i j =
        (α i * B (min k i)) * (β j * B j) - (α i * B i) * (β j * B (min k j)) := fun i j ↦ by
      have := (hBpos i).ne'
      have := (hBpos j).ne'
      rw [hw]
      field_simp
    have h : ∑ i ∈ I, ∑ j ∈ J, (α i * B i) * (β j * B j) * w i j =
        m * (∑ i ∈ I, α i * B (min k i) - ∑ j ∈ J, β j * B (min k j)) := by
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hmI, hmJ]
      ring
    rw [h, inv_mul_cancel_left₀ hm.ne']
  have hw0 : ∀ i j, i < j → 0 ≤ w i j := fun i j hij ↦ by
    refine sub_nonneg.2 ?_
    rcases le_total k i with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hij.le)]
      exact div_le_div_of_nonneg_left (hBpos k).le (hBpos i) (hBmono.monotone hij.le)
    · rw [min_eq_right h, div_self (hBpos i).ne', div_le_one (hBpos j)]
      exact hBmono.monotone (min_le_right _ _)
  have hterm : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ (α i * B i) * (β j * B j) * w i j := fun i hi j hj ↦
    mul_nonneg (mul_nonneg (mul_pos (hα i hi) (hBpos i)).le
      (mul_pos (hβ j hj) (hBpos j)).le) (hw0 i j (hIJ i hi j hj))
  rw [hMx]
  refine ⟨mul_nonneg (inv_nonneg.2 hm.le) (Finset.sum_nonneg fun i hi ↦
    Finset.sum_nonneg (hterm i hi)), fun hk ↦ ?_⟩
  refine mul_pos (inv_pos.2 hm) (Finset.sum_pos' (fun i hi ↦
    Finset.sum_nonneg (hterm i hi)) ⟨k, hk, Finset.sum_pos (fun j hj ↦ ?_) hJ⟩)
  have hkj := hIJ k hk j hj
  refine mul_pos (mul_pos (mul_pos (hα k hk) (hBpos k)) (mul_pos (hβ j hj) (hBpos j))) ?_
  rw [hw]
  dsimp only
  rw [min_self, min_eq_left hkj.le, div_self (hBpos k).ne', sub_pos, div_lt_one (hBpos j)]
  exact hBmono hkj

/-- The inequality `F(b) < F(a)` of the proof of Theorem 7. -/
theorem energySum_lt_energySum (hd : 3 ≤ d) {a b : ℕ →₀ ℝ} (ha : IsIsotropicCoeff d n a)
    (hb : IsIsotropicCoeff d n b) (hab : ∀ i j, i < j → a i = 0 → 0 < a j → b i = 0)
    (hne : a ≠ b) : energySum d b < energySum d a := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set B : ℕ → ℝ := fun k ↦ ((d + k - 2).choose k : ℝ)
  have hBmono : StrictMono B := strictMono_choose hd
  have hBpos : ∀ k, 0 < B k := fun k ↦ Nat.cast_pos.2 (Nat.choose_pos (by omega))
  set c : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + d - 1) / (d - 1)
  have hc : ∀ k, 0 < c k := fun k ↦ by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_pos (by linarith) (by linarith)
  have hnonneg : ∀ {e : ℕ →₀ ℝ}, IsIsotropicCoeff d n e → ∀ k, 0 ≤ e k := fun {e} he k ↦ by
    rcases he.1 k with h | h
    · exact h.ge
    · exact h ▸ (hc k).le
  set S := a.support ∪ b.support with hS
  set I := S.filter fun k ↦ a k ≠ 0 ∧ b k = 0 with hI
  set J := S.filter fun k ↦ a k = 0 ∧ b k ≠ 0 with hJ
  -- `a - b` is supported on `I ∪ J`
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ S, (a k - b k) * f k =
      ∑ i ∈ I, a i * f i - ∑ j ∈ J, b j * f j := fun f ↦ by
    rw [hI, hJ, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases ha0 : a k = 0 <;> by_cases hb0 : b k = 0
    · simp [ha0, hb0]
    · simp [ha0, hb0]
    · simp [ha0, hb0]
    · have : a k = b k := by rw [(ha.1 k).resolve_left ha0, (hb.1 k).resolve_left hb0]
      simp [hb0, this]
  have htr : ∀ {e : ℕ →₀ ℝ}, IsIsotropicCoeff d n e → e.support ⊆ S →
      ∑ k ∈ S, e k * B k = n := fun {e} he hsub ↦ by
    rw [← he.2]
    exact (Finsupp.sum_of_support_subset e hsub (fun k x ↦ x * B k) fun _ _ ↦ zero_mul _).symm
  set m := ∑ i ∈ I, a i * B i with hm
  have hmJ : ∑ j ∈ J, b j * B j = m := by
    have h := hsplit B
    simp only [sub_mul] at h
    rw [Finset.sum_sub_distrib, htr ha Finset.subset_union_left,
      htr hb Finset.subset_union_right, sub_self] at h
    exact (sub_eq_zero.1 h.symm).symm
  have hIa : ∀ i ∈ I, 0 < a i := fun i hi ↦
    (hnonneg ha i).lt_of_ne (Finset.mem_filter.1 hi).2.1.symm
  have hJb : ∀ j ∈ J, 0 < b j := fun j hj ↦
    (hnonneg hb j).lt_of_ne (Finset.mem_filter.1 hj).2.2.symm
  have hIne : I.Nonempty ∧ J.Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra! h
      exact hne (Finsupp.ext h)
    have hkS : k ∈ S := by
      rw [hS, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra! h
      exact hk (h.1.trans h.2.symm)
    have hmpos : 0 < m := by
      rcases ha.1 k with ha0 | ha0 <;> rcases hb.1 k with hb0 | hb0
      · exact absurd (ha0.trans hb0.symm) hk
      · have hkJ : k ∈ J :=
          Finset.mem_filter.2 ⟨hkS, ha0, fun h ↦ hk (ha0.trans h.symm)⟩
        rw [← hmJ]
        exact Finset.sum_pos (fun j hj ↦ mul_pos (hJb j hj) (hBpos j)) ⟨k, hkJ⟩
      · have hkI : k ∈ I :=
          Finset.mem_filter.2 ⟨hkS, fun h ↦ hk (h.trans hb0.symm), hb0⟩
        exact Finset.sum_pos (fun i hi ↦ mul_pos (hIa i hi) (hBpos i)) ⟨k, hkI⟩
      · exact absurd (ha0.trans hb0.symm) hk
    refine ⟨Finset.nonempty_of_sum_ne_zero hmpos.ne', Finset.nonempty_of_sum_ne_zero
      (f := fun j ↦ b j * B j) (hmJ.trans_ne hmpos.ne')⟩
  have hmpos : 0 < m := Finset.sum_pos (fun i hi ↦ mul_pos (hIa i hi) (hBpos i)) hIne.1
  -- by (16), `I` lies below `J`
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j := fun i hi j hj ↦ by
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · exact absurd (h ▸ hj'.1) hi'.1
    · exact absurd (hab j i h hj'.1 (hIa i hi)) hj'.2
  have key := pos_of_sum_mul_eq hBmono hBpos hIJ hIa hJb hmpos hm.symm hmJ hIne.2
  have hMx0 : ∀ k, 0 ≤ ∑ l ∈ S, (a l - b l) * B (min k l) := fun k ↦
    (hsplit _).symm ▸ (key k).1
  have hMxI : ∀ k ∈ I, 0 < ∑ l ∈ S, (a l - b l) * B (min k l) := fun k hk ↦
    (hsplit _).symm ▸ (key k).2 hk
  -- `F(a) - F(b) = (a + b)ᵀ M (a - b)`
  have hF : energySum d a - energySum d b =
      ∑ k ∈ S, (a k + b k) * ∑ l ∈ S, (a l - b l) * B (min k l) := by
    rw [energySum_eq_sum_sum a (s := S) Finset.subset_union_left,
      energySum_eq_sum_sum b (s := S) Finset.subset_union_right]
    have hsym : ∑ k ∈ S, ∑ l ∈ S, b k * a l * B (min k l) =
        ∑ k ∈ S, ∑ l ∈ S, a k * b l * B (min k l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [min_comm]
        ring
    have e : ∀ k l, (a k + b k) * ((a l - b l) * B (min k l)) =
        (a k * a l * B (min k l) - b k * b l * B (min k l)) +
          (b k * a l * B (min k l) - a k * b l * B (min k l)) := fun k l ↦ by ring
    simp only [Finset.mul_sum, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsym]
    ring
  obtain ⟨i, hi⟩ := hIne.1
  refine sub_pos.1 (hF ▸ Finset.sum_pos' (fun k _ ↦
    mul_nonneg (add_nonneg (hnonneg ha k) (hnonneg hb k)) (hMx0 k)) ?_)
  exact ⟨i, (Finset.mem_filter.1 hi).1,
    mul_pos (add_pos_of_pos_of_nonneg (hIa i hi) (hnonneg hb i)) (hMxI i hi)⟩

/-- **Theorem 7.** -/
theorem integral_rieszEnergy_two_le (hd : 3 ≤ d) {a b : ℕ →₀ ℝ} (ha : IsIsotropicCoeff d n a)
    (hb : IsIsotropicCoeff d n b) (hab : ∀ i j, i < j → a i = 0 → 0 < a j → b i = 0) :
    ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d a) n ≤
        ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d b) n ∧
      (a ≠ b → ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d a) n <
        ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d b) n) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hV : 0 < contEnergy d 2 := by
    rw [(contEnergy_two hd).2]
    exact div_pos (by linarith) (by linarith)
  have hlt : a ≠ b → ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d a) n <
      ∫ x, rieszEnergy 2 x ∂dppMeasure (isotropicKernel d b) n := fun hne ↦ by
    rw [integral_rieszEnergy_two hd ha, integral_rieszEnergy_two hd hb]
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_left (energySum_lt_energySum hd ha hb hab hne) _) hV
  refine ⟨?_, hlt⟩
  rcases eq_or_ne a b with rfl | hne
  · exact le_rfl
  · exact (hlt hne).le

/-- **Theorem 7**, last part: the harmonic kernel is optimal among the isotropic projection kernels
with `π_L` points. -/
theorem integral_rieszEnergy_two_harmonicEnsemble_lt (hd : 3 ≤ d) (L : ℕ)
    {K : Sph d → Sph d → ℂ} (hK : IsProjectionKernel K) (hn : HasTrace K (dimPoly d L))
    {g : ℝ → ℂ} (hg : ∀ x y, K x y = g (sphInner x y)) (hne : K ≠ harmonicKernel d L) :
    ∫ x, rieszEnergy 2 x ∂harmonicEnsemble d L <
      ∫ x, rieszEnergy 2 x ∂dppMeasure K (dimPoly d L) := by
  have hd2 : 2 ≤ d := by omega
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨b, hb, rfl⟩ := hK.exists_isIsotropicCoeff hd2 hn hg
  have hker := isotropicKernel_harmonicCoeff hd2 L
  have hab : ∀ i j, i < j → harmonicCoeff d L i = 0 → 0 < harmonicCoeff d L j → b i = 0 := by
    intro i j hij hi hj
    have hjL : j ∈ Finset.range (L + 1) :=
      Finsupp.support_indicator_subset _ _ (Finsupp.mem_support_iff.2 hj.ne')
    have hiL : i ∈ Finset.range (L + 1) :=
      Finset.mem_range.2 (hij.trans (Finset.mem_range.1 hjL))
    rw [harmonicCoeff, Finsupp.indicator_of_mem hiL] at hi
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact absurd hi (div_pos (by linarith) (by linarith)).ne'
  have h := (integral_rieszEnergy_two_le hd (isIsotropicCoeff_harmonicCoeff hd2 L) hb hab).2
    fun h ↦ hne (h ▸ hker)
  rwa [hker] at h

end HarmonicEnsemble
