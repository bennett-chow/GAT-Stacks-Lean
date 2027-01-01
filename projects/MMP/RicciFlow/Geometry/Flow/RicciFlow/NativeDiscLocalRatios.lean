/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCurve

/-! # Finite inverse rows at all affine primes -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.RankMass
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- On the i-th projective patch every ratio has a denominator
avoiding the prime. The denominators may differ with the coordinate. -/
def nativeDiscInverseGerm (x : ι → K) (q : Ideal A) : Prop :=
  ∃ i, x i ≠ 0 ∧ ∀ j, ∃ s : A, s ∉ q ∧ ∃ b : A, algebraMap A K b = s • (x j / x i)

/-- Finite rows from a generating family of simultaneous denominators.
One choice works for all primes, before any evaluation is selected. -/
def nativeDiscLocalRatiosContract (x : ι → K) : Prop :=
  (∃ i, x i = 1) →
    ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → ι → A),
      Ideal.span (Set.range a) = nativeDiscDenominators A x ∧
      (∀ k j, algebraMap A K (b k j) = a k • x j) ∧
      (∀ I : Ideal A, nativeDiscEntryIdeal A x ≤ I ↔ ∀ k j, b k j ∈ I) ∧
      ∀ q : Ideal A, q.IsPrime → (nativeDiscInverseGerm A x q ↔ ∃ k j, b k j ∉ q)

private lemma local_fraction [Finite ι] (x : ι → K) (hx : ∃ i, x i = 1)
    (q : Ideal A) (hq : q.IsPrime) (hg : nativeDiscInverseGerm A x q) :
    ¬ nativeDiscEntryIdeal A x ≤ q := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨i, hi, hs⟩ := hg
  choose s hs b hb using hs
  let d := ∏ j, s j
  have hd : d ∉ q := by
    intro hm
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    exact hs j hj
  have h (j : ι) : ∃ t : A, algebraMap A K t = d • (x j / x i) := by
    obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ j)
    refine ⟨u * b j, ?_⟩
    rw [map_mul, hb, show d = s j * u from hu, mul_comm (s j), mul_smul,
      Algebra.smul_def u]
  obtain ⟨k, hk⟩ := hx
  obtain ⟨a, ha⟩ := h k
  rw [hk, Algebra.smul_def, ← mul_div_assoc, mul_one] at ha
  have hax (j : ι) : a • x j = d • (x j / x i) := by
    rw [Algebra.smul_def, ha, Algebra.smul_def, div_mul_eq_mul_div, mul_div_assoc]
  have ha' : a ∈ nativeDiscDenominators A x := by
    apply Submodule.mem_colon.mpr
    rintro _ ⟨j, rfl⟩
    rw [hax]
    exact h j
  intro hle
  apply hd
  apply hle
  refine Ideal.subset_span ⟨a, ha', i, ?_⟩
  rw [Algebra.smul_def, ha, div_mul_cancel₀ _ hi]

private lemma finite_entries [IsFractionRing A K] (x : ι → K)
    {n : ℕ} (a : Fin n → A) (b : Fin n → ι → A)
    (ha : Ideal.span (Set.range a) = nativeDiscDenominators A x)
    (hb : ∀ k j, algebraMap A K (b k j) = a k • x j) (I : Ideal A) :
    nativeDiscEntryIdeal A x ≤ I ↔ ∀ k j, b k j ∈ I := by
  constructor
  · intro h k j
    apply h
    refine Ideal.subset_span ⟨a k, ?_, j, hb k j⟩
    rw [← ha]
    exact Ideal.subset_span ⟨k, rfl⟩
  intro h
  let N := Submodule.map (Algebra.linearMap A K) I
  have hle : nativeDiscDenominators A x ≤ N.colon (Set.range x) := by
    rw [← ha]
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply Submodule.mem_colon.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨b k j, h k j, hb k j⟩
  apply Ideal.span_le.mpr
  rintro t ⟨u, hu, j, ht⟩
  obtain ⟨w, hw, he⟩ := Submodule.mem_colon.mp (hle hu) (x j) ⟨j, rfl⟩
  have he' : algebraMap A K w = u • x j := he
  exact IsFractionRing.injective A K (he'.trans ht.symm) ▸ hw

/-- Choose denominators before the prime, then characterize exactly
where the normalized projective coordinates extend as fractions. -/
theorem native_disc_local_ratios [IsNoetherianRing A]
    [IsFractionRing A K] [Finite ι] (x : ι → K) :
    nativeDiscLocalRatiosContract A x := by
  intro hx
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (nativeDiscDenominators A x).fg_of_isNoetherianRing
  have h (k : Fin n) (j : ι) : ∃ t : A, algebraMap A K t = a k • x j := by
    have hk : a k ∈ nativeDiscDenominators A x := by
      rw [← ha]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact Submodule.mem_colon.mp hk (x j) ⟨j, rfl⟩
  choose b hb using h
  have hf := finite_entries A x a b ha hb
  refine ⟨n, a, b, ha, hb, hf, ?_⟩
  intro q hq
  constructor
  · intro hg
    by_contra! hv
    exact local_fraction A x hx q hq hg ((hf q).mpr hv)
  rintro ⟨k, i, hi⟩
  have hn : x i ≠ 0 := by
    intro hz
    have he := hb k i
    rw [hz, smul_zero, ← map_zero (algebraMap A K)] at he
    exact hi ((IsFractionRing.injective A K he).symm ▸ q.zero_mem)
  refine ⟨i, hn, fun j => ⟨b k i, hi, b k j, ?_⟩⟩
  rw [hb, Algebra.smul_def (b k i), hb, Algebra.smul_def, Algebra.smul_def,
    mul_assoc, mul_div_cancel₀ _ hn]

end DifferentialGeometry.PDE.RicciFlow
end
