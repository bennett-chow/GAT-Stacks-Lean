/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integer
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFactorChart

/-! # Simultaneous denominators of a rational row -/
noncomputable section
open scoped nonZeroDivisors
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- All simultaneous denominators of a finite rational inverse row. -/
def nativeDiscDenominators (x : ι → K) : Ideal A :=
  (LinearMap.range (Algebra.linearMap A K)).colon (Set.range x)

/-- The ideal of all entries in all cleared rows. -/
def nativeDiscEntryIdeal (x : ι → K) : Ideal A :=
  Ideal.span {b | ∃ a ∈ nativeDiscDenominators A x, ∃ i, algebraMap A K b = a • x i}

/-- A prime containing all cleared entries admits a strict
intermediate prime with both elements needed for the two lifts. -/
def nativeDiscRowIdealContract (x : ι → K) : Prop :=
  (∃ i, x i = 1) →
    ∀ q : Ideal A, q.IsPrime → nativeDiscEntryIdeal A x ≤ q →
      ∃ P : Ideal A, P.IsPrime ∧ P < q ∧ nativeDiscDenominators A x ≤ P ∧
        (∃ g ∈ nativeDiscDenominators A x, g ≠ 0) ∧ (∃ d ∈ nativeDiscEntryIdeal A x, d ∉ P)

variable [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [IsFractionRing A K]

omit [IsNoetherianRing A] [IsIntegrallyClosed A] in
private lemma clear_row [Finite ι] (x : ι → K) :
    ∃ g ∈ nativeDiscDenominators A x, g ≠ 0 := by
  obtain ⟨g, hg⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ x
  refine ⟨g, Submodule.mem_colon.mpr ?_, nonZeroDivisors.coe_ne_zero g⟩
  rintro _ ⟨i, rfl⟩
  exact hg i

omit [IsDomain A] in
private lemma stable_prime (P : Ideal A) (g : A) (hg : g ∈ P) (hg' : g ≠ 0) (u : K)
    (hu : ∀ z ∈ P, ∃ t ∈ P, algebraMap A K t = u * algebraMap A K z) :
    ∃ t : A, algebraMap A K t = u := by
  let N := Submodule.map (Algebra.linearMap A K) P
  have hn : N ≠ ⊥ := by
    intro he
    have hm : algebraMap A K g ∈ N := ⟨g, hg, rfl⟩
    rw [he, Submodule.mem_bot] at hm
    exact hg' (IsFractionRing.injective A K (hm.trans (map_zero _).symm))
  apply (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed A)
  have hfg : N.FG := Submodule.FG.map _ P.fg_of_isNoetherianRing
  refine isIntegral_of_smul_mem_submodule N hn hfg u ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, ht, h⟩ := hu z hz
  exact ⟨t, ht, h⟩

omit [IsDomain A] in
private lemma entry_outside (x : ι → K) (P : Ideal A)
    (hP : P ∈ (nativeDiscDenominators A x).minimalPrimes)
    (g : A) (hg : g ∈ P) (hg' : g ≠ 0) :
    ∃ d ∈ nativeDiscEntryIdeal A x, d ∉ P := by
  let D := nativeDiscDenominators A x
  have hc : D.colon {(1 : A)} = D := by
    ext z
    simp only [Submodule.mem_colon_singleton, smul_eq_mul, mul_one]
  obtain ⟨c, he⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes
    (show P ∈ (D.colon {(1 : A)}).minimalPrimes by rw [hc]; exact hP)
  by_contra! h
  have hmem : c ∈ D := by
    apply Submodule.mem_colon.mpr
    rintro _ ⟨i, rfl⟩
    apply stable_prime A P g hg hg' (c • x i)
    intro z hz
    have hz' : z * c ∈ D := Submodule.mem_colon_singleton.mp (he ▸ hz : z ∈ D.colon {c})
    obtain ⟨t, ht⟩ := Submodule.mem_colon.mp hz' (x i) (Set.mem_range_self i)
    have ht' : algebraMap A K t = (z * c) • x i := ht
    refine ⟨t, h t (Ideal.subset_span ⟨z * c, hz', i, ht'⟩), ?_⟩
    rw [ht', mul_smul, Algebra.smul_def z, mul_comm]
  have hone : (1 : A) ∈ P := he.symm ▸ Submodule.mem_colon_singleton.mpr (by simpa)
  exact hP.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr hone)

/-- Clearing denominators and normality force a strict
intermediate prime. This works even if individual entries vanish. -/
theorem native_disc_row_ideal [Finite ι] (x : ι → K) : nativeDiscRowIdealContract A x := by
  rintro ⟨i, hi⟩ q hq hq'
  have hs : nativeDiscDenominators A x ≤ nativeDiscEntryIdeal A x := by
    intro a ha
    refine Ideal.subset_span ⟨a, ha, i, ?_⟩
    rw [hi, Algebra.smul_def, mul_one]
  obtain ⟨P, hp, hle⟩ := Ideal.exists_minimalPrimes_le (hs.trans hq')
  obtain ⟨g, hg, hg'⟩ := clear_row A x
  obtain ⟨d, hd, hd'⟩ := entry_outside A x P hp g (hp.1.2 hg) hg'
  exact ⟨P, hp.1.1, lt_of_le_not_ge hle (fun e => hd' (e (hq' hd))),
    hp.1.2, ⟨g, hg, hg'⟩, d, hd, hd'⟩

end DifferentialGeometry.PDE.RicciFlow
end
