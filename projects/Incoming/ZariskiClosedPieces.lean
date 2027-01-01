/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import ClosedPointTransferCheck
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Reduce each affine chart of a closed fiber to domains -/

namespace MMPCheck

open Set Topology PrimeSpectrum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [JacobsonSpace X]

/-- On each chart the zero loci of the minimal primes over its ideal
cover the entire closed fiber in that chart, including nonreduced fibers. -/
theorem preconnected_preimage_of_affine_domains
    (g : Y → X) (onto : closedPoints X ⊆ range g)
    (S : Set X) (hs : IsClosed S) (hc : IsPreconnected S)
    (charts : ∀ x ∈ S, ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A)
      (j : PrimeSpectrum A → X), IsOpenEmbedding j ∧ x ∈ range j ∧
      ∀ P : Ideal A, P.IsPrime → IsPreconnected (g ⁻¹' (j '' zeroLocus (P : Set A)))) :
    IsPreconnected (g ⁻¹' S) := by
  apply preconnected_range_of_closed_point_pieces g onto S hs hc
  intro x hx
  obtain ⟨A, hA, hN, j, hj, hmem, conn⟩ := charts x hx
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp (hs.preimage hj.continuous)
  have image (P : I.minimalPrimes) : ∃ C : Set X, IsClosed C ∧
      j '' zeroLocus (P.val : Set A) = C ∩ range j :=
    hj.isEmbedding.isInducing.image_eq_isClosed_inter_range (isClosed_zeroLocus _)
  choose Z hZ e using image
  refine ⟨range j, I.minimalPrimes, (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).to_subtype,
    Z, hj.isOpen_range, hmem, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ hy
    have hIy : y ∈ j ⁻¹' S := hy
    rw [hI] at hIy
    obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ y.asIdeal from hIy)
    have hm : j y ∈ j '' zeroLocus (P : Set A) := ⟨y, hle, rfl⟩
    change j y ∈ j '' zeroLocus ((⟨P, hP⟩ : I.minimalPrimes).val : Set A) at hm
    rw [e ⟨P, hP⟩] at hm
    exact ⟨⟨P, hP⟩, hm.1⟩
  · intro P
    refine ⟨hZ P, ?_, ?_⟩
    · rw [inter_comm, ← e P]
      rintro _ ⟨y, hy, rfl⟩
      change y ∈ j ⁻¹' S
      rw [hI]
      exact P.property.1.2.trans (show P.val ≤ y.asIdeal from hy)
    · rw [inter_comm (range j), ← e P]
      exact conn _ P.property.1.1

end MMPCheck
