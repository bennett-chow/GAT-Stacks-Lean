/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Noetherian.Basic

/-! # Homogeneous ideals separating the two sides of a closed cover

Let K be the ideal of the closed fiber in a projective presentation.
After taking powers, add K back to each ideal. The sum then contains a
power of the irrelevant ideal over the base ring itself. The mixed product
still lies in K, even when K is not radical.
-/

open Set ProjectiveSpectrum

namespace MMPCheck

variable {S σ : Type*} [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]

private theorem homogeneous_power {J : Ideal S} (h : J.IsHomogeneous 𝒜) (k : ℕ) :
    (J ^ k).IsHomogeneous 𝒜 := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top _
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul h

private theorem closed_side {C : Set (ProjectiveSpectrum 𝒜)} (hC : IsClosed C)
    (P : ProjectiveSpectrum 𝒜) (k : ℕ)
    (hp : ((vanishingIdeal C).toIdeal ⊓ (HomogeneousIdeal.irrelevant 𝒜).toIdeal) ^ k ≤
      P.asHomogeneousIdeal.toIdeal) : P ∈ C := by
  have h : (vanishingIdeal C).toIdeal ⊓ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      P.asHomogeneousIdeal.toIdeal := fun _ hx =>
    P.isPrime.mem_of_pow_mem k (hp (Ideal.pow_mem_pow hx k))
  have sub := (P.isPrime.inf_le.mp h).resolve_right P.not_irrelevant_le
  rw [← hC.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure 𝒜]
  exact sub

private theorem vanish_le_point {C : Set (ProjectiveSpectrum 𝒜)}
    {P : ProjectiveSpectrum 𝒜} (hp : P ∈ C) :
    (vanishingIdeal C).toIdeal ≤ P.asHomogeneousIdeal.toIdeal :=
  fun f hf => (mem_vanishingIdeal C f).mp hf P hp

/-- The two given points need only lie on the respective sides of the
separation. They need not be closed points of the total space. -/
theorem separating_homogeneous_ideals [IsNoetherianRing S]
    (K : Ideal S) (hK : K.IsHomogeneous 𝒜)
    (C D : Set (ProjectiveSpectrum 𝒜)) (hC : IsClosed C) (hD : IsClosed D)
    (cov : zeroLocus 𝒜 K ⊆ C ∪ D)
    (disj : ¬(zeroLocus 𝒜 K ∩ (C ∩ D)).Nonempty)
    (P Q : ProjectiveSpectrum 𝒜) (hp : P ∈ zeroLocus 𝒜 K ∩ C)
    (hq : Q ∈ zeroLocus 𝒜 K ∩ D) :
    ∃ (n : ℕ) (J L : Ideal S), J.IsHomogeneous 𝒜 ∧ L.IsHomogeneous 𝒜 ∧
      J ≤ P.asHomogeneousIdeal.toIdeal ∧ L ≤ Q.asHomogeneousIdeal.toIdeal ∧
      J * L ≤ K ∧ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n ≤ J ⊔ L := by
  let H := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  let U := (vanishingIdeal C).toIdeal ⊓ H
  let V := (vanishingIdeal D).toIdeal ⊓ H
  have mixed : U * V ≤ K.radical := by
    rw [hK.radical_eq]
    apply le_sInf
    rintro T ⟨ht, hkt, pt⟩
    by_cases h : H ≤ T
    · exact Ideal.mul_le_left.trans (inf_le_right.trans h)
    let Z : ProjectiveSpectrum 𝒜 := ⟨⟨T, ht⟩, pt, h⟩
    rcases cov (show Z ∈ zeroLocus 𝒜 K from hkt) with m | m
    · exact Ideal.mul_le_left.trans (inf_le_left.trans (vanish_le_point m))
    · exact Ideal.mul_le_right.trans (inf_le_left.trans (vanish_le_point m))
  obtain ⟨r, hpow⟩ := Ideal.exists_pow_le_of_le_radical_of_fg mixed (IsNoetherian.noetherian _)
  let k := r + 1
  have hk : U ^ k * V ^ k ≤ K := by
    rw [← mul_pow]
    exact (Ideal.pow_le_pow_right (Nat.le_succ r)).trans hpow
  let J := U ^ k ⊔ K
  let L := V ^ k ⊔ K
  have hh : H.IsHomogeneous 𝒜 := (HomogeneousIdeal.irrelevant 𝒜).isHomogeneous
  have hj : J.IsHomogeneous 𝒜 :=
    (homogeneous_power ((vanishingIdeal C).isHomogeneous.inf hh) k).sup hK
  have hl : L.IsHomogeneous 𝒜 :=
    (homogeneous_power ((vanishingIdeal D).isHomogeneous.inf hh) k).sup hK
  have radical : H ≤ (J ⊔ L).radical := by
    rw [(hj.sup hl).radical_eq]
    apply le_sInf
    rintro T ⟨ht, hsup, pt⟩
    by_contra hn
    let Z : ProjectiveSpectrum 𝒜 := ⟨⟨T, ht⟩, pt, hn⟩
    have u : J ≤ T := le_sup_left.trans hsup
    have v : L ≤ T := le_sup_right.trans hsup
    exact disj ⟨Z, show K ≤ T from le_sup_right.trans u,
      closed_side hC Z k (le_sup_left.trans u), closed_side hD Z k (le_sup_left.trans v)⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg radical (IsNoetherian.noetherian _)
  have power (A : Ideal S) : A ^ k ≤ A :=
    (Ideal.pow_le_pow_right (Nat.succ_pos r)).trans_eq (pow_one A)
  refine ⟨n, J, L, hj, hl, ?_, ?_, ?_, hn⟩
  · exact sup_le ((power U).trans (inf_le_left.trans (vanish_le_point hp.2))) hp.1
  · exact sup_le ((power V).trans (inf_le_left.trans (vanish_le_point hq.2))) hq.1
  unfold J L
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  exact sup_le (sup_le hk Ideal.mul_le_right) (sup_le Ideal.mul_le_left Ideal.mul_le_left)

end MMPCheck
