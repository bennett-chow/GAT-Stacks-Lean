/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TorusPowerCertificate

/-! # Certificates with a uniform integral torus power -/

namespace RicciFlow.EtaSignature

open FiniteCyclicSubgroups IndexTheory.SphericalCotangentDefect
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- Reduce a specified global unit to the order of each distinct cyclic subgroup.
All arithmetic in this construction is executable. -/
def uniformCyclicWeights (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {N : ℕ} (hN : Fintype.card G ∣ N) (q : (ZMod N)ˣ) : CyclicWeights G :=
  fun s hs => ZMod.unitsMap ((card_dvd s hs).trans hN) q

/-- The reduced weight is the same specified integer in every cyclic carrier. -/
theorem uniformCyclicWeights_val (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {N Q : ℕ} (hN : Fintype.card G ∣ N) (q : (ZMod N)ˣ)
    (hq : (q : ZMod N) = Q) (s : Finset G) (hs : s ∈ cyclicCarriers G) :
    (uniformCyclicWeights G hN q s hs : ZMod s.card) = Q := by
  rw [uniformCyclicWeights, ZMod.unitsMap_val, hq]
  exact ZMod.cast_natCast ((card_dvd s hs).trans hN) _

/-- Actual positive generator normal forms and freeness produce the certificates;
no defect sum or spectral conclusion is an input. -/
noncomputable def uniformTorusCertificates {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1)
    {N Q : ℕ} (hN : Fintype.card G ∣ N) (q : (ZMod N)ˣ)
    (hq : (q : ZMod N) = Q)
    (hnormal : ∀ g : G, ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧
        standardMatrix (ρ g).toLinearEquiv.toLinearMap =
          P * torusMatrix z (z ^ Q) * Pᵀ) :
    CyclicCertificates ρ (uniformCyclicWeights G hN q) := by
  classical
  intro s hs
  have : NeZero s.card := ⟨(card_pos s hs).ne'⟩
  apply Classical.choice
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := carrierSubgroup s hs)
  let φ := zmodMulEquivOfGenerator hg (card_carrierSubgroup s hs)
  obtain ⟨z, P, hP, hp, hmat⟩ := hnormal (φ (Multiplicative.ofAdd 1))
  exact exists_torusPowerCertificate ρ hfree _ φ Q
    (uniformCyclicWeights G hN q s hs)
    (uniformCyclicWeights_val G hN q hq s hs) z P hP hp hmat

/-- Uniform weights permit the existing evaluator to use the multiset of actual
cyclic-subgroup orders. This equality is useful for exact executable regressions. -/
theorem rationalEta_uniformCyclicWeights_eq_orderSum
    (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {N Q : ℕ} (hN : Fintype.card G ∣ N) (q : (ZMod N)ˣ)
    (hq : (q : ZMod N) = Q) :
    rationalEta (uniformCyclicWeights G hN q) = -4 / Fintype.card G *
      (((cyclicCarriers G).val.map Finset.card).map
        (DedekindSum.primitiveSumRat Q)).sum := by
  unfold rationalEta
  congr 1
  simp only [Multiset.map_map]
  change _ = ∑ s ∈ cyclicCarriers G, DedekindSum.primitiveSumRat Q s.card
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro s _
  have : NeZero s.val.card := ⟨(card_pos s.val s.property).ne'⟩
  apply DedekindSum.primitiveSumRat_congr
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    uniformCyclicWeights_val G hN q hq s.val s.property

end RicciFlow.EtaSignature
