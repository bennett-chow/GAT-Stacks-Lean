/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the line metric for both normalizations.
-/
import AffineAdjustment
import FiberWeights

/-! # The frame coefficients of the given Hermitian line metric -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    {κ : Type*} {n : ℕ}

/-- Smoothness, positivity and the frame transition rule use the same
squared norm, at regular and singular labels alike. -/
theorem norm_atlas_data (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (U : κ → X.Opens) (d : κ → X.functionField) (hd : ∀ j, d j ≠ 0)
    (ho : ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = v x)
    (h : ∀ q : OverPoint s, CartierNorm v q.val)
    (hs : ∀ j (q : OverPoint s), q.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      AmbientSmoothGerm (fun t => (f t).rep) q (fun t => cartierNormValue (h t) (d j))) :
    let H := metricWeights s v d h
    WeightTransitions (Subtype.val : OverPoint s → _) U d H ∧
    ∀ j (q : OverPoint s), q.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      0 < H j q.val ∧ AmbientSmoothGerm (fun t => (f t).rep) q (H j ∘ Subtype.val) := by
  intro H
  obtain ⟨trans, pos⟩ := weights_of_norms hn v Subtype.val U d hd ho H h
    (metric_weights_eq s v U d h)
  refine ⟨trans, fun j q hq => ⟨pos j q hq, ?_⟩⟩
  have he : H j ∘ Subtype.val = fun t : OverPoint s => cartierNormValue (h t) (d j) := by
    funext t
    change metricWeights s v d h j t.val = _
    unfold metricWeights
    rw [dite_eq_left t.property]
  rw [he]
  exact hs j q hq

end MMPCheck.Projective
end
