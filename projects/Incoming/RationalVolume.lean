/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the prescribed volume for different rational top forms.
-/
import WedgeVolume
import KltRatioChange
import CartierMetric

/-! # Changing the rational top form in the local measure law

If the top form is multiplied by a rational function, multiply every
Cartier equation by the corresponding power of that function. The
resulting local generator is unchanged. Both cancellations take place
in the function field before any evaluation at a point.
-/

noncomputable section
open Manifold CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] {κ : Type*}

/-- A common nonzero rational factor cancels in the ratio of the selected
equation to any other equation. This also preserves the zero extensions
at points where the rational ratio has no regular representative. -/
theorem weight_of_rational_change (U : κ → X.Opens) (d d' : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (L : (Sℂ ⟶ X) → ℝ)
    (a : X.functionField) (ha : a ≠ 0) (hd : ∀ j, d' j = a * d j) :
    cartierFrameWeight U d' cover L = cartierFrameWeight U d cover L := by
  have he (j k : κ) : (d' j)⁻¹ * d' k = (d j)⁻¹ * d k := by
    rw [hd j, hd k, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ ha]
  funext j g
  classical
  let x := g (IsLocalRing.closedPoint ℂ)
  let A := X.presheaf.stalk x
  let W := fun f : X.functionField =>
    if h : ∃ u : A, algebraMap A X.functionField u = f then
      nativeDiscPointEvaluation g h.choose * (L g : ℂ) else 0
  exact congrArg (fun f => ‖W f‖ ^ 2) (he j (cover x).choose)

variable [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)

/-- The coefficient of the local generator in the given tuple agrees as
a rational function, so its representatives agree on whole neighborhoods. -/
theorem coefficient_of_rational_change {r : V → (Sℂ ⟶ X)} {B : Module.Basis Iₙ ℂ F}
    (Q R : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    {v : V} (c : KltChart r B v) (ℓ : ℕ) (a : X.functionField) :
    rationalCoefficient c Q ℓ a = rationalCoefficient c R ℓ (Q.det R ^ ℓ * a) := by
  simp only [rationalCoefficient, frame_coefficient_change]

/-- The local test selects the same tuples, representatives and densities
for the new rational top form, with the same model basis and normalization. -/
theorem volume_of_rational_change (r : V → (Sℂ ⟶ X))
    (Q R : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (B : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens) (d d' : X → X.functionField)
    (S : X → (Sℂ ⟶ X) → ℝ) (C : ℝ) (hd : ∀ j, d' j = Q.det R ^ ℓ * d j) :
    IsCanonicalVolume r Q B ℓ U d S C = IsCanonicalVolume r R B ℓ U d' S C := by
  funext μ
  unfold IsCanonicalVolume
  simp only [hd, ← coefficient_of_rational_change Q R]

/-- Compare the two actual families of frame weights for a fixed choice
of covering patches, including the centered cover used in the application. -/
theorem volume_of_rational_frame (r : V → (Sℂ ⟶ X))
    (Q R : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (B : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : κ → X.Opens) (d d' : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (L : (Sℂ ⟶ X) → ℝ) (C : ℝ) (k : X → κ)
    (hd : ∀ j, d' j = Q.det R ^ ℓ * d j) :
    IsCanonicalVolume r Q B ℓ (U ∘ k) (d ∘ k) (cartierFrameWeight U d cover L ∘ k) C =
      IsCanonicalVolume r R B ℓ (U ∘ k) (d' ∘ k) (cartierFrameWeight U d' cover L ∘ k) C := by
  rw [weight_of_rational_change U d d' cover L _ (pow_ne_zero ℓ (Q.isUnit_det R).ne_zero) hd]
  exact volume_of_rational_change r Q R B ℓ (U ∘ k) (d ∘ k) (d' ∘ k) _ C (fun x => hd (k x))

end MMPCheck
end
