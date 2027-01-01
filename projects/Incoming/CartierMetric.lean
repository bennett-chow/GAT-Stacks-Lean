/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted evaluation of local pluricanonical frames.
-/
import AdaptedCover

/-! # The Hermitian norm of a Cartier frame

At each complex point choose the frame indexed by a covering open
through its image. Sending that frame to its positive length in ℂ
is a complex linear isometry of the Hermitian line at this point.
No regularity of these pointwise isometries is needed. Smoothness
is tested on the squared norms of the actual local frames.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} [IsIntegral X] {κ : Type*}

/-- Evaluate a rational multiple f of the fixed rational pluricanonical
form. Its coefficient in the selected frame is f times the selected
Cartier equation. Use zero outside the domain of regularity. -/
def cartierValue (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (L : (Sℂ ⟶ X) → ℝ)
    (g : Sℂ ⟶ X) (f : X.functionField) : ℂ := by
  classical
  let x := g (IsLocalRing.closedPoint ℂ)
  let A := X.presheaf.stalk x
  exact if h : ∃ u : A, algebraMap A X.functionField u = f * d (cover x).choose then
    nativeDiscPointEvaluation g h.choose * (L g : ℂ) else 0

/-- Squared norm of the frame given by the inverse of the local equation
times the rational pluricanonical form. Only values on U j are used. -/
def cartierFrameWeight (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (L : (Sℂ ⟶ X) → ℝ) (j : κ) (g : Sℂ ⟶ X) : ℝ :=
  ‖cartierValue U d cover L g (d j)⁻¹‖ ^ 2

private theorem weight_eq (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (L : (Sℂ ⟶ X) → ℝ) (j : κ) (g : Sℂ ⟶ X) :
    let x := g (IsLocalRing.closedPoint ℂ)
    let A := X.presheaf.stalk x
    ∀ u : A, d (cover x).choose = algebraMap A X.functionField u * d j →
      cartierFrameWeight U d cover L j g =
        ‖nativeDiscPointEvaluation g u * (L g : ℂ)‖ ^ 2 := by
  intro x A u hu
  have hv : algebraMap A X.functionField u = (d j)⁻¹ * d (cover x).choose := by
    rw [hu, mul_comm (algebraMap A X.functionField u), inv_mul_cancel_left₀ (hd j)]
  have h : ∃ a : A, algebraMap A X.functionField a = (d j)⁻¹ * d (cover x).choose := ⟨u, hv⟩
  have he : h.choose = u := IsFractionRing.injective A X.functionField
    (h.choose_spec.trans hv.symm)
  unfold cartierFrameWeight cartierValue
  dsimp only
  rw [dite_eq_left h, he]

/-- Each local frame has positive weight wherever it is a generator. -/
theorem cartier_weight_pos (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ a : X.presheaf.stalk x, IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField a * d k)
    (L : (Sℂ ⟶ X) → ℝ) (j : κ) (g : Sℂ ⟶ X)
    (hj : g (IsLocalRing.closedPoint ℂ) ∈ U j) (hL : 0 < L g) :
    0 < cartierFrameWeight U d cover L j g := by
  let x := g (IsLocalRing.closedPoint ℂ)
  obtain ⟨a, ha, he⟩ := ht (cover x).choose j x (cover x).choose_spec hj
  rw [weight_eq U d cover hd L j g a he]
  have hn : (L g : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  exact pow_pos (norm_pos_iff.mpr
    (mul_ne_zero (ha.map (nativeDiscPointEvaluation g)).ne_zero hn)) _

/-- If d j = a times d k, the kth frame is a times the jth frame.
Compute both in one fiber to obtain the squared norm transformation. -/
theorem cartier_weight_transitions {V : Type*} (r : V → (Sℂ ⟶ X))
    (U : κ → X.Opens) (d : κ → X.functionField) (cover : ∀ x : X, ∃ j, x ∈ U j)
    (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ a : X.presheaf.stalk x, IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField a * d k)
    (L : (Sℂ ⟶ X) → ℝ) :
    WeightTransitions r U d (cartierFrameWeight U d cover L) := by
  intro j k v x hj hk
  let A := X.presheaf.stalk x
  obtain ⟨a, ha, he⟩ := ht j k x hj hk
  obtain ⟨b, _, hb⟩ := ht (cover x).choose j x (cover x).choose_spec hj
  have hc : d (cover x).choose = algebraMap A X.functionField (a * b) * d k := by
    rw [map_mul, mul_comm (algebraMap A X.functionField a), mul_assoc, ← he]
    exact hb
  refine ⟨a, ha, he, ?_⟩
  rw [weight_eq U d cover hd L k (r v) (a * b) hc, weight_eq U d cover hd L j (r v) b hb,
    map_mul, mul_assoc, norm_mul, mul_pow]

end MMPCheck

end
