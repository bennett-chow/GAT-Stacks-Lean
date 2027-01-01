/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted recovery of frame lengths from Hermitian weights.
-/
import CartierMetric

/-! # Recovering the positive length of the selected frame

The local squared norms determine a positive length at each point of
the given family. No choice of a continuous frame is needed.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace MMPCheck

open private weight_eq from CartierMetric

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} [IsIntegral X] {κ V : Type*}

/-- Taking the positive square root in the selected frame recovers
the prescribed squared norms of every frame through the same point. -/
theorem hermitian_weights (r : V → (Sℂ ⟶ X)) (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (H : κ → (Sℂ ⟶ X) → ℝ)
    (hp : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < H j (r v))
    (ht : WeightTransitions r U d H) :
    ∃ L : (Sℂ ⟶ X) → ℝ, (∀ v, 0 < L (r v)) ∧
      ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
        cartierFrameWeight U d cover L j (r v) = H j (r v) := by
  let k := fun g : Sℂ ⟶ X => (cover (g (IsLocalRing.closedPoint ℂ))).choose
  let L := fun g => Real.sqrt (H (k g) g)
  have h (v : V) : 0 < H (k (r v)) (r v) := hp _ v (cover _).choose_spec
  have hL (v : V) : 0 < L (r v) := Real.sqrt_pos.mpr (h v)
  refine ⟨L, hL, ?_⟩
  intro j v hj
  obtain ⟨a, _, ha, he⟩ := ht (k (r v)) j v (cover _).choose_spec hj
  rw [weight_eq U d cover hd L j (r v) a ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hL v), mul_pow, he]
  exact congrArg _ (Real.sq_sqrt (h v).le)

/-- For a fixed selection of frames the positive length is unique on
the given family of points. -/
theorem hermitian_length_unique (r : V → (Sℂ ⟶ X)) (U : κ → X.Opens)
    (d : κ → X.functionField) (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (L L' : (Sℂ ⟶ X) → ℝ) (hL : ∀ v, 0 < L (r v)) (hL' : ∀ v, 0 < L' (r v))
    (he : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      cartierFrameWeight U d cover L j (r v) = cartierFrameWeight U d cover L' j (r v)) :
    ∀ v, L (r v) = L' (r v) := by
  intro v
  let x := r v (IsLocalRing.closedPoint ℂ)
  let k := (cover x).choose
  have ha : d k = algebraMap (X.presheaf.stalk x) X.functionField 1 * d k := by
    rw [map_one, one_mul]
  have e := congrArg Real.sqrt (he k v (cover x).choose_spec)
  rw [weight_eq U d cover hd L k (r v) 1 ha, weight_eq U d cover hd L' k (r v) 1 ha,
    map_one, one_mul, one_mul, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (hL v), abs_of_pos (hL' v)] at e
  exact e

end MMPCheck
end
