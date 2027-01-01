/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineAmbientEndpoint

/-! # Vertical lines in the ambient metric of the original slice -/
noncomputable section
open Set Function DifferentialGeometry DifferentialGeometry.Geometry.Operator
open TopologicalSpace Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A complete trajectory of the signed unit gradient has exactly calibrated intrinsic
length. Its ambient distance is bounded above by the parameter difference. Once the
height satisfies the ambient Lipschitz bound on the open slice, the trajectory is an
isometric copy of the real line in the original slice. -/
theorem closedSlice_signed_trajectory_vertical_isometry {I : Set ℝ} (F : MetricFlow I) (t : I)
    {n : ℕ} (V : Opens (SliceManifold F t n)) (u : V → ℝ) (su : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) :
    let g := (SliceManifold.metric F t n).restrictOpen V
    let e (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    (∀ x, normGradSqFun g u x = 1) → ∀ γ : ℝ → V, IsMIntegralCurve γ (gradientFun g u) →
      (∀ a b, riemannianEDistOf g (γ a) (γ b) = edist a b) ∧ LipschitzWith 1 (e ∘ γ) ∧
      ((∀ x y : V, |u x - u y| ≤ dist (e x) (e y)) → Isometry (e ∘ γ)) := by
  intro g e unit γ curve
  have pair (a b : ℝ) :
      riemannianEDistOf g (γ a) (γ b) = edist a b ∧ u (γ b) = (u (γ a) - a) + b := by
    let l := min a b - 1
    let r := max a b + 1
    have ha : a ∈ Ioo l r := ⟨by dsimp [l]; linarith [min_le_left a b],
      by dsimp [r]; linarith [le_max_left a b]⟩
    have hb : b ∈ Ioo l r := ⟨by dsimp [l]; linarith [min_le_right a b],
      by dsimp [r]; linarith [le_max_right a b]⟩
    have c := curve.isMIntegralCurveOn (Ioo l r)
    have line := closedLine_signed_height_on_gradient_interval g u su unit ha γ c
    exact ⟨closedLine_signed_translation_distance g u su unit c line ⟨a,ha⟩ ⟨b,hb⟩,line b hb⟩
  have upper (a b : ℝ) : edist (e (γ a)) (e (γ b)) ≤ edist a b :=
    ((SliceManifold.edist_toSlice_le_riemannianEDistOf t.2 (γ a).val (γ b).val).trans
      (riemannianEDistOf_le_restrictOpen _ V _ _)).trans_eq (pair a b).1
  have lip : LipschitzWith 1 (e ∘ γ) := by
    intro a b
    simpa only [ENNReal.coe_one,one_mul,comp_apply] using upper a b
  refine ⟨fun a b => (pair a b).1,lip,?_⟩
  intro height
  apply Isometry.of_dist_eq
  intro a b
  apply le_antisymm
  · simpa only [NNReal.coe_one,one_mul] using lip.dist_le_mul a b
  · have h := height (γ a) (γ b)
    rw [(pair a b).2] at h
    rwa [Real.dist_eq,show a - b = u (γ a) - ((u (γ a) - a) + b) by ring]

end RicciFlow.VolumeDichotomy
