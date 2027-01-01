/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Schauder.Holder.CompleteSpace
import DifferentialGeometry.Analysis.Schauder.Holder.Operator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bounded Hölder restrictions and Lipschitz Riesz evaluation

A smooth function is bounded Lipschitz on a convex relatively compact interior
set. A bounded map from a real Hilbert space to this Hölder space has Lipschitz
Riesz evaluation vectors, with the actual evaluation identity and norm bound.
-/
noncomputable section
open Set
open scoped NNReal ENNReal ContDiff
namespace DifferentialGeometry.Analysis.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isBoundedHolder_restriction_of_smooth
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : Convex ℝ U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    IsBoundedHolder 1 (fun x : U => f x) := by
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn (hf.continuousOn.mono hUΩ)
  obtain ⟨L, hL⟩ := hUc.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hUΩ)
  have hLipOn : LipschitzOnWith L.toNNReal f U :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx =>
        (hf.contDiffAt (hΩ.mem_nhds (hUΩ (subset_closure hx)))).differentiableAt (by simp))
      (fun x hx => by
        change ‖fderiv ℝ f x‖₊ ≤ L.toNNReal
        exact_mod_cast (hL x (subset_closure hx)).trans (Real.le_coe_toNNReal L)) hU
  have hLip : LipschitzWith L.toNNReal (fun x : U => f x) := by
    intro x y
    exact hLipOn x.property y.property
  change eSupNormOn univ (fun x : U => f x) + eHolderNorm 1 (fun x : U => f x) ≠ ⊤
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ne_top_of_le_ne_top (show ENNReal.ofReal C ≠ ⊤ from ENNReal.ofReal_ne_top)
    rw [eSupNormOn_le]
    intro x _
    exact ENNReal.ofReal_le_ofReal (hC x (subset_closure x.property))
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hLip.holderWith.eHolderNorm_le
end DifferentialGeometry.Analysis.Schauder
noncomputable section
open scoped BoundedContinuousFunction
namespace DifferentialGeometry.Analysis.Schauder
variable {X E : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem exists_lipschitz_riesz_of_boundedHolder
    (R : E →L[ℝ] BoundedHolderSpace (X := X) (F := ℝ) 1) :
    ∃ k : X → E, LipschitzWith ‖R‖₊ k ∧
      (∀ x v, inner ℝ (k x) v = R v x) ∧ (∀ x, ‖k x‖ ≤ ‖R‖) := by
  let B := boundedHolderSpaceToBoundedContinuousFunction (X := X) (F := ℝ) 1 zero_lt_one
  let T := B.comp R
  let k : X → E := fun x => (InnerProductSpace.toDual ℝ E).symm
    ((BoundedContinuousFunction.evalCLM ℝ x).comp T)
  have hrep (x : X) (v : E) : inner ℝ (k x) v = R v x :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨k, ?_, hrep, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    change ‖(InnerProductSpace.toDual ℝ E).symm ((BoundedContinuousFunction.evalCLM ℝ x).comp T) -
      (InnerProductSpace.toDual ℝ E).symm ((BoundedContinuousFunction.evalCLM ℝ y).comp T)‖ ≤ _
    rw [← map_sub, (InnerProductSpace.toDual ℝ E).symm.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖R v x - R v y‖ ≤ ‖R‖ * dist x y * ‖v‖
    have hlip := holderWith_one.mp (boundedHolderSpace_holderWith (R v))
    calc
      ‖R v x - R v y‖ ≤ ‖R v‖ * dist x y := by
        simpa only [dist_eq_norm, coe_nnnorm] using hlip.dist_le_mul x y
      _ ≤ (‖R‖ * ‖v‖) * dist x y :=
        mul_le_mul_of_nonneg_right (R.le_opNorm v) (dist_nonneg)
      _ = ‖R‖ * dist x y * ‖v‖ := by ring
  · intro x
    change ‖(InnerProductSpace.toDual ℝ E).symm
      ((BoundedContinuousFunction.evalCLM ℝ x).comp T)‖ ≤ _
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
    intro v
    exact (norm_boundedHolderSpace_apply_le (R v) x).trans (R.le_opNorm v)
end DifferentialGeometry.Analysis.Schauder
