/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.PositiveSmoothFunctions
import RicciFlow.Geometry.Manifold.SmoothTensorWeights

/-!
# Positive smooth tensor weights as continuous linear equivalences

The inverse of actual weighting by a positive smooth function is actual
weighting by its smooth reciprocal. The existing tensor carrier is unchanged.
-/

noncomputable section
open Filter Topology
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace SmoothTensorTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Positive smooth weighting is an actual tensor equivalence, inverted by reciprocal weighting. -/
def positiveWeightContinuousLinearEquiv (w : PositiveSmoothFunctions E M) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) ≃L[ℝ]
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) where
  toFun := weight w.val
  invFun := weight (PositiveSmoothFunctions.inv w).val
  map_add' := weight_add_tensor w.val
  map_smul' := weight_smul w.val
  left_inv A := by
    rw [← weight_mul, PositiveSmoothFunctions.inv_mul, weight_one]
  right_inv A := by
    rw [← weight_mul, PositiveSmoothFunctions.mul_inv, weight_one]
  continuous_toFun := (weightCLM w.val).continuous
  continuous_invFun := (weightCLM (PositiveSmoothFunctions.inv w).val).continuous

/-- The forward tensor equivalence is actual weighting by the supplied positive function. -/
@[simp]
theorem positiveWeightContinuousLinearEquiv_apply (w : PositiveSmoothFunctions E M)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    positiveWeightContinuousLinearEquiv w A = weight w.val A := rfl

/-- The inverse tensor equivalence is actual reciprocal weighting. -/
@[simp]
theorem positiveWeightContinuousLinearEquiv_symm_apply (w : PositiveSmoothFunctions E M)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    (positiveWeightContinuousLinearEquiv w).symm A =
      weight (PositiveSmoothFunctions.inv w).val A := rfl

/-- Positive functions and tensors can vary jointly in the forward equivalence. -/
theorem continuous_positiveWeight :
    Continuous (fun q : PositiveSmoothFunctions E M ×
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) =>
      positiveWeightContinuousLinearEquiv q.1 q.2) :=
  continuous_weight_of_continuous (continuous_subtype_val.comp continuous_fst) continuous_snd

/-- Reciprocal weights and tensors also vary jointly in the inverse equivalence. -/
theorem continuous_positiveWeight_symm :
    Continuous (fun q : PositiveSmoothFunctions E M ×
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) =>
      (positiveWeightContinuousLinearEquiv q.1).symm q.2) :=
  continuous_weight_of_continuous
    (continuous_subtype_val.comp (PositiveSmoothFunctions.continuous_inv.comp continuous_fst))
    continuous_snd

/-- Fixed positive weighting preserves and detects arbitrary parameter continuity. -/
theorem continuous_positiveWeight_iff (w : PositiveSmoothFunctions E M)
    {P : Type*} [TopologicalSpace P]
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Continuous (fun p => weight w.val (A p)) ↔ Continuous A :=
  (positiveWeightContinuousLinearEquiv w).toHomeomorph.comp_continuous_iff

/-- Fixed positive weighting preserves and detects convergence along every filter. -/
theorem tendsto_positiveWeight_iff (w : PositiveSmoothFunctions E M)
    {P : Type*} (l : Filter P)
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (B : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    Tendsto (fun p => weight w.val (A p)) l (𝓝 (weight w.val B)) ↔
      Tendsto A l (𝓝 B) := by
  constructor
  · intro h
    have hi := ((positiveWeightContinuousLinearEquiv w).symm.continuous.tendsto
      (weight w.val B)).comp h
    change Tendsto (fun p => (positiveWeightContinuousLinearEquiv w).symm
      (positiveWeightContinuousLinearEquiv w (A p))) l
      (𝓝 ((positiveWeightContinuousLinearEquiv w).symm
        (positiveWeightContinuousLinearEquiv w B))) at hi
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hi
  · exact fun h => ((weightCLM w.val).continuous.tendsto B).comp h

end SmoothTensorTopology
