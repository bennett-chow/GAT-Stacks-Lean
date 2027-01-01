/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgePointwiseL2Bound
import RicciFlow.Analysis.Heat.Evolving.HodgeSobolevEvaluation
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Actual L² Riesz rows of the constructed Hodge heat propagator.
These rows represent its evaluation on every smooth datum. Smoothness of
the rows, and their assembly into a smooth bundle kernel, are separate. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- Bounded directional evaluation of the constructed Hodge propagator
on its original initial geometric L² completion. -/
def oneFormHeatEvaluationL2 (x : M) (v : TangentSpace I x) :
    TensorL2 0 1 (g s) →L[ℝ] ℝ :=
  (exists_unique_oneFormHeatEvaluationL2 g hst hg hflow x v).choose

/-- On smooth data this functional is the original geometric point value. -/
theorem oneFormHeatEvaluationL2_toL2 (x : M) (v : TangentSpace I x)
    (S : SmoothCcTensor (g s) 0 1) :
    oneFormHeatEvaluationL2 g hst hg hflow x v (SmoothCcTensor.toL2 S) =
      oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) S) x (fun _ => v) :=
  (exists_unique_oneFormHeatEvaluationL2 g hst hg hflow x v).choose_spec.1 S

/-- The unique L² covector row representing terminal directional
evaluation of the actual one-form heat propagator. -/
def oneFormHeatL2Row (x : M) (v : TangentSpace I x) : TensorL2 0 1 (g s) :=
  (InnerProductSpace.toDual ℝ (TensorL2 0 1 (g s))).symm
    (oneFormHeatEvaluationL2 g hst hg hflow x v)

/-- Riesz representation of the propagator on every actual smooth datum. -/
theorem oneFormHeatL2Row_pairing (x : M) (v : TangentSpace I x)
    (T : SmoothCcTensor (g s) 0 1) :
    ⟪oneFormHeatL2Row g hst hg hflow x v, SmoothCcTensor.toL2 T⟫_ℝ =
      oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T) x (fun _ => v) := by
  rw [oneFormHeatL2Row, InnerProductSpace.toDual_symm_apply, oneFormHeatEvaluationL2_toL2]

/-- The row is uniquely determined in the actual L² completion by its
pairings against smooth initial one-forms. -/
theorem oneFormHeatL2Row_unique (x : M) (v : TangentSpace I x)
    (Z : TensorL2 0 1 (g s))
    (hZ : ∀ T : SmoothCcTensor (g s) 0 1,
      ⟪Z, SmoothCcTensor.toL2 T⟫_ℝ =
        oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T) x (fun _ => v)) :
    Z = oneFormHeatL2Row g hst hg hflow x v := by
  apply ext_inner_right ℝ
  intro U
  refine (SmoothCcTensor.denseRange_toL2 (g := g s) (r := 0) (s := 1)).induction_on U ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  · intro T
    rw [hZ T, oneFormHeatL2Row_pairing]

end RicciFlow.Analysis.Heat.Evolving
