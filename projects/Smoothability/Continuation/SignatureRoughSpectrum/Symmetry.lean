import Continuation.SignatureHodgeRoughDomain.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Symmetry of the original full-tensor variational rough resolvent. -/
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [CompactSpace M]

private lemma inner_tensorResolventL2_eq_inner_tensorResolvent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f h : TensorL2 r s g) :
    ⟪tensorResolventL2 (I := I) (M := M) g r s f, h⟫_ℝ =
      ⟪tensorResolvent (I := I) (M := M) g r s f,
        tensorResolvent (I := I) (M := M) g r s h⟫_ℝ := by
  rw [tensorResolventL2_apply]
  have hvar := tensorResolvent_inner_eq_lpFunctional (I := I) (M := M) g r s h
    (tensorResolvent (I := I) (M := M) g r s f)
  rw [← hvar]
  exact real_inner_comm _ _

theorem tensorResolventL2_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f h : TensorL2 r s g) :
    ⟪tensorResolventL2 (I := I) (M := M) g r s f, h⟫_ℝ =
      ⟪f, tensorResolventL2 (I := I) (M := M) g r s h⟫_ℝ := by
  rw [inner_tensorResolventL2_eq_inner_tensorResolvent (I := I) (M := M) g r s f h]
  rw [show ⟪f, tensorResolventL2 (I := I) (M := M) g r s h⟫_ℝ =
      ⟪tensorResolventL2 (I := I) (M := M) g r s h, f⟫_ℝ from real_inner_comm _ _]
  rw [inner_tensorResolventL2_eq_inner_tensorResolvent (I := I) (M := M) g r s h f]
  exact real_inner_comm _ _

theorem tensorResolventL2_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    IsSelfAdjoint (tensorResolventL2 (I := I) (M := M) g r s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  exact tensorResolventL2_symm (I := I) (M := M) g r s f h

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
