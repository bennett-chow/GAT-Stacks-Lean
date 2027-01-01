/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPlaneTensorConstruction
import DifferentialGeometry.Geometry.Curvature.Algebraic.Tensor

/-! # Symmetry of the genuine signed-plane covariant tensor -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Symmetry holds for the actual zero-extension formula even away from unit
normal fields; no moving-frame derivative enters this tensor identity. -/
theorem signedPlaneTensor_symmetric
    (g : SmoothRiemannianMetric I M) (ν : SmoothTangentField (I := I) (M := M))
    (x : M) (U V : TangentSpace I x) :
    signedPlaneTensor g ν x ![U,V] = signedPlaneTensor g ν x ![V,U] := by
  have hA := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hR (P Q : TangentSpace I x) :
      metricRm04 g x ![ν x,P,Q,ν x] = metricRm04 g x ![ν x,Q,P,ν x] := by
    have hp := hA.pair_swap (ν x) P Q (ν x)
    have hf := hA.anti_first Q (ν x) (ν x) P
    have hl := hA.anti_last (ν x) Q (ν x) P
    have he (A B C D : TangentSpace I x) :
        tensor04StandardAt (metricRm04At g x) A B C D = metricRm04 g x ![A,B,C,D] := by
      change metricRm04At g x (vec4 A B C D) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [he,he] at hp hf hl
    linarith only [hp,hf,hl]
  rw [signedPlaneTensor_apply,signedPlaneTensor_apply]
  rw [g.symm x (U - (g.inner x U (ν x)) • ν x)
      (V - (g.inner x V (ν x)) • ν x),hR]
  rw [ricciTensor_symm g x (U - (g.inner x U (ν x)) • ν x)
    (V - (g.inner x V (ν x)) • ν x)]

end RicciFlow.VolumeDichotomy
