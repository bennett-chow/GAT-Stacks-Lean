import RicciFlow.VolumeDichotomy.SignedBandRadialBounds
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Sections

/-! # Radial derivatives from the differential Bianchi identity -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The derivative in the normal direction is a difference of derivatives with a normal
curvature slot. All vectors and all five slots use the ambient Levi-Civita connection. -/
theorem radial_curvature_direction_eq_slot_difference
    (g : SmoothRiemannianMetric I M) (x : M) (v X Y Z U : TangentSpace I x) :
    iterCov g 4 (metricRm04 g) 1 x ![v,X,Y,Z,U] =
      iterCov g 4 (metricRm04 g) 1 x ![Y,Z,U,X,v] -
        iterCov g 4 (metricRm04 g) 1 x ![X,Z,U,Y,v] := by
  let R := iterCov g 4 (metricRm04 g) 1 x
  have hv (a b c d e : TangentSpace I x) : vec5 a b c d e = ![a,b,c,d,e] := by
    funext i
    fin_cases i <;> rfl
  have hb : SecondBianchiAt R := levi_civita_second_bianchi g
  have hsym : NablaRmSymmAt R := levi_civita_covariant_riemann_symmetries g
  have hc := hb v X Y Z U
  have h₁ := hsym.2.2 X Y v Z U
  have h₂ := hsym.2.2 Y v X Z U
  have h₃ := hsym.1 Y Z U v X
  simp only [hv] at hc h₁ h₂ h₃
  change R _ = R _ - R _
  linarith

end RicciFlow.VolumeDichotomy
