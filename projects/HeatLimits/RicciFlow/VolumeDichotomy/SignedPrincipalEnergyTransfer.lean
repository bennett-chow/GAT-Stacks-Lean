/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalEnergyGerm
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasEigenline
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasPrincipal
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLocality

/-! # First derivative energies are independent of the oriented local representative -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

omit [T2Space M] in
/-- A locally constant reversal of the unit field preserves each physical derivative square. -/
theorem signed_principal_covariant_energy_congr
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (n v : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M)) (x : M)
    (hs : ((fun y => v y) =ᶠ[𝓝 x] fun y => n y) ∨
      ((fun y => v y) =ᶠ[𝓝 x] fun y => -n y)) (V : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (metricCov g (fun y => v y) x V) (metricCov g (fun y => v y) x V) =
      g.inner x (metricCov g (fun y => n y) x V) (metricCov g (fun y => n y) x V) := by
  rcases hs with he | he
  · have hd := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      v.mdifferentiableAt n.mdifferentiableAt univ_mem he
    rw [congrArg (fun L => L V) hd]
  · have hneg : (fun y => (-n) y) = (-1 : ℝ) • (fun y => n y) := by
      funext y
      change -(n y) = (-1 : ℝ) • n y
      rw [neg_one_smul]
    have hd := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      v.mdifferentiableAt (-n).mdifferentiableAt univ_mem (show
        (fun y => v y) =ᶠ[𝓝 x] fun y => (-n) y from he)
    have hn := (metricCov g).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
      (σ := fun y => n y) (x := x) n.mdifferentiableAt
    change metricCov g (fun y => v y) x = metricCov g (fun y => (-n) y) x at hd
    rw [hneg,hn,neg_one_smul] at hd
    rw [congrArg (fun L => L V) hd]
    simp only [_root_.neg_apply,map_neg,neg_neg]

end RicciFlow.VolumeDichotomy
