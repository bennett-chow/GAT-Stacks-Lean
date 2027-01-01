/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiBlocks
import RicciFlow.VolumeDichotomy.SignedNormalRadial

/-! # The actual axial Bianchi row with the centered lower block -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- The top rank-one summand makes no contribution to E:∇n, by differentiated
unit length. The lower block here is the actual tensor defined from E. -/
theorem bianchi_lower_contraction
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (x : M) (hu : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1)
    (U : TangentSpace I x) :
    signedPlaneTensor g ν x ![U,metricCov g (fun y => n y) x U] =
      (b x / 2) * bianchiLowerPlaneTensor g ν n x
        ![U,metricCov g (fun y => n y) x U] +
      bianchiCenteredLowerTensor g ν n w b x
        ![U,metricCov g (fun y => n y) x U] := by
  have hn := orthogonal_unit_derivative g n hu U
  have hn' : g.inner x (n x) (metricCov g (fun y => n y) x U) = 0 :=
    (g.symm x _ _).trans hn
  rw [bianchiCenteredLowerTensor_apply, bianchiLineTensor_apply, hn']
  ring

/-- The first row of `eq:signed-bianchi`, with its exact divergence error.
The only spectral input is the genuine tensor eigenrelation on a germ. -/
theorem signedPlaneTensor_axial_bianchi
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (B : Fin (Module.finrank ℝ E) → SmoothTangentField (I := I) (M := M))
    (hB : ∀ i, B i x = basis i)
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hu : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1)
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      signedPlaneTensor g ν y ![V,n y] = w y * g.inner y V (n y)) :
    mvfderiv I w x (n x) + w x * divergence (metricCov g) (fun y => n y) x =
      (b x / 2) * (∑ i, bianchiLowerPlaneTensor g ν n x
        ![basis i,metricCov g (fun y => n y) x (basis i)]) +
      (∑ i, bianchiCenteredLowerTensor g ν n w b x
        ![basis i,metricCov g (fun y => n y) x (basis i)]) +
      covDiv0SField g (signedPlaneTensor g ν) x ![n x] := by
  have h := bianchi_eigenfield_axial_divergence g (signedPlaneTensor g ν)
    n w x basis B hB ho heigen
  simp_rw [bianchi_lower_contraction g ν n w b x hu] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h]

end RicciFlow.VolumeDichotomy
