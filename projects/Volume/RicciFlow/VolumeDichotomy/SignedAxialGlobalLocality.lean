/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalFlux

/-! # Locality of the invariant axial flux -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] in
theorem axial_metricNabla_congr_of_germ (g : SmoothRiemannianMetric I M)
    {P Q : Tensor0SField (I := I) (M := M) ∞ 2} {x : M}
    (hPQ : ∀ᶠ y in 𝓝 x, P y = Q y) :
    metricNabla0S g P x = metricNabla0S g Q x := by
  ext v
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v 0)
  obtain ⟨U,hU⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v 1)
  obtain ⟨V,hV⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v 2)
  have hv : v = ![X x,U x,V x] := by funext i; fin_cases i <;> simp_all
  rw [hv, metricNabla_twoTensor_moving_frame g P X U V x,
    metricNabla_twoTensor_moving_frame g Q X U V x]
  have hscalar : (fun y => P y ![U y,V y]) =ᶠ[𝓝 x] fun y => Q y ![U y,V y] :=
    hPQ.mono fun y hy => congrArg (fun A => A ![U y,V y]) hy
  rw [mvfderiv_eventuallyEq_congr (X x) hscalar, hPQ.self_of_nhds]

omit [I.Boundaryless] in
theorem axial_covDiv_congr_of_germ (g : SmoothRiemannianMetric I M)
    {P Q : Tensor0SField (I := I) (M := M) ∞ 2} {x : M}
    (hPQ : ∀ᶠ y in 𝓝 x, P y = Q y) :
    covDiv0SField g P x = covDiv0SField g Q x := by
  simp only [covDiv0SField, metricTraceFirstTwoField_apply]
  rw [axial_metricNabla_congr_of_germ g hPQ]

/-- The invariant global flux agrees on every local unit rank-one
representation of its projector. There is no global eigenvector choice. -/
theorem axialInvariantLineFlux_eq_of_local_representation
    (g : SmoothRiemannianMetric I M) (P : Tensor0SField (I := I) (M := M) ∞ 2)
    (n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hP : ∀ᶠ y in 𝓝 x, P y = bianchiLineTensor g n y)
    (hu : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1) :
    axialInvariantLineFlux g P x = axialYanoFlux g n x := by
  obtain ⟨b,hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x
  have hd := axial_covDiv_congr_of_germ g hP
  have he : axialInvariantLineFlux g P x =
      axialInvariantLineFlux g (bianchiLineTensor g n) x := by
    change cotangentSharp g x (covDiv0SField g P x) - (2 : ℝ) •
      cotangentSharp g x ((tensor0SCurry 1 x (P x))
        (cotangentSharp g x (covDiv0SField g P x))) =
      cotangentSharp g x (covDiv0SField g (bianchiLineTensor g n) x) - (2 : ℝ) •
      cotangentSharp g x ((tensor0SCurry 1 x (bianchiLineTensor g n x))
        (cotangentSharp g x (covDiv0SField g (bianchiLineTensor g n) x)))
    rw [hd, hP.self_of_nhds]
  exact he.trans (axialInvariantLineFlux_eq_local_axial_flux g n x b hON hu)

end RicciFlow.VolumeDichotomy
