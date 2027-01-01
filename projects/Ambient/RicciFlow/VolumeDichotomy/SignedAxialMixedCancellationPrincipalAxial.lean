/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationAxial
import RicciFlow.VolumeDichotomy.SignedBianchiSpectral
import RicciFlow.VolumeDichotomy.SignedNormalFrame

/-! # The true axial top derivative from actual principal germs -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Actual principal-frame witnesses yield the full ambient eigen-covector
germ. No smoothly selected lower basis or supplied spectral tensor equation is needed. -/
theorem axial_mixed_eigen_covector_of_principal_germ
    (g : SmoothRiemannianMetric I M) (ν n : SmoothTangentField (I := I) (M := M))
    (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hprincipal : ∀ᶠ y in 𝓝 x, ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I y))
      (μ : Fin 3 → ℝ),
      (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
      e 0 = ν y ∧ e 1 = n y ∧
      pointwiseHorizontalHodgeMatrix g y (fun j => e j.succ) = Matrix.diagonal μ ∧ w y = μ 0) :
    ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      signedPlaneTensor g ν y ![V, n y] = w y*g.inner y V (n y) := by
  filter_upwards [hprincipal] with y hy
  obtain ⟨e, μ, ho, hν, hn, hd, hw⟩ := hy
  have hs : (∑ j : Fin 3, (if j = 0 then (1 : ℝ) else 0) • e j.succ) = n y := by
    simp [hn]
  have he : pointwiseHorizontalHodgeMatrix g y (fun j => e j.succ) *ᵥ
      (fun j => if j = 0 then (1 : ℝ) else 0) = w y • (fun j => if j = 0 then 1 else 0) := by
    rw [hd, hw]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  intro V
  have h := signedPlaneTensor_eigen_covector_of_principal_coefficients g ν y e ho hν
    (fun j => if j = 0 then 1 else 0) (w y) he V
  simpa only [hs] using h

/-- The axial derivative bound uses exactly the physical X from signed-core's
signed differentiation frame. Only actual principal-germ geometry is supplied. -/
theorem axial_mixed_principal_top_axial_derivative_bound
    (g : SmoothRiemannianMetric I M) (ν n : SmoothTangentField (I := I) (M := M))
    (w : C^∞⟮I, M; ℝ⟯) (x : M) (hdim : Module.finrank ℝ E = 4)
    (hprincipal : ∀ᶠ y in 𝓝 x, ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I y))
      (μ : Fin 3 → ℝ),
      (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
      e 0 = ν y ∧ e 1 = n y ∧
      pointwiseHorizontalHodgeMatrix g y (fun j => e j.succ) = Matrix.diagonal μ ∧ w y = μ 0) :
    let e := signedDifferentiationFrame g hdim x
    let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
      (metricCov g (fun y => n y) x (e i x)))
    |mvfderiv I w x (n x)| ≤ |w x| *|axialDivergence g n x| +
      4*Real.sqrt (normSq0S g x 2 (signedPlaneTensor g ν x))*X +
        |covDiv0SField g (signedPlaneTensor g ν) x ![n x]| := by
  intro e X
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let B := fun i => (⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩ :
    SmoothTangentField (I := I) (M := M))
  have ho (i j) : g.inner x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x j) =
      if i=j then 1 else 0 := by
    simpa only [smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  have h := axial_mixed_top_axial_derivative_bound g (signedPlaneTensor g ν) n w x hdim
    (smoothOrthoFrameBasis g x) B (fun i => by
      simp only [B, ContMDiffSection.coeFn_mk,smoothOrthoFrameBasis_apply]) ho
      (axial_mixed_eigen_covector_of_principal_germ g ν n w x hprincipal)
  have hsum : (∑ i : Fin (Module.finrank ℝ E), g.inner x
      (metricCov g (fun y => n y) x (smoothOrthoFrameBasis g x i))
      (metricCov g (fun y => n y) x (smoothOrthoFrameBasis g x i))) =
      ∑ i : Fin 4, g.inner x (metricCov g (fun y => n y) x (e i x))
        (metricCov g (fun y => n y) x (e i x)) := by
    symm
    simpa only [e, signedDifferentiationFrame, ContMDiffSection.coeFn_mk,
      smoothOrthoFrameBasis_apply] using
      (Equiv.sum_comp (finCongr hdim.symm) (fun i => g.inner x
        (metricCov g (fun y => n y) x (smoothOrthoFrame g x i x))
        (metricCov g (fun y => n y) x (smoothOrthoFrame g x i x))))
  simpa only [hsum] using h

end RicciFlow.VolumeDichotomy
