/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalRay
import RicciFlow.VolumeDichotomy.SignedAxialUnitYano

/-! # The invariant density has the genuine nonsymmetric B₀ square -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- In every local unit representation, the global invariant density is
exactly the signed-ray expression with B₀(Y)=∇_Y n on n-perp. No symmetry of
that derivative is assumed. -/
theorem axialGlobalRayDensity_eq_local_B0
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (X n : SmoothTangentField (I := I) (M := M)) (r b ψ : M → ℝ) (T : ℝ) (x : M)
    {d : ℕ} (e : Module.Basis (Fin (d + 1)) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (he : e 0 = n x)
    (hu : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1)
    (hX : (fun y => X y) =ᶠ[𝓝 x] fun y => axialYanoFlux g n y)
    (hr : r x = ricciTensor g x (n x) (n x)) :
    axialGlobalRayDensity g f X r b ψ T x =
      (ψ x * (b x +
        Matrix.trace ((axialDerivativeMatrix g n x (fun i => e i)).submatrix Fin.succ Fin.succ *
          (axialDerivativeMatrix g n x (fun i => e i)).submatrix Fin.succ Fin.succ) -
        (axialDivergence g n x)^2) +
        g.inner x (gradFun g ψ x) (axialYanoFlux g n x)) *
          gaussianWeight (f : M → ℝ) T x := by
  have hdim : Module.finrank ℝ E = d + 1 := by
    change Module.finrank ℝ (TangentSpace I x) = d + 1
    simpa using Module.finrank_eq_card_basis e
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  rw [axialGlobalRayDensity_eq_local g f X n r b ψ T x hX hr]
  have hy := axial_yano_identity g n x
  have hb := unit_axial_yano_identity g n x e hON he hu
  have ht : LinearMap.trace ℝ (TangentSpace I x)
      ((metricCov g (fun y => n y) x).toLinearMap *
        (metricCov g (fun y => n y) x).toLinearMap) =
      Matrix.trace ((axialDerivativeMatrix g n x (fun i => e i)).submatrix Fin.succ Fin.succ *
        (axialDerivativeMatrix g n x (fun i => e i)).submatrix Fin.succ Fin.succ) := by
    linarith only [hy,hb]
  unfold axialRayDensity
  rw [ht]

end RicciFlow.VolumeDichotomy
