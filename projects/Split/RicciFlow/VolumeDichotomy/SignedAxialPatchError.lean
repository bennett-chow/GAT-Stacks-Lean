/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialRayDensity
import RicciFlow.VolumeDichotomy.SignedAxialPotentialBound

/-! # Actual pointwise signed-ray error on a principal spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The exact signed-ray error is controlled by the original normal curvature
slot and the actual soliton acceleration, for the same local axial field. -/
theorem axialRayError_abs_le_of_principal_patch
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hν : (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f)
    (hh : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hν0 : e 0 = ν x) (hn1 : e 1 = n x) (μ : Fin 3 → ℝ)
    (hdiag : pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) = Matrix.diagonal μ)
    (b ψ : M → ℝ) (hb : b x = μ 1 + μ 2) {C R T : ℝ} (hT : 0 < T)
    (hslot : |metricRm04 g x ![ν x, n x, n x, ν x]| ≤ C * signedBandError (f x))
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R) :
    |axialRayError g f n b ψ T x| ≤
      |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) * gaussianWeight (f : M → ℝ) T x := by
  have hu : g.inner x (n x) (n x) = 1 := by rw [← hn1, hON]; simp
  have hr : |b x - ricciTensor g x (n x) (n x)| ≤ C * signedBandError (f x) := by
    rw [hb, ← hn1, abs_sub_comm, axial_ricci_lower_trace_error g x e hON μ hdiag]
    simpa only [hν0, hn1] using hslot
  have hq := axial_acceleration_potential_abs_le_curvature hn hdim ν n x hp hν hh hu hRm
  have hz : g.inner x (gradFun g f x) (n x) = 0 := by
    rw [g.symm]
    exact (axial_potential_tangency_of_normal_germ g f ν n x hp hν hh).self_of_nhds
  have hflux : g.inner x (gradFun g f x) (axialYanoFlux g n x) =
      g.inner x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x) := by
    change g.inner x (gradFun g f x)
      (projectedEvolutionFieldDerivative g n n x - axialDivergence g n x • n x) = _
    simp only [map_sub, map_smul, smul_eq_mul, hz, mul_zero, sub_zero]
  have herr : |b x - ricciTensor g x (n x) (n x) +
      T⁻¹ * g.inner x (gradFun g f x) (axialYanoFlux g n x)| ≤
      C * signedBandError (f x) + T⁻¹*(4*R+1/2) := by
    rw [hflux]
    calc
      _ ≤ |b x - ricciTensor g x (n x) (n x)| +
          |T⁻¹ * g.inner x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x)| :=
        abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le)]
        exact add_le_add hr (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hT.le))
  have hw : 0 ≤ gaussianWeight (f : M → ℝ) T x := (Real.exp_pos _).le
  unfold axialRayError
  rw [abs_mul, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr (abs_nonneg _)) hw

end RicciFlow.VolumeDichotomy
