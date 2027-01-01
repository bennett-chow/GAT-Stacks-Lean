/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialRayEstimate

/-! # The actual compact signed-ray estimate on one spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pointwise principal-coordinate data for the actual curvature on a patch.
The lower trace b is tied to the actual matrix, and the errors are genuine
normal curvature and original-metric curvature norms. -/
def AxialPrincipalErrorDataAt (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν n : SmoothTangentField (I := I) (M := M)) (b : M → ℝ) (C R : ℝ) (x : M) : Prop :=
  ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ),
    (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧ e 0 = ν x ∧ e 1 = n x ∧
    pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) = Matrix.diagonal μ ∧
    b x = μ 1 + μ 2 ∧
    |metricRm04 g x ![ν x, n x, n x, ν x]| ≤ C * signedBandError (f x) ∧
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R

/-- The actual compact Gaussian signed-ray bound on one principal patch.
All geometric data refer to the same n and ν, and the test may have either sign. -/
theorem integral_axialRayDensity_abs_le_on_patch
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (ν n : SmoothTangentField (I := I) (M := M)) (b ψ : C^∞⟮I, M; ℝ⟯)
    {U : Set M} (hU : IsOpen U) (hψ : HasCompactSupport (ψ : M → ℝ))
    (hsupp : Function.support (ψ : M → ℝ) ⊆ U)
    (hν : ∀ x ∈ U, ν x = potentialUnitNormal g f x)
    (hh : ∀ x ∈ U, g.inner x (n x) (ν x) = 0)
    (hp : ∀ x ∈ U, 0 < normGradSqFun g f x)
    {C R T : ℝ} (hT : 0 < T)
    (hdata : ∀ x ∈ U, AxialPrincipalErrorDataAt g f ν n b C R x) :
    |∫ x, axialRayDensity g f n b ψ T x ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
        gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let B := fun x => |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
    gaussianWeight (f : M → ℝ) T x
  have hE : Continuous (fun x => signedBandError (f x)) := by
    have hfpos x : 0 < 1 + f x := by
      have := normalizedGradientRicciSoliton_potential_nonneg hn x
      linarith
    exact (Real.continuous_sqrt.comp (continuous_const.add f.contMDiff.continuous)).inv₀
      (fun x => (Real.sqrt_pos.mpr (hfpos x)).ne')
  have hBcont : Continuous B :=
    (ψ.contMDiff.continuous.abs.mul
      ((continuous_const.mul hE).add continuous_const)).mul
        (gaussianSmoothWeight f T).contMDiff.continuous
  have hBsupport : HasCompactSupport B := by
    apply HasCompactSupport.of_support_subset_isCompact hψ
    intro x hx
    by_contra hnot
    have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    simp [B, hz]
  have hBi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hBcont hBsupport
  apply integral_axialRayDensity_abs_le g f b ψ n T hψ B hBi
  intro x
  by_cases hx : ψ x = 0
  · simp [axialRayError, B, hx]
  have hxU := hsupp hx
  obtain ⟨e, μ, hON, heν, hen, hd, hb, hs, hr⟩ := hdata x hxU
  exact axialRayError_abs_le_of_principal_patch hn hdim ν n x (hp x hxU)
    (Filter.eventually_of_mem (hU.mem_nhds hxU) hν)
    (Filter.eventually_of_mem (hU.mem_nhds hxU) hh)
    e hON heν hen μ hd b ψ hb hT hs hr

end RicciFlow.VolumeDichotomy
