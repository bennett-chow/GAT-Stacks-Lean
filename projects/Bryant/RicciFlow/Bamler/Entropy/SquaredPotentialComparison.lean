/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityTestLaplacian
import RicciFlow.Bamler.Entropy.PointedScalarSoliton
import RicciFlow.Bamler.Entropy.PointedPerelman

/-! # Exact comparison of a squared-test potential moment and gradient energy

This supplies the spatial identity underlying Bamler III
`eq_nabu_approx_0_order`, with the actual kernel and soliton errors.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The squared-test potential moment differs from twice the gradient
energy by the actual bracket error, scalar-trace error, and test-Laplacian
term. The identity is spatial and needs no Ricci evolution or smallness. -/
theorem integral_sq_kernelPotential_sub_twice_gradient
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) (W : ℝ) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    let ν := conjugateKernelMeasure g K T p s
    let f := kernelPotential g K s T p
    let τ := T - s
    (∫ x, τ⁻¹ * u x ^ 2 * (f x - ((Module.finrank ℝ E : ℝ) / 2 + W)) ∂ν) -
      2 * (∫ x, normGradSqFun (g s) u x ∂ν) =
    ∫ x, τ⁻¹ * u x ^ 2 * (perelmanDifferentialBracket (g s) τ f x - W -
      kernelSolitonTrace g K s T p x) +
      2 * u x * laplacian (LeviCivita (g s)) (g s) u x ∂ν := by
  dsimp only
  let ν := conjugateKernelMeasure g K T p s
  let f := kernelPotential g K s T p
  let c := (Module.finrank ℝ E : ℝ) / 2 + W
  let ρ := fun x => K p T x s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ :=
    (hK.smooth.contMDiff_spatial has hsT hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos : ∀ x, 0 < ρ x := hK.positive s T has hsT hTb p
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨⟨has, hsT⟩, mem_univ x⟩)
  have hchange (χ : M → ℝ) :
      (∫ x, χ x ∂ν) = ∫ x, ρ x * χ x ∂riemannianVolumeMeasure I M (g s) := by
    dsimp only [ν]
    rw [conjugateKernelMeasure_of_lt g K hsT,
      integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
        (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul]
  have hd := integral_density_gradient_sq_eq (g s) (Module.finrank ℝ E)
    (sub_pos.mpr hsT) hρ hpos hu
  dsimp only at hd
  rw [perelmanPotential_eq_kernelPotential hK has hsT hTb p] at hd
  have hD : 2 * (∫ x, normGradSqFun (g s) u x ∂ν) =
      ∫ x, u x ^ 2 * (normGradSqFun (g s) f x - laplacian (LeviCivita (g s)) (g s) f x) -
        2 * u x * laplacian (LeviCivita (g s)) (g s) u x ∂ν := by
    rw [hchange, hchange]
    exact hd
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAi : Integrable (fun x => (T - s)⁻¹ * u x ^ 2 * (f x - c)) ν :=
    hi ((continuous_const.mul (hu.continuous.pow 2)).mul (hf.continuous.sub continuous_const))
  have hBi : Integrable (fun x => u x ^ 2 *
      (normGradSqFun (g s) f x - laplacian (LeviCivita (g s)) (g s) f x) -
        2 * u x * laplacian (LeviCivita (g s)) (g s) u x) ν :=
    hi (((hu.continuous.pow 2).mul ((normGradSqFun_contMDiff (g s) hf).continuous.sub
      (contMDiff_laplacian_leviCivita (g s) hf).continuous)).sub
      ((continuous_const.mul hu.continuous).mul
        (contMDiff_laplacian_leviCivita (g s) hu).continuous))
  rw [hD, ← integral_sub hAi hBi]
  apply integral_congr_ae
  filter_upwards with x
  unfold perelmanDifferentialBracket kernelSolitonTrace
  dsimp only [c, f]
  field_simp [(sub_pos.mpr hsT).ne']
  ring

end RicciFlow.Bamler.Entropy
