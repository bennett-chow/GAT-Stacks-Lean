/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ConjugateExpectation

/-! # Green identity for the actual conjugate-kernel potential

A signed smooth test has kernel-mean Laplacian equal to its gradient pairing
with the actual logarithmic kernel potential. This is the integration step
in Bamler III `eq_nabyi_nabq_naby`, before quantitative estimates.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact kernel Green identity for every signed smooth test, including
the earliest slab face. No Ricci equation or geometric smallness is assumed. -/
theorem integral_laplacian_eq_integral_gradient_kernelPotential
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    (∫ x, laplacian (LeviCivita (g s)) (g s) ψ x ∂conjugateKernelMeasure g K T p s) =
      ∫ x, (g s).inner x (gradientFun (g s) (kernelPotential g K s T p) x)
        (gradientFun (g s) ψ x) ∂conjugateKernelMeasure g K T p s := by
  let ρ := fun x => K p T x s
  let f := kernelPotential g K s T p
  let μ := riemannianVolumeMeasure I M (g s)
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ :=
    (hK.smooth.contMDiff_spatial has hsT hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos : ∀ x, 0 < ρ x := hK.positive s T has hsT hTb p
  have hd : perelmanDensity (Module.finrank ℝ E) (T - s) f = ρ := by
    have hh := density_potential (Module.finrank ℝ E) ρ (sub_pos.mpr hsT) hpos
    rw [perelmanPotential_eq_kernelPotential hK has hsT hTb p] at hh
    exact hh
  have hgrad (x : M) : gradientFun (g s) ρ x = -ρ x • gradientFun (g s) f x := by
    simpa only [hd] using density_grad (g s) (Module.finrank ℝ E) (T - s) f x
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    (g s) hρ hψ (HasCompactSupport.of_compactSpace _)
  change (∫ x, (g s).inner x (gradientFun (g s) ρ x) (gradientFun (g s) ψ x) ∂μ) =
    -(∫ x, ρ x * ΔG (g s) ⟨ψ, hψ⟩ x ∂μ) at hgreen
  have he (x : M) : (g s).inner x (gradientFun (g s) ρ x) (gradientFun (g s) ψ x) =
      -(ρ x * (g s).inner x (gradientFun (g s) f x) (gradientFun (g s) ψ x)) := by
    rw [hgrad]
    simp only [map_smul, smul_apply, smul_eq_mul, neg_mul]
  simp_rw [he] at hgreen
  rw [integral_neg] at hgreen
  have hchange (χ : M → ℝ) :
      (∫ x, χ x ∂conjugateKernelMeasure g K T p s) = ∫ x, ρ x * χ x ∂μ := by
    rw [conjugateKernelMeasure_of_lt g K hsT,
      integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
        (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul]
  rw [hchange, hchange]
  simpa only [laplacian_levi_eq (g s) hψ] using neg_injective hgreen.symm

end RicciFlow.Bamler.Entropy
