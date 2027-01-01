/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ConjugateExpectation
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity

/-! # Removing the spatial derivative of the actual closed-row scalar defect

This is the slice integration by parts in Bamler III v2,
`eq_nab_square_split`. The actual conjugate measure and its logarithmic
potential remain fixed. Compactness supplies integrability, including at the
earliest source face; no smallness of the gradient of the defect is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The signed scalar source has an exact weighted Green identity against
every actual smooth closed-row test. Both displayed terms are integrable
without an independent integrability, mass, or scalar bound premise. -/
theorem closedTangent_source_defect_weighted_green
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) (e u : M → ℝ) (he : ContMDiff I 𝓘(ℝ) ∞ e)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    let ν := conjugateKernelMeasure g K T p s
    let f := kernelPotential g K s T p
    let P (x : M) := (g s).inner x (gradientFun (g s) e x) (gradientFun (g s) u x)
    let B (x : M) := e x*((g s).inner x (gradientFun (g s) f x)
      (gradientFun (g s) u x)-sliceLaplacian g s u x)
    Integrable P ν ∧ Integrable B ν ∧ (∫ x, P x ∂ν) = ∫ x, B x ∂ν := by
  intro ν f P B
  let ρ (x : M) := K p T x s
  let μ := riemannianVolumeMeasure I M (g s)
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ :=
    (hK.smooth.contMDiff_spatial has hsT hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).comp_contMDiff
      (f := fun x : M => (s,x)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨has,hsT⟩,mem_univ _⟩)
  have hpos : ∀ x, 0 < ρ x := hK.positive s T has hsT hTb p
  have hd : perelmanDensity (Module.finrank ℝ E) (T-s) f = ρ := by
    have hh := density_potential (Module.finrank ℝ E) ρ (sub_pos.mpr hsT) hpos
    rw [perelmanPotential_eq_kernelPotential hK has hsT hTb p] at hh
    exact hh
  have hgrad (x : M) : gradientFun (g s) ρ x = -ρ x • gradientFun (g s) f x := by
    simpa only [hd] using density_grad (g s) (Module.finrank ℝ E) (T-s) f x
  have hP : Continuous P := WithBoundary.continuous_g_inner_gradFun_gradFun (g s) he hu
  have hpair : Continuous (fun x => (g s).inner x (gradientFun (g s) f x)
      (gradientFun (g s) u x)) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun (g s) hf hu
  have hLap : Continuous (sliceLaplacian g s u) :=
    (contMDiff_laplacian_leviCivita (g s) hu).continuous
  have hB : Continuous B := he.continuous.mul (hpair.sub hLap)
  have hPi : Integrable P ν := hP.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hBi : Integrable B ν := hB.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hPi,hBi,?_⟩
  have hchange (χ : M → ℝ) : (∫ x, χ x ∂ν) = ∫ x, ρ x*χ x ∂μ := by
    change (∫ x, χ x ∂conjugateKernelMeasure g K T p s) = _
    rw [conjugateKernelMeasure_of_lt g K hsT p,
      integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
        (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hpos x).le,smul_eq_mul]
  let A (x : M) := ρ x*e x*(g s).inner x (gradientFun (g s) f x)
    (gradientFun (g s) u x)
  let D (x : M) := ρ x*e x*sliceLaplacian g s u x
  have hAi : Integrable A μ :=
    ((hρ.continuous.mul he.continuous).mul hpair).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDi : Integrable D μ :=
    ((hρ.continuous.mul he.continuous).mul hLap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRPi : Integrable (fun x => ρ x*P x) μ :=
    (hρ.continuous.mul hP).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have green := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian (g s)
    (hρ.mul he) hu (HasCompactSupport.of_compactSpace _)
  change (∫ x, (g s).inner x (gradientFun (g s) (fun y => ρ y*e y) x)
    (gradientFun (g s) u x) ∂μ) =
      -(∫ x, (ρ x*e x)*ΔG (g s) ⟨u,hu⟩ x ∂μ) at green
  simp only [← laplacian_levi_eq (g s) hu] at green
  have point (x : M) : (g s).inner x (gradientFun (g s) (fun y => ρ y*e y) x)
      (gradientFun (g s) u x) = ρ x*P x-A x := by
    rw [gradientFun_mul (g s) (hρ.mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp)),hgrad]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
    dsimp only [P,A]
    ring
  simp_rw [point] at green
  rw [integral_sub hRPi hAi] at green
  rw [hchange,hchange]
  have hBint : (∫ x, ρ x*B x ∂μ) = (∫ x, A x ∂μ)-(∫ x, D x ∂μ) := by
    rw [← integral_sub hAi hDi]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [B,A,D]
    ring
  rw [hBint]
  change (∫ x, ρ x*P x ∂μ)-(∫ x, A x ∂μ) = -(∫ x, D x ∂μ) at green
  linarith only [green]

end RicciFlow.VolumeDichotomy
