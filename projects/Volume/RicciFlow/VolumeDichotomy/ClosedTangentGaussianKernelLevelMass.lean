/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianLevelMass
import RicciFlow.Bamler.Kernel.NashColumnL2

/-! # Actual kernel-column superlevel mass from the pointed entropy -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The superlevel set of the actual earlier kernel column has a quadratic
entropy-normalized probability lower bound. The intermediate endpoint r=t is
included. No pointwise Gaussian premise is used. -/
theorem actual_kernel_column_superlevel_mass
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
      (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
    (K x t w s) ^ 2 ≤ 4 *
      (B ^ 2 * Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
        4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin))) *
      (conjugateKernelMeasure S.family.metric K t x r).real
        {y | K x t w s / 2 ≤ K y r w s} := by
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt htb x
  have hc : Continuous (fun y => K y r w s) :=
    (hK.smooth.contMDiff_spatial has hsr (hrt.trans htb)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun y => K y r w s) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun y => (K y r w s) ^ 2) ν :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : K x t w s = ∫ y, K y r w s ∂ν := by
    rcases hrt.eq_or_lt with he | hrt
    · subst r
      simp only [ν, conjugateKernelMeasure_self, integral_dirac]
    · rw [← hK.kernelEvolution_eq_integral (has.trans hsr.le) hrt.le htb x]
      simpa only [kernelEvolution, ite_eq_right hrt.ne'] using
        hK.composition s r t has hsr hrt htb x w
  exact sq_mean_le_four_second_moment_mul_superlevel_mass hi hi₂
    (fun y => (hK.positive s r has hsr (hrt.trans htb) y w).le)
    (hK.positive s t has (hsr.trans_le hrt) htb x w).le hm.le
    (integral_kernel_sq_le_entropy_normalized S hS hK hg hflow hcarrier
      has hsr hrt htb hn Rmin hR x w)
    (isClosed_le continuous_const hc).measurableSet

end RicciFlow.VolumeDichotomy
