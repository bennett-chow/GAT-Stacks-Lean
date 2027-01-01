/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelMass
import RicciFlow.Analysis.Integration.Measure.NonnegativeFatouBound

/-! # Both mass bounds and integrability of the actual scalar kernel limit -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pointwise convergence of the retained original kernels gives an actual
measurable, nonnegative, integrable earlier slice with mass at most one. Fatou is
applied on the fixed original manifold; the cap kernels need not be monotone. -/
theorem kernel_limit_earlier_integrable_mass_le_one
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M)
    (v : M → ℝ)
    (hv : ∀ y, Tendsto (fun i => (A i).pullbackKernel x t y s) atTop (𝓝 (v y))) :
    Measurable v ∧ (∀ y, 0 ≤ v y) ∧
      Integrable v (riemannianVolumeMeasure I M (g s)) ∧
      (∫ y, v y ∂riemannianVolumeMeasure I M (g s)) ≤ 1 := by
  apply RicciFlow.Analysis.Integration.Measure.nonnegative_limit_integrable_of_mass_bound
    (riemannianVolumeMeasure I M (g s))
    (fun i y => (A i).pullbackKernel x t y s) v zero_le_one
    (fun i => (A i).measurable_pullbackKernel_earlier has hst htb x)
    (fun i y => (A i).pullbackKernel_nonneg has hst htb x y)
    (fun i => by simpa only [ENNReal.ofReal_one] using
      (A i).lintegral_pullbackKernel_earlier_le_one has hst htb x) hv

/-- The later slice of the same pointwise limit is measurable and integrable
with the original volume-rate exponential bound, including both time endpoints. -/
theorem kernel_limit_later_integrable_mass_le_exp
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M)
    (v : M → ℝ)
    (hv : ∀ x, Tendsto (fun i => (A i).pullbackKernel x t y s) atTop (𝓝 (v x))) :
    Measurable v ∧ (∀ x, 0 ≤ v x) ∧
      Integrable v (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, v x ∂riemannianVolumeMeasure I M (g t)) ≤ Real.exp (C * (t - s)) := by
  exact RicciFlow.Analysis.Integration.Measure.nonnegative_limit_integrable_of_mass_bound
    (riemannianVolumeMeasure I M (g t))
    (fun i x => (A i).pullbackKernel x t y s) v (Real.exp_pos _).le
    (fun i => (A i).measurable_pullbackKernel_later has hst htb y)
    (fun i x => (A i).pullbackKernel_nonneg has hst htb x y)
    (fun i => (A i).lintegral_pullbackKernel_later_le_exp has hst htb y) hv

end RicciFlow.Analysis.Heat.Evolving
