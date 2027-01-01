/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashLocal
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionInitialEstimate
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Actual transition-probability tails at a regular cutoff

The closed forward heat equation pays only the original cutoff Laplacian.
This concerns the transition law based at the prescribed later pole, not
the distinguished law of a different terminal pole.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Manifold
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- A cutoff expectation bounds the probability outside its support core. -/
theorem probability_tail_le_one_sub_cutoff
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {φ : X → ℝ} (hi : Integrable φ μ) (hle : ∀ x, φ x ≤ 1)
    {B : Set X} (hB : MeasurableSet B) (hzero : ∀ x ∉ B, φ x = 0) :
    μ.real Bᶜ ≤ 1 - ∫ x, φ x ∂μ := by
  have hone : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const _
  calc
    μ.real Bᶜ = ∫ x, Bᶜ.indicator (fun _ => (1 : ℝ)) x ∂μ :=
      (integral_indicator_one hB.compl).symm
    _ ≤ ∫ x, (1 - φ x) ∂μ := by
      apply integral_mono_ae (hone.indicator hB.compl) (hone.sub hi)
      apply Eventually.of_forall
      intro x
      change (Bᶜ).indicator (fun _ => (1 : ℝ)) x ≤ 1 - φ x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_notMem (show x ∉ Bᶜ from fun h => h hx)]
        exact sub_nonneg.mpr (hle x)
      · rw [Set.indicator_of_mem (show x ∈ Bᶜ from hx), hzero x hx]
        norm_num
    _ = 1 - ∫ x, φ x ∂μ := by rw [integral_sub hone hi]; simp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine C2 cutoff with bounded all-band Laplacian gives a linear
small-age tail bound for the same original pointed transition law. -/
theorem original_kernel_tail_le_laplacian_mul_age
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t D : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ)
    (hΔ : ∀ r ∈ Ioo s t, ∀ x, |sliceLaplacian g r φ x| ≤ D)
    (hle : ∀ x, φ x ≤ 1) (p : M) (hp : φ p = 1)
    {B : Set M} (hB : MeasurableSet B) (hzero : ∀ x ∉ B, φ x = 0) :
    (conjugateKernelMeasure g K t p s).real Bᶜ ≤ D * (t - s) := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb p
  have hi : Integrable φ (conjugateKernelMeasure g K t p s) :=
    hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have htail := probability_tail_le_one_sub_cutoff hi hle hB hzero
  have hu : IsHeatSolution g s t φ (kernelEvolution g K s φ) :=
    (hK.solvesContinuousData s ⟨has, hst.trans_le htb⟩ φ hφ.continuous).restrict_terminal htb
  have herror := hu.abs_sub_initial_le hφ D hΔ t ⟨hst.le, le_rfl⟩ p
  rw [hK.kernelEvolution_eq_integral has hst.le htb p φ, hp] at herror
  linarith [(abs_le.mp herror).1]

/-- The parabolic-radius scaling gives a dimensionless probability tail.
A source cutoff at radius `R * sqrt (t-s)` costs only `D / R²`. -/
theorem original_kernel_tail_le_inverse_radius_sq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t D R : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ) (hR : 0 < R)
    (hΔ : ∀ r ∈ Ioo s t, ∀ x, |sliceLaplacian g r φ x| ≤ D / (R ^ 2 * (t - s)))
    (hle : ∀ x, φ x ≤ 1) (p : M) (hp : φ p = 1)
    {B : Set M} (hB : MeasurableSet B) (hzero : ∀ x ∉ B, φ x = 0) :
    (conjugateKernelMeasure g K t p s).real Bᶜ ≤ D / R ^ 2 := by
  have h := original_kernel_tail_le_laplacian_mul_age hK has hst htb hφ hΔ hle p hp hB hzero
  have he : D / (R ^ 2 * (t - s)) * (t - s) = D / R ^ 2 := by
    field_simp [hR.ne', (sub_pos.mpr hst).ne']
  simpa only [he] using h

/-- The genuine cutoff heat estimate removes the entire unknown nonlocal
entropy tail. The remaining error is the local Gaussian-core error. -/
theorem pointedNashEntropy_ge_neg_core_error_sub_cutoff_cost
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t C D ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ)
    (hΔ : ∀ r ∈ Ioo s t, ∀ x, |sliceLaplacian g r φ x| ≤ D)
    (hle : ∀ x, φ x ≤ 1) (p : M) (hp : φ p = 1)
    {B : Set M} (hB : MeasurableSet B) (hzero : ∀ x ∉ B, φ x = 0)
    (hC : 0 ≤ C)
    (hlower : ∀ᵐ y ∂conjugateKernelMeasure g K t p s,
      -C ≤ kernelPotential g K s t p y)
    (hcore : (Module.finrank ℝ E : ℝ) / 2 - ε ≤
      ∫ y in B, kernelPotential g K s t p y ∂conjugateKernelMeasure g K t p s) :
    -ε - C * D * (t - s) ≤ pointedNashEntropy g K s t p := by
  have ht := original_kernel_tail_le_laplacian_mul_age hK has hst htb
    hφ hΔ hle p hp hB hzero
  have hm := mul_le_mul_of_nonneg_left ht hC
  have hn := pointedNashEntropy_ge_core_sub_tail hK has hst htb p hB hlower
  nlinarith only [hm, hn, hcore]

end RicciFlow.VolumeDichotomy.Closing
