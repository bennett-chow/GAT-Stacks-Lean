/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelCentralMass

/-! # Choosing the common pole time after the uniform central patch

The order of quantifiers is explicit: the common patch length H and common
cutoff Laplacian bound C are fixed first. One h∈(0,H) then works for every
actual source kernel and cutoff in the family.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy

/-- Choose the pole time only after the geometric patch and uniform operator
bound have been fixed. The displayed formula is independent of approximation indices. -/
theorem exists_small_central_pole_time {H C : ℝ} (hH : 0 < H) (hC : 0 ≤ C) :
    ∃ h : ℝ, 0 < h ∧ h < H ∧ C * h ≤ 1 / 2 := by
  refine ⟨min (H / 2) (1 / (2 * (C + 1))), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith), ?_⟩
  calc
    C * min (H / 2) (1 / (2 * (C + 1))) ≤ C * (1 / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    _ ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine cutoff barrier gives a lower bound for the actual based kernel
mass of the central set. The kernel is constructed from the original metric. -/
theorem central_kernel_mass_lower
    (g : ℝ → SmoothRiemannianMetric I M) {T C h : ℝ} (hT : 0 < T)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g 0 T K)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hLap : ∀ t ∈ Ioo 0 T, ∀ y, -C ≤ sliceLaplacian g t χ y)
    (B : Set M) (hbound : ∀ y, χ y ≤ 1) (hout : ∀ y, y ∉ B → χ y = 0)
    (x : M) (hpole : χ x = 1) (hh : 0 < h) (hhT : h ≤ T) :
    1 - C * h ≤ (timeKernel (sliceVolume g) K 0 h x).real B := by
  let κ := timeKernel (sliceVolume g) K 0 h
  have : IsMarkovKernel κ :=
    (isReproducingDensity_of_isEvolvingHeatKernel hK).isMarkovKernel_timeKernel
      ⟨le_rfl, hT.le⟩ ⟨hh.le, hhT⟩
  let μ : ProbabilityMeasure M := (κ x).toProbabilityMeasure
  let χb : M →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨χ, hχ.continuous⟩
  have hm := kernel_cutoff_integral_le_domain_mass μ χb B hbound hout
  have hl := kernelEvolution_lower_of_laplacian_lower g hT hK χ hχ hLap h ⟨hh.le, hhT⟩ x
  rw [← integral_timeKernel_eq_kernelEvolution hK le_rfl hh.le hhT χ x, hpole] at hl
  change (∫ y, χ y ∂κ x) ≤ (κ x).real B at hm
  exact hl.trans hm

/-- After fixing one common outer patch and cutoff operator bound, a single
strictly positive pole time yields at least one-half central mass for every
closed inner approximation in the family. -/
theorem exists_common_central_kernel_mass {A : Type*}
    (g : A → ℝ → SmoothRiemannianMetric I M) (K : A → KernelFunction M)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hK : ∀ a, IsEvolvingHeatKernel (g a) 0 T (K a))
    (χ : A → M → ℝ) (hχ : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ a))
    (hLap : ∀ a t, t ∈ Ioo 0 T → ∀ y, -C ≤ sliceLaplacian (g a) t (χ a) y)
    (B : A → Set M) (hbound : ∀ a y, χ a y ≤ 1)
    (hout : ∀ a y, y ∉ B a → χ a y = 0)
    (x : A → M) (hpole : ∀ a, χ a (x a) = 1) :
    ∃ h : ℝ, 0 < h ∧ h < T ∧ C * h ≤ 1 / 2 ∧ ∀ a,
      1 / 2 ≤ (timeKernel (sliceVolume (g a)) (K a) 0 h (x a)).real (B a) := by
  obtain ⟨h, hh, hhT, hsmall⟩ := exists_small_central_pole_time hT hC
  refine ⟨h, hh, hhT, hsmall, ?_⟩
  intro a
  have hb := central_kernel_mass_lower (g a) hT (hK a) (χ a) (hχ a) (hLap a)
    (B a) (hbound a) (hout a) (x a) (hpole a) hh hhT.le
  linarith

end RicciFlow.VolumeDichotomy
