/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelComposition
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr

/-!
# Conserved means and normalization of actual heat solutions

The forward solution may stop strictly before the pole of the conjugate kernel.
Compact uniqueness on that shorter interval, followed by kernel composition,
proves conservation. This is the analytic input to Bamler III,
`Lem_prop_3_strong_splitting`; no extension of the supplied solution is assumed.
-/

noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint continuity of a classical heat solution supplies continuous slices,
including both endpoints. -/
theorem IsHeatSolution.continuous_slice
    {g : ℝ → SmoothRiemannianMetric I M} {s d t : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s d φ u) (ht : t ∈ Icc s d) : Continuous (u t) := by
  apply continuousOn_univ.mp
  exact hu.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ ↦ ⟨ht, mem_univ _⟩)

/-- Subtracting a constant preserves the actual heat equation and the initial trace. -/
theorem IsHeatSolution.sub_const
    {g : ℝ → SmoothRiemannianMetric I M} {s d : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s d φ u) (c : ℝ) :
    IsHeatSolution g s d (fun x ↦ φ x - c) (fun t x ↦ u t x - c) where
  continuous := hu.continuous.sub continuousOn_const
  spatialC2 := fun t ht ↦ (hu.spatialC2 t ht).sub contMDiff_const
  equation := fun t ht x ↦ by
    have h := (hu.equation t ht x).sub_const c
    apply h.congr_deriv
    exact (laplacian_sub_const (LeviCivita (g t)) (g t) c
      (fun y ↦ (hu.spatialC2 t ht).mdifferentiableAt (by norm_num)) x).symm
  initial := fun x ↦ by rw [hu.initial]

/-- A smooth function satisfying the heat equation within the closed slab
belongs to the finite-regularity classical uniqueness class. -/
theorem isHeatSolution_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (s d : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc s d ×ˢ univ))
    (heq : ∀ t ∈ Icc s d, ∀ x, HasDerivWithinAt (fun r ↦ u r x)
      (sliceLaplacian g t (u t) x) (Icc s d) t) :
    IsHeatSolution g s d (u s) u where
  continuous := hu.continuousOn
  spatialC2 := fun t ht ↦ by
    apply ContMDiff.of_le (n := ∞) _ (by simp)
    apply contMDiffOn_univ.mp
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ ↦ ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩)
  equation := fun t ht x ↦ (heq t ⟨ht.1.le, ht.2.le⟩ x).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  initial := fun _ ↦ rfl

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A supplied solution on a shorter interval agrees there with the original
kernel evolution. Its continuation beyond that interval is not an assumption. -/
theorem IsEvolvingHeatKernel.eq_kernelEvolution_of_heat_solution_on_subinterval
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsd : s < d) (hdb : d ≤ b)
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsHeatSolution g s d φ u) :
    ∀ t ∈ Icc s d, ∀ x, u t x = kernelEvolution g K s φ t x := by
  have hφ : Continuous φ := by
    exact (hu.continuous_slice ⟨le_rfl, hsd.le⟩).congr hu.initial
  have he := hK.solvesContinuousData s ⟨has, hsd.trans_le hdb⟩ φ hφ
  have her : IsHeatSolution g s d φ (kernelEvolution g K s φ) :=
    ⟨he.continuous.mono (Set.prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl),
      fun t ht ↦ he.spatialC2 t ⟨ht.1, ht.2.trans_le hdb⟩,
      fun t ht ↦ he.equation t ⟨ht.1, ht.2.trans_le hdb⟩, he.initial⟩
  exact ((isHeatSolution_iff_potential_zero g s d φ u).mp hu).unique
    ((isHeatSolution_iff_potential_zero g s d φ _).mp her) continuousOn_const

/-- The conjugate-kernel mean of an actual heat solution is constant even when
the solution is given only up to an intermediate time. -/
theorem IsEvolvingHeatKernel.integral_heat_solution_eq_initial
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsd : s < d)
    (hdT : d ≤ T) (hTb : T ≤ b) {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s d φ u) (p : M) {t : ℝ} (ht : t ∈ Icc s d) :
    (∫ x, u t x ∂conjugateKernelMeasure g K T p t) =
      ∫ x, u s x ∂conjugateKernelMeasure g K T p s := by
  rcases ht.1.eq_or_lt with heq | hst
  · subst t
    rfl
  have hφ : Continuous φ := by
    exact (hu.continuous_slice ⟨le_rfl, hsd.le⟩).congr hu.initial
  have he := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hsd (hdT.trans hTb) hu
  calc
    _ = ∫ x, kernelEvolution g K s φ t x ∂conjugateKernelMeasure g K T p t :=
      integral_congr_ae (Filter.Eventually.of_forall (he t ht))
    _ = kernelEvolution g K s φ T p :=
      hK.integral_kernelEvolution has hst (ht.2.trans hdT) hTb φ hφ p
    _ = ∫ x, φ x ∂conjugateKernelMeasure g K T p s :=
      hK.kernelEvolution_eq_integral has (hsd.le.trans hdT) hTb p φ
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ (hu.initial x).symm))

/-- Subtracting the initial conjugate-kernel mean gives zero mean at every
time in the shorter interval, using the same actual conjugate measure. -/
theorem IsEvolvingHeatKernel.integral_heat_solution_sub_mean_eq_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsd : s < d)
    (hdT : d ≤ T) (hTb : T ≤ b) {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s d φ u) (p : M) {t : ℝ} (ht : t ∈ Icc s d) :
    (∫ x, (u t x - ∫ y, u s y ∂conjugateKernelMeasure g K T p s)
      ∂conjugateKernelMeasure g K T p t) = 0 := by
  let := hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT) hTb p
  have hi : Integrable (u t) (conjugateKernelMeasure g K T p t) :=
    (hu.continuous_slice ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi (integrable_const _), integral_const,
    hK.integral_heat_solution_eq_initial has hsd hdT hTb hu p ht]
  simp

/-- A zero conjugate-kernel mean at any one time is zero at every time. -/
theorem IsEvolvingHeatKernel.integral_heat_solution_eq_zero_of_eq_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsd : s < d)
    (hdT : d ≤ T) (hTb : T ≤ b) {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s d φ u) (p : M) {t r : ℝ}
    (ht : t ∈ Icc s d) (hr : r ∈ Icc s d)
    (hzero : (∫ x, u r x ∂conjugateKernelMeasure g K T p r) = 0) :
    (∫ x, u t x ∂conjugateKernelMeasure g K T p t) = 0 := by
  rw [hK.integral_heat_solution_eq_initial has hsd hdT hTb hu p ht,
    ← hK.integral_heat_solution_eq_initial has hsd hdT hTb hu p hr, hzero]

/-- If the solution extends to the kernel pole time, its conserved mean is its
value at the pole. The equal-time measure is Dirac. -/
theorem IsEvolvingHeatKernel.integral_heat_solution_eq_pole_value
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsHeatSolution g s T φ u)
    (p : M) {t : ℝ} (ht : t ∈ Icc s T) :
    (∫ x, u t x ∂conjugateKernelMeasure g K T p t) = u T p := by
  have hterminal := hK.integral_heat_solution_eq_initial has hsT le_rfl hTb hu p
    (show T ∈ Icc s T from ⟨hsT.le, le_rfl⟩)
  rw [conjugateKernelMeasure_self, integral_dirac] at hterminal
  exact (hK.integral_heat_solution_eq_initial has hsT le_rfl hTb hu p ht).trans hterminal.symm

end RicciFlow.Analysis.Heat.Evolving
