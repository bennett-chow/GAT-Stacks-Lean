/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPerelmanRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity
import RicciFlow.Analysis.Parabolic.AdjointPairing
import RicciFlow.Analysis.Parabolic.HeatAdjoint
import RicciFlow.Analysis.Parabolic.FiniteAdjointPairing

/-!
# Actual heat weights and their evolving-volume pairings

The same full kernel has an exact evolution law for signed continuous data.
Jointly continuous integrands give continuous actual moving-volume integrals,
including closed time faces, under the original local metric hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Restrict a classical heat solution by moving its initial time forward and
using its actual value there as the new initial datum. -/
theorem heatSolution_restrict_initial {g : ℝ → SmoothRiemannianMetric I M}
    {s r b : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s b φ u) (hsr : s ≤ r) :
    IsHeatSolution g r b (u r) u where
  continuous := hu.continuous.mono (fun _ hq => ⟨⟨hsr.trans hq.1.1, hq.1.2⟩, hq.2⟩)
  spatialC2 := fun t ht => hu.spatialC2 t ⟨hsr.trans_lt ht.1, ht.2⟩
  equation := fun t ht => hu.equation t ⟨hsr.trans_lt ht.1, ht.2⟩
  initial := fun _ => rfl

omit [I.Boundaryless] in
/-- The actual signed forward evolution composes through any intermediate
slice, including either equal-time case. No Fubini assumption is needed. -/
theorem kernelEvolution_evolution {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hs : s ∈ Ico a b)
    (hr : r ∈ Ico s b) (ht : t ∈ Icc r b) {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    kernelEvolution g K r (kernelEvolution g K s φ r) t x =
      kernelEvolution g K s φ t x := by
  have hu := hK.solvesContinuousData s hs φ hφ
  have hc : Continuous (kernelEvolution g K s φ r) :=
    hu.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨hr.1, hr.2.le⟩, mem_univ y⟩)
  exact (hK.uniqueContinuousData r ⟨hs.1.trans hr.1, hr.2⟩ _ hc _
    (heatSolution_restrict_initial hu hr.1) t ht x).symm

omit [I.Boundaryless] in
/-- The exact conserved signed mass in the original weighted terminal argument. -/
theorem terminalDensity_heat_mass {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b T s₀ τ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hT : T ≤ b) (hs : s₀ ∈ Ico a T)
    (hτ : τ ∈ Ioc 0 (T - s₀)) {φ : M → ℝ} (hφ : Continuous φ) (p : M) :
    (∫ y, terminalDensity K p T τ y * kernelEvolution g K s₀ φ (T - τ) y
      ∂sliceVolume g (T - τ)) = kernelEvolution g K s₀ φ T p := by
  have hh := kernelEvolution_evolution hK ⟨hs.1, hs.2.trans_le hT⟩
    (r := T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    ⟨by linarith [hτ.1], hT⟩ hφ p
  simpa only [kernelEvolution, ite_eq_right (show T ≠ T - τ by linarith [hτ.1]),
    terminalDensity] using hh

omit [I.Boundaryless] in
/-- Continuous integrands have continuous actual evolving-volume integrals on
any part of the original closed slab, without extending off that slab. -/
theorem continuousOn_sliceVolume_integral {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} (hg : MetricFamilyLocallySmoothOn g a b) {A : Set ℝ}
    (hA : A ⊆ Icc a b) {v : ℝ → M → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (A ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, v t x ∂sliceVolume g t) A := by
  have hgm : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) := hg
  have hgs := hgm.contMDiffOn.mono (Set.prod_mono hA Subset.rfl)
  exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g A hgs α i j).continuousOn)
    v hv isCompact_univ (fun _ _ x hx => (hx (mem_univ x)).elim)

/-- Differentiating an actual pairing with the same kernel's signed smooth heat
weight leaves precisely the true adjoint operator of the other factor. -/
theorem heat_weight_pairing_hasDerivAt {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s T t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hs : s ∈ Ico a T) (hT : T ≤ b) (ht : t ∈ Ioo s T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {v : ℝ → M → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo s T ×ˢ univ)) :
    HasDerivAt (fun r => ∫ x, v r x * kernelEvolution g K s φ r x ∂sliceVolume g r)
      (-(∫ x, heatAdjoint g v t x * kernelEvolution g K s φ t x ∂sliceVolume g t)) t := by
  have hgs := hg.contMDiffOn_interior.mono
    (show Ioo s T ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨hs.1.trans_lt hq.1.1, hq.1.2.trans_le hT⟩, hq.2⟩)
  have hu := (hK.smoothInitial s ⟨hs.1, hs.2.trans_le hT⟩ φ hφ).mono
    (show Ioo s T ×ˢ (univ : Set M) ⊆ Icc s b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1.le, hq.1.2.le.trans hT⟩, hq.2⟩)
  have hd := heat_adjoint_pairing_hasDerivAt isOpen_Ioo ht g
    (chartGramMatrix_joint_contMDiffOn g (Ioo s T) hgs)
    (u := kernelEvolution g K s φ) hu (v := v) hv
  have he : (fun r => ∫ x, kernelEvolution g K s φ r x * v r x ∂sliceVolume g r) =
      (fun r => ∫ x, v r x * kernelEvolution g K s φ r x ∂sliceVolume g r) := by
    funext r
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  change HasDerivAt (fun r => ∫ x, kernelEvolution g K s φ r x * v r x
    ∂sliceVolume g r) _ t at hd
  rw [he] at hd
  apply hd.congr_deriv
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hh := (hK.solvesContinuousData s ⟨hs.1, hs.2.trans_le hT⟩ φ hφ.continuous).equation
    t ⟨ht.1, ht.2.trans_le hT⟩ x
  rw [hh.deriv]
  change (sliceLaplacian g t _ x - sliceLaplacian g t _ x) * v t x - _ = _
  unfold heatAdjoint
  ring

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
