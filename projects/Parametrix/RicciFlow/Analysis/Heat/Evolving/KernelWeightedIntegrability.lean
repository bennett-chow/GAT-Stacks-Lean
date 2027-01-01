/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedTerminalLimits

/-!
# Genuine integrability of every original weighted Perelman term

The mass, entropy, mixed Laplacian, Harnack and energy-curvature terms are
integrable at every positive age including the oldest face, for signed smooth
data. The actual mixed Laplacian pairing is bounded near the terminal time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All five actual integral terms in the weighted Perelman identities are
finite, for arbitrary signed smooth data, including at its initial time face. -/
theorem weightedPerelman_integrable {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {a b T s₀ τ : ℝ}
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T) (hτ : τ ∈ Ioc 0 (T - s₀))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    let g := S.base.metric (T - τ)
    let u := terminalDensity K p T τ
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    let h := kernelEvolution S.base.metric K s₀ φ (T - τ)
    let μ := sliceVolume S.base.metric (T - τ)
    Integrable (fun x => u x * h x) μ ∧
    Integrable (fun x => f x * u x * h x) μ ∧
    Integrable (fun x => u x * sliceLaplacian S.base.metric (T - τ) h x) μ ∧
    Integrable (fun x => terminalV S K p T τ x * h x) μ ∧
    Integrable (fun x => (g.inner x (gradientFun g f x) (gradientFun g f x) +
      S.scalar (T - τ) x) * u x * h x) μ := by
  have hτa : τ ∈ Ioc 0 (T - a) := ⟨hτ.1, by linarith [hτ.2, hs.1]⟩
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalPotential (Module.finrank ℝ E) K p T τ) :=
    (terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hτa, mem_univ y⟩)
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ) :=
    (terminalDensity_contMDiffOn hK.smooth hT p).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hτa, mem_univ y⟩)
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution S.base.metric K s₀ φ (T - τ)) :=
    (hK.smoothInitial s₀ ⟨hs.1, hs.2.trans_le hT⟩ φ hφ).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, mem_univ y⟩)
  let : IsFiniteMeasure (sliceVolume S.base.metric (T - τ)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric (T - τ))
  have hi {w : M → ℝ} (hw : Continuous w) : Integrable w (sliceVolume S.base.metric (T - τ)) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi (hu.continuous.mul hh.continuous),
    hi ((hf.continuous.mul hu.continuous).mul hh.continuous), ?_,
    terminalV_mul_integrable S hg hK hT p hτa hh.continuous, ?_⟩
  · have hc := (Δ_g_contMDiff (S.base.metric (T - τ)) ⟨_, hh⟩).continuous
    have hc' : Continuous (sliceLaplacian S.base.metric (T - τ)
        (kernelEvolution S.base.metric K s₀ φ (T - τ))) := by
      apply hc.congr
      intro x
      exact (laplacian_levi_eq (S.base.metric (T - τ)) hh x).symm
    exact hi (hu.continuous.mul hc')
  · exact hi ((((normGradSqFun_continuous (S.base.metric (T - τ)) hf).add
      (metricScalar_smooth (S.base.metric (T - τ))).continuous).mul hu.continuous).mul
        hh.continuous)

/-- The actual mixed Laplacian term is bounded near zero, as required by the
weighted terminal argument. Its stronger finite limit is already established. -/
theorem laplacianPairing_eventually_bounded {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b T s₀ : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hT : T ∈ Ioc a b) (hs : s₀ ∈ Ico a T)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    ∃ C ≥ 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), |laplacianPairing g K p T s₀ φ τ| ≤ C := by
  obtain ⟨C, hC⟩ := (laplacianPairing_tendsto hg hK hT hs hφ p).abs.isBoundedUnder_le
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  filter_upwards [hC] with τ hτ
  exact hτ.trans (le_max_right _ _)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
