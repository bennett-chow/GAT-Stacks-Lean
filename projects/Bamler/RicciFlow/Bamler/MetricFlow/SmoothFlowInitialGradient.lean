/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowPhiReduction
import RicciFlow.Analysis.Heat.StaticSemigroupJointSmooth

/-!
# The static metric flow of a metric with nonnegative Ricci curvature

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
first assertion, for a static super Ricci flow `g_t ≡ g` (that is, `Ric_g ≥ 0`) on a compact
connected boundaryless manifold, over any set of times `J`.

The last regularity contract, `StaticHeatInitialGradientContinuity g`, is discharged here. It
asks that `|∇U_r|²` be continuous at the initial time for the heat evolution `U` of smooth
data. This follows from joint smoothness of `U` on `[0, T] × M`
(`contMDiffOn_integral_staticHeatKernel_Icc`) and DifferentialGeometry's
`normGradSqFun_contMDiffWithinAt` with `S = Icc 0 T`.

Hence, with no remaining hypotheses beyond `Ric_g ≥ 0`:
- `phiGradientEstimate_staticHeatKernel_of_ricciNonneg'`: the `Φ`-gradient estimate of
  [7, Theorem 4.1] for the static conjugate heat kernels;
- `ricciNonnegStaticMetricFlow g hg J : MetricFlow J`: slices `(M, d_g)` and kernels
  `ν_{x,t;s} = H_g(t - s, x, ·) dg` (`δ_x` at `s = t`), the tuple (3.11) of the source;
- `superRicciStaticMetricFlow`: the same from the static super Ricci flow hypothesis.

The `H_n`-concentration, PDE-correspondence and natural-topology assertions of Theorem 3.36 are
not addressed here.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar)
open DifferentialGeometry.Analysis.Parabolic.Harnack (normGradSqFun_contMDiffWithinAt)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The static `Φ`-evolution of smooth data is jointly smooth on `[0, T] × M`. -/
theorem contMDiffOn_staticPhiEvolution_Icc (g : SmoothRiemannianMetric I M) (s : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {T : ℝ} (hT : 0 < T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => staticPhiEvolution g s f p.1 p.2) (Icc 0 T ×ˢ univ) :=
  contMDiffOn_integral_staticHeatKernel_Icc g s
    (⟨fun x => gaussianProfile (f x), contDiff_gaussianProfile.comp_contMDiff hf⟩ :
      SmoothScalar g) hT

/-- **The initial-time gradient continuity contract holds.** -/
theorem staticHeatInitialGradientContinuity (g : SmoothRiemannianMetric I M) :
    StaticHeatInitialGradientContinuity g := by
  intro s f hf x₀
  have hsm := normGradSqFun_contMDiffWithinAt (Icc 0 1) g (staticPhiEvolution g s f)
    (contMDiffOn_staticPhiEvolution_Icc g s hf one_pos) ⟨le_rfl, zero_le_one⟩ x₀
  refine hsm.continuousWithinAt.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.mpr ⟨Iio 1 ×ˢ univ, isOpen_Iio.prod isOpen_univ,
    ⟨by norm_num, mem_univ _⟩, fun p hp => ⟨⟨hp.2.1, hp.1.1.le⟩, mem_univ _⟩⟩

variable [ConnectedSpace M]

/-- **The static `Φ`-gradient estimate for `Ric ≥ 0`.** On a compact connected boundaryless
manifold with `Ric_g ≥ 0`, the static conjugate heat-kernel measures satisfy the `Φ`-gradient
estimate of [7, Theorem 4.1] at all times. -/
theorem phiGradientEstimate_staticHeatKernel_of_ricciNonneg' (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) (J : Set ℝ) :
    PhiGradientEstimate (fun _ => g) (staticHeatKernel g) J :=
  phiGradientEstimate_staticHeatKernel_of_ricciNonneg g hg
    (staticHeatInitialGradientContinuity g) J

/-- **Journal Theorem 3.36, first assertion, for a metric with `Ric ≥ 0`.** On a compact
connected boundaryless manifold, the actual static conjugate heat-kernel measures on the
length-metric slices of `g` form a metric flow over any set of times `J`. -/
def ricciNonnegStaticMetricFlow (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    (J : Set ℝ) : MetricFlow.{u} J :=
  staticMetricFlow g J (phiGradientEstimate_staticHeatKernel_of_ricciNonneg' g hg J)

/-- The slices of `ricciNonnegStaticMetricFlow` are the length-metric slices of `g`. -/
theorem ricciNonnegStaticMetricFlow_slice (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    (J : Set ℝ) (t : J) : (ricciNonnegStaticMetricFlow g hg J).Slice t = RiemannianSlice g :=
  rfl

/-- The kernels of `ricciNonnegStaticMetricFlow` are the static conjugate heat-kernel
measures. -/
theorem ricciNonnegStaticMetricFlow_kernel (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) (J : Set ℝ) (s t : J) (hst : s ≤ t) :
    (ricciNonnegStaticMetricFlow g hg J).kernel s t hst = staticHeatKernel g s t :=
  rfl

/-- Strictly earlier rows of `ricciNonnegStaticMetricFlow` are `H_g(t - s, x, ·) dg`. -/
theorem ricciNonnegStaticMetricFlow_kernel_apply (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) (J : Set ℝ) {s t : J} (hst : s < t) (x : M) (A : Set M) :
    (ricciNonnegStaticMetricFlow g hg J).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (heatKernel g ((t : ℝ) - s) x y)
        ∂riemannianVolumeMeasure I M g :=
  staticMetricFlow_kernel_apply g J _ hst x A

/-- **Static super Ricci flows.** If the constant family `g` is a super Ricci flow on a time set
`J` with unique derivatives at some time (for instance a nontrivial interval), its conjugate
heat-kernel measures form a metric flow over `J`. -/
def superRicciStaticMetricFlow (g : SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsrf : IsSuperRicciFlowOn (fun _ => g) J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t₀) : MetricFlow.{u} J :=
  ricciNonnegStaticMetricFlow g ((isSuperRicciFlowOn_const_iff ht₀ hJ).mp hsrf) J

/-- Strictly earlier rows of `superRicciStaticMetricFlow` are `H_g(t - s, x, ·) dg`. -/
theorem superRicciStaticMetricFlow_kernel_apply (g : SmoothRiemannianMetric I M) (J : Set ℝ)
    (hsrf : IsSuperRicciFlowOn (fun _ => g) J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t₀) {s t : J} (hst : s < t) (x : M) (A : Set M) :
    (superRicciStaticMetricFlow g J hsrf ht₀ hJ).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (heatKernel g ((t : ℝ) - s) x y)
        ∂riemannianVolumeMeasure I M g :=
  ricciNonnegStaticMetricFlow_kernel_apply g _ J hst x A

end Bamler.SmoothFlow

end
