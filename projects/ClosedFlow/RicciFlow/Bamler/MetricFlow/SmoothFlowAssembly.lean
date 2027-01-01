/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowSlice
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Analysis.Heat.SmoothKernelMeasure
import RicciFlow.Analysis.Heat.SmoothKernelLipschitz

/-!
# Assembling the metric flow of a smooth flow from its analytic inputs

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36
(arXiv 2008.09298v2, Theorem `Thm_superRF_metric_flow`), first sentence: the tuple (3.11)
built from the conjugate heat kernel of a smooth flow on a compact manifold is a metric flow.
The source proof reads: "Properties (1)–(5) of Definition 3.1 are clear by definition.
Property (6) is a consequence of [7, Theorem 4.1] and Property (7) follows from the
reproduction formula."

This file carries out exactly that proof, with the two analytic citations kept as explicit,
separately named inputs:
- `RicciFlow.Analysis.Heat.SmoothKernel.IsReproducingDensity`: positivity, joint
  measurability, unit mass and the reproduction formula of the heat kernel (outputs of
  heat-kernel existence, still an unproved contract in this repository);
- `PhiGradientEstimate`: the pointwise `Φ`-gradient estimate of [7, Theorem 4.1] for the heat
  evolutions, stated with the actual metric gradient `|∇ Φ⁻¹(u_t)|_{g_t}` (an unproved
  maximum-principle theorem for super Ricci flows).

What is proved here: Definition 3.1(3) for the Riemannian length slices (`SmoothFlowSlice`),
Definition 3.1(4),(5),(7) from the density hypotheses (`SmoothKernelMeasure`), and the passage
from the gradient form of [7, Theorem 4.1] to the Lipschitz form of Definition 3.1(6) for the
length metric `d_{g_t}` (`SmoothKernelLipschitz`), including the zero-parameter case through
journal Lemma 3.3 (`MetricFlow.ofRestrictedGaussianLaw`).

`instantMixingFlow` is a non-vacuous consumer: for arbitrary metrics on a compact connected
manifold and arbitrary probability measures `μ_s`, the constant density satisfies both inputs.
It is NOT the heat-kernel flow of Theorem 3.36.
-/

open Set Function Bundle Manifold TopologicalSpace MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace Bamler.SmoothFlow

open DifferentialGeometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [local instance] borelOf

/-- **The `Φ`-gradient estimate** of Bamler [7, Theorem 4.1], in pointwise-gradient form, for a
family `κ s t` of backward kernels on the manifold, at the times `J`: whenever `s < t` in `J`,
`T > 0` and `f` is `T^{-1/2}`-Lipschitz for the length metric of `g_s`, the heat evolution
`x ↦ ∫ Φ(f) dκ s t x` equals `Φ ∘ w` for a `C¹` function `w` whose `g_t`-gradient is at most
`(t - s + T)^{-1/2}`. This is an input (an unproved PDE theorem), not a conclusion. -/
def PhiGradientEstimate (g : ℝ → SmoothRiemannianMetric I M) (κ : ℝ → ℝ → Kernel M M)
    (J : Set ℝ) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, s < t → ∀ T : ℝ≥0, 0 < T → ∀ f : M → ℝ,
    (∀ x y, edist (f x) (f y) ≤ (NNReal.sqrt T)⁻¹ * riemannianEDistOf (I := I) (g s) x y) →
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 w ∧
      GradientBound (g t) w ((NNReal.sqrt (Real.toNNReal (t - s) + T))⁻¹ : ℝ≥0) ∧
      ∀ x, ∫ y, gaussianProfile (f y) ∂κ s t x = gaussianProfile (w x)

variable [T2Space M] [RegularSpace M] [PreconnectedSpace M]

/-- The kernel family on the Riemannian slices of `g` over the times `J`. -/
def sliceKernel (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (κ : ℝ → ℝ → Kernel M M)
    (s t : J) (_hst : s ≤ t) : Kernel (RiemannianSlice (g t)) (RiemannianSlice (g s)) :=
  κ s t

/-- **Property (6) from the gradient estimate.** The pointwise `Φ`-gradient estimate gives the
restricted Gaussian law of journal Lemma 3.3 for the length metrics `d_{g_t}`. -/
theorem restrictedGaussianLaw_of_phiGradientEstimate (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} {κ : ℝ → ℝ → Kernel M M} (hΦ : PhiGradientEstimate g κ J) :
    RestrictedGaussianLaw (Slice := fun t : J => RiemannianSlice (g t)) (sliceKernel g κ) := by
  intro s t hst T hT f hf
  obtain ⟨w, hw, hgrad, hweq⟩ := hΦ s s.2 t t.2 hst T hT f fun x y => hf.edist_le_mul x y
  exact ⟨w, fun x y => edist_le_mul_riemannianEDistOf (g t) hw hgrad x y, hweq⟩

variable [CompactSpace M]

/-- **Conditional assembly of a metric flow from a reproducing density and the `Φ`-gradient
estimate** (the shape of journal Theorem 3.36, first assertion). On a compact
connected manifold with metrics `g_t`, a reproducing density `K` against background measures
`μ_s` whose heat evolutions satisfy the `Φ`-gradient estimate defines a metric flow over `J`:
slice `t` is `M` with the length metric of `g_t`, and the kernel from `(x,t)` to time `s < t`
is `K(x,t;·,s) μ_s` (the point mass at `s = t`). For Theorem 3.36 one takes `μ_s` the Riemannian
volume of `g_s` and `K` the heat kernel; both inputs remain to be proved for that choice. -/
def smoothMetricFlow (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (μ : ℝ → Measure M)
    [∀ s, SFinite (μ s)] (K : M → ℝ → M → ℝ → ℝ) (hK : IsReproducingDensity μ K J)
    (hΦ : PhiGradientEstimate g (timeKernel μ K) J) : MetricFlow.{u} J :=
  MetricFlow.ofRestrictedGaussianLaw (fun t : J => RiemannianSlice (g t))
    (sliceKernel g (timeKernel μ K))
    (markov := fun s t _ => hK.isMarkovKernel_timeKernel s.2 t.2)
    (fun t => timeKernel_self μ K t)
    (fun r s t hrs hst => hK.timeKernel_comp r.2 s.2 t.2 hrs hst)
    (restrictedGaussianLaw_of_phiGradientEstimate g hΦ)

section Properties

variable (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (μ : ℝ → Measure M)
  [∀ s, SFinite (μ s)] (K : M → ℝ → M → ℝ → ℝ) (hK : IsReproducingDensity μ K J)
  (hΦ : PhiGradientEstimate g (timeKernel μ K) J)

/-- The slices of the assembled flow are the Riemannian length slices. -/
theorem smoothMetricFlow_slice (t : J) :
    (smoothMetricFlow g J μ K hK hΦ).Slice t = RiemannianSlice (g t) :=
  rfl

/-- The slice distance of the assembled flow is the length distance of `g_t`. -/
theorem smoothMetricFlow_edist (t : J) (x y : M) :
    edist (α := (smoothMetricFlow g J μ K hK hΦ).Slice t) x y =
      riemannianEDistOf (I := I) (g t) x y :=
  rfl

/-- At strictly earlier times the kernel row is `K(x,t;·,s) μ_s`. -/
theorem smoothMetricFlow_kernel_apply {s t : J} (hst : s < t) (x : M) (A : Set M) :
    (smoothMetricFlow g J μ K hK hΦ).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂μ s := by
  change timeKernel μ K s t x A = _
  rw [timeKernel_of_lt μ K (Subtype.coe_lt_coe.mpr hst),
    densityKernel_apply _ (hK.measurable s s.2 t t.2 hst)]

/-- At equal times the kernel row is the point mass. -/
theorem smoothMetricFlow_kernel_self (t : J) :
    (smoothMetricFlow g J μ K hK hΦ).kernel t t le_rfl = Kernel.id :=
  (smoothMetricFlow g J μ K hK hΦ).kernel_refl t

end Properties

/-- The constant density satisfies the `Φ`-gradient estimate: its heat evolutions are constant,
hence of the form `Φ ∘ w` with `w` constant. -/
theorem phiGradientEstimate_one (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (μ : ℝ → Measure M) [∀ s, IsProbabilityMeasure (μ s)] :
    PhiGradientEstimate g (timeKernel μ fun _ _ _ _ => (1 : ℝ)) J := by
  intro s _ t _ hst T _ f hf
  have hfL : LipschitzWith (NNReal.sqrt T)⁻¹ (f ∘ (RiemannianSlice.ofManifold (g s)).symm) :=
    fun x y => hf x y
  have hfm : Measurable f := hfL.continuous.measurable
  set c : Ioo (0 : ℝ) 1 :=
    ⟨∫ y, gaussianProfile (f y) ∂μ s, integral_gaussianProfile_mem_Ioo _ hfm⟩
  refine ⟨fun _ => gaussianQuantile c, contMDiff_const, gradientBound_const _ _ (by positivity),
    fun x => ?_⟩
  rw [timeKernel_one_of_lt μ hst, Kernel.const_apply, gaussianProfile_gaussianQuantile]

/-- **A non-vacuous consumer: the instant-mixing flow.** For any metrics `g_t` on a compact
connected manifold and any probability measures `μ_s`, the constant density gives a metric
flow over any `J` whose strictly earlier kernels are the constant kernels `μ_s`. -/
def instantMixingFlow (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (μ : ℝ → Measure M)
    [∀ s, IsProbabilityMeasure (μ s)] : MetricFlow.{u} J :=
  smoothMetricFlow g J μ (fun _ _ _ _ => (1 : ℝ)) (isReproducingDensity_one μ J)
    (phiGradientEstimate_one g J μ)

/-- The strictly earlier kernels of the instant-mixing flow are the constant kernels. -/
theorem instantMixingFlow_kernel (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (μ : ℝ → Measure M) [∀ s, IsProbabilityMeasure (μ s)] {s t : J} (hst : s < t) (x : M) :
    (instantMixingFlow g J μ).kernel s t hst.le x = μ s := by
  change timeKernel μ (fun _ _ _ _ => (1 : ℝ)) s t x = μ s
  rw [timeKernel_one_of_lt μ (Subtype.coe_lt_coe.mpr hst), Kernel.const_apply]

end Bamler.SmoothFlow

end
