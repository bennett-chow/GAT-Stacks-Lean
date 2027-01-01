/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingSuperRicci
import RicciFlow.Analysis.Heat.SmoothKernelEvolvingGradSq

/-!
# The evolving metric flow from heat-kernel existence and smoothness of the flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
first assertion (the tuple (3.11) is a metric flow) on a compact time slab `[a, b]`, for an
evolving super Ricci flow on a compact connected boundaryless manifold.

Smoothness of the flow is DifferentialGeometry's standard predicate
`MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g`. It asks for:
- smooth coefficients at interior times;
- continuous coefficients and metric tensor on the closed slab;
- smooth frame components.

From it this file proves the two remaining metric hypotheses `hdiff` and `hcont` of the
`Φ`-gradient estimate `phiGradientEstimate_evolving_of_superRicciFlow`:
- `metricFamilyTimeDifferentiableOn_of_smoothOn`: time differentiability of the metric pairing
  at interior times;
- `metricFamilyGradientNormContinuousOn_of_smoothOn`: the former regularity contract
  `MetricFamilyGradientNormContinuousOn g a b`, through the closed-set continuity of
  `|∇V_t|²_{g_t}` (`continuousOn_normGradSqFun_family`) and the closed-slab continuity of chart
  Gram matrices (`MetricFamilySmoothOn.chartGramMatrix_continuousOn_carrier`).

Hence:
- `evolvingMetricFlowOfSuperRicciFlow` depends only on the heat-kernel contract
  `IsEvolvingHeatKernel g a b K`, smoothness of `g`, and the super Ricci flow inequality;
- `exists_evolvingMetricFlowOfSuperRicciFlow` depends only on
  `CompactEvolvingHeatKernelConclusion g a b`, smoothness of `g`, and the super Ricci flow
  inequality.

The heat-kernel contract remains unproved.

## Names

Until 2026-11-01 these canonical forms were `evolvingMetricFlowOfSuperRicciFlow'`,
`evolvingMetricFlowOfSuperRicciFlow'_kernel_apply` and `exists_evolvingMetricFlowOfSuperRicciFlow'`;
the primed names are deprecated aliases. The unprimed names then denoted the engine forms with
the hypotheses `hdiff` and `hcont` in place of smoothness. Those forms are now
`evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont`,
`evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont_kernel_apply` and
`exists_evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont`, at the end of this file, deprecated in
favour of the canonical forms (with a changed type).
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Smoothness of the flow gives time differentiability of the metric pairing at interior
times. -/
theorem metricFamilyTimeDifferentiableOn_of_smoothOn (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) :
    MetricFamilyTimeDifferentiableOn g (Ioo a b) := by
  intro t ht x
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine differentiableAt_of_apply_apply fun v w => ?_
  exact ((hg.coeff x v w).differentiableOn (by simp)).differentiableAt (Ioo_mem_nhds ht.1 ht.2)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- **The gradient-norm continuity contract holds for smooth flows.** -/
theorem metricFamilyGradientNormContinuousOn_of_smoothOn (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g) :
    MetricFamilyGradientNormContinuousOn g a b := by
  intro s hs V hV
  have hG : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun p : ℝ × M => chartGramMatrix (g (s + p.1)) α p.2 i j)
        (Icc 0 (b - s) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    intro α i j
    have hc : ContinuousOn (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
      hg.chartGramMatrix_continuousOn_carrier α i j
    have hshift : ContinuousOn (fun p : ℝ × M => (s + p.1, p.2))
        (Icc 0 (b - s) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
      ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    have hmaps : MapsTo (fun p : ℝ × M => (s + p.1, p.2))
        (Icc 0 (b - s) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := fun p hp =>
      ⟨⟨by linarith [hs.1, hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    have hcomp := ContinuousOn.comp (g := fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
      (f := fun p : ℝ × M => (s + p.1, p.2)) hc hshift hmaps
    intro p hp
    have := hcomp p hp
    simp only [Function.comp_def] at this
    exact this
  have key := continuousOn_normGradSqFun_family (S := Icc 0 (b - s)) (g := fun r => g (s + r))
    (f := V) hG hV
  exact key

variable [ConnectedSpace M] {K : KernelFunction M}

/-- **Journal Theorem 3.36, first assertion, for an evolving super Ricci flow on `[a, b]`.
CONDITIONAL ONLY** on the heat-kernel contract `hK`. The other hypotheses are smoothness of the
flow (`MetricFamilySmoothOn` on the closed slab) and the super Ricci flow inequality. The
slices are the length-metric slices of `g_t`, and the kernels are the conjugate heat-kernel
measures `K(x,t;·,s) dg_s`. (Named `evolvingMetricFlowOfSuperRicciFlow'` until 2026-11-01.) -/
def evolvingMetricFlowOfSuperRicciFlow (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    MetricFlow.{u} (Icc a b) :=
  evolvingMetricFlow g hK (phiGradientEstimate_evolving_of_superRicciFlow hK hsrf
    (metricFamilyTimeDifferentiableOn_of_smoothOn hab hg)
    (metricFamilyGradientNormContinuousOn_of_smoothOn hab hg))

/-- **Journal Theorem 3.36, first assertion, evolving case**: the former name of
`evolvingMetricFlowOfSuperRicciFlow`. -/
@[deprecated (since := "2026-11-01")]
alias evolvingMetricFlowOfSuperRicciFlow' := evolvingMetricFlowOfSuperRicciFlow

/-- Strictly earlier rows of `evolvingMetricFlowOfSuperRicciFlow` are `K(x,t;·,s) dg_s`. -/
theorem evolvingMetricFlowOfSuperRicciFlow_kernel_apply (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hK : IsEvolvingHeatKernel g a b K) (hsrf : IsSuperRicciFlowOn g (Ioo a b))
    {s t : Icc a b} (hst : s < t) (x : M) (A : Set M) :
    (evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s :=
  evolvingMetricFlow_kernel_apply g hK _ hst x A

/-- The rows of the evolving metric flow: the former name of
`evolvingMetricFlowOfSuperRicciFlow_kernel_apply`. -/
@[deprecated (since := "2026-11-01")]
alias evolvingMetricFlowOfSuperRicciFlow'_kernel_apply :=
  evolvingMetricFlowOfSuperRicciFlow_kernel_apply

/-- **Conditional existence form, depending only on heat-kernel existence.** For a smooth super
Ricci flow on `[a, b]` whose heat kernel exists (`CompactEvolvingHeatKernelConclusion`), some
heat kernel `K` of `g` gives the metric flow `evolvingMetricFlowOfSuperRicciFlow`. Its slices
are the length-metric slices and its kernels the conjugate heat-kernel measures. -/
theorem exists_evolvingMetricFlowOfSuperRicciFlow (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    (hex : CompactEvolvingHeatKernelConclusion g a b) (hsrf : IsSuperRicciFlowOn g (Ioo a b)) :
    ∃ (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a b K),
      (∀ t, (evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf).Slice t =
        RiemannianSlice (g t)) ∧
      ∀ (s t : Icc a b) (hst : s < t) (x : M) (A : Set M),
        (evolvingMetricFlowOfSuperRicciFlow hab hg hK hsrf).kernel s t hst.le x A =
          ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s := by
  obtain ⟨K, hK, -⟩ := hex
  exact ⟨K, hK, fun _ => rfl, fun _ _ hst x A =>
    evolvingMetricFlowOfSuperRicciFlow_kernel_apply hab hg hK hsrf hst x A⟩

/-- **Conditional existence form of journal Theorem 3.36, first assertion**: the former name of
`exists_evolvingMetricFlowOfSuperRicciFlow`. -/
@[deprecated (since := "2026-11-01")]
alias exists_evolvingMetricFlowOfSuperRicciFlow' := exists_evolvingMetricFlowOfSuperRicciFlow

end Bamler.SmoothFlow

/-! ### The deprecated engine with the hypotheses `hdiff` and `hcont`

Until 2026-11-01 the unprimed names `evolvingMetricFlowOfSuperRicciFlow`,
`evolvingMetricFlowOfSuperRicciFlow_kernel_apply` and `exists_evolvingMetricFlowOfSuperRicciFlow`
denoted the forms below, in `SmoothFlowEvolvingSuperRicci`. They assume time differentiability
`hdiff` and the gradient-norm continuity contract `hcont` instead of smoothness of the flow; for
a smooth flow both are derived above. The forms keep their statements under the suffixed names
`…OfHdiffHcont` and are deprecated in favour of the canonical statements, whose types differ.
They are declared here, with the variables of `SmoothFlowEvolvingSuperRicci`, because a
deprecation must name a declaration that already exists. -/

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

attribute [local instance] borelOf

/-- **Deprecated engine** (formerly `evolvingMetricFlowOfSuperRicciFlow`; use
`evolvingMetricFlowOfSuperRicciFlow`, which assumes `MetricFamilySmoothOn` instead of `hdiff` and
`hcont`). Journal Theorem 3.36, first assertion, for an evolving super Ricci flow on `[a, b]`,
CONDITIONAL on the heat-kernel contract `hK` and the gradient-norm continuity contract `hcont`.
The other hypotheses are the super Ricci flow inequality and time differentiability of the
metric. The result is a metric flow over `[a, b]`: its slices are the length-metric slices of
`g_t`, and its kernels are the conjugate heat-kernel measures `K(x,t;·,s) dg_s`. -/
def evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont (hK : IsEvolvingHeatKernel g a b K)
    (hsrf : IsSuperRicciFlowOn g (Ioo a b)) (hdiff : MetricFamilyTimeDifferentiableOn g (Ioo a b))
    (hcont : MetricFamilyGradientNormContinuousOn g a b) : MetricFlow.{u} (Icc a b) :=
  evolvingMetricFlow g hK (phiGradientEstimate_evolving_of_superRicciFlow hK hsrf hdiff hcont)

/-- **Deprecated** (formerly `evolvingMetricFlowOfSuperRicciFlow_kernel_apply`; use
`evolvingMetricFlowOfSuperRicciFlow_kernel_apply`). Strictly earlier rows of
`evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont` are `K(x,t;·,s) dg_s`. -/
theorem evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont_kernel_apply
    (hK : IsEvolvingHeatKernel g a b K)
    (hsrf : IsSuperRicciFlowOn g (Ioo a b)) (hdiff : MetricFamilyTimeDifferentiableOn g (Ioo a b))
    (hcont : MetricFamilyGradientNormContinuousOn g a b) {s t : Icc a b} (hst : s < t) (x : M)
    (A : Set M) :
    (evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont hK hsrf hdiff hcont).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s :=
  evolvingMetricFlow_kernel_apply g hK _ hst x A

/-- **Deprecated** (formerly `exists_evolvingMetricFlowOfSuperRicciFlow`; use
`exists_evolvingMetricFlowOfSuperRicciFlow`). Conditional existence form: if the heat kernel of a
super Ricci flow exists on `[a, b]` (`CompactEvolvingHeatKernelConclusion`), the metric is time
differentiable on `(a, b)`, and the gradient-norm continuity contract holds, then some heat
kernel `K` of `g` gives the metric flow `evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont`, with
the conjugate heat-kernel measures as kernels. -/
theorem exists_evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont
    (hex : CompactEvolvingHeatKernelConclusion g a b)
    (hsrf : IsSuperRicciFlowOn g (Ioo a b)) (hdiff : MetricFamilyTimeDifferentiableOn g (Ioo a b))
    (hcont : MetricFamilyGradientNormContinuousOn g a b) :
    ∃ (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a b K),
      (∀ t, (evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont hK hsrf hdiff hcont).Slice t =
        RiemannianSlice (g t)) ∧
      ∀ (s t : Icc a b) (hst : s < t) (x : M) (A : Set M),
        (evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont hK hsrf hdiff hcont).kernel s t hst.le
            x A =
          ∫⁻ y in A, ENNReal.ofReal (K x t y s) ∂sliceVolume g s := by
  obtain ⟨K, hK, -⟩ := hex
  exact ⟨K, hK, fun _ => rfl, fun _ _ hst x A =>
    evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont_kernel_apply hK hsrf hdiff hcont hst x A⟩

attribute [deprecated evolvingMetricFlowOfSuperRicciFlow +typeChanged (since := "2026-11-01")]
  evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont

attribute [deprecated evolvingMetricFlowOfSuperRicciFlow_kernel_apply +typeChanged
  (since := "2026-11-01")] evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont_kernel_apply

attribute [deprecated exists_evolvingMetricFlowOfSuperRicciFlow +typeChanged
  (since := "2026-11-01")] exists_evolvingMetricFlowOfSuperRicciFlowOfHdiffHcont

end Bamler.SmoothFlow

end
