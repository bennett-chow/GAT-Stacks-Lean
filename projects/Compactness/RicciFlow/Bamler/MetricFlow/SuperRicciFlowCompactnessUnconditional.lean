/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactness
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingUnconditional

/-!
# Journal Lemma 7.3 and Corollary 7.5 without a heat-kernel hypothesis

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 7.3
(`Lem_superRF_FHVBr`) and Corollary 7.5 (`Cor_super_RF_compactness`), arXiv 2008.09298v2.

The forms in `SuperRicciFlowCompactnessClass` and `SuperRicciFlowCompactness` take a kernel `K`
with the evolving heat-kernel contract `IsEvolvingHeatKernel` on every compact slab of `I` (or,
in the existence forms, `CompactEvolvingHeatKernelConclusion`). Here that hypothesis is removed:
the kernel is the chosen kernel `heatKernelOverOfLocallySmooth`, whose contract on every compact
slab (`forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth`) comes from the compact
evolving heat-kernel theorem `exists_unique_evolving_heat_kernel`, applied as a theorem. The
metric flow pair is `superRicciFlowPair` (or `superRicciFlowHeatKernelPair`) of that kernel. That
theorem also makes the heat kernel unique on its domain `s < t`, so the kernels `K(x,t;·,s) dg_s`
of the pair do not depend on the choice: every kernel with the contract on every compact slab of
`I` agrees with the chosen one at `s < t` (`eq_heatKernelOverOfLocallySmooth`).

## Hypotheses

- **Smoothness.** Either local smooth extendibility `MetricFamilyLocallySmoothOn g c d` across
  every compact slab `[c, d]` of `I` (`_of_locallySmooth`), from which the closed-slab smoothness of
  the conditional forms is derived (`metricFamilySmoothOn_of_forall_locallySmooth`); or, for an
  open `I`, the closed-slab smoothness of the conditional forms alone (`_of_isOpen`, through
  `forall_metricFamilyLocallySmoothOn_of_isOpen`). At a closed endpoint of `I` local smooth
  extendibility asks for a smooth extension beyond that endpoint; this agrees with smoothness up to
  the endpoint by the Seeley extension theorem, which is not formalized.
- **The manifold** is compact, boundaryless, of positive dimension and connected. Connectedness
  is implicit in the paper: the length distance `d_{g_t}` is a metric only on a connected
  manifold.
- **Clause (2b) of Definition 7.1** (`sup I ∉ J`) is the corrected hypothesis of the conditional
  forms, unchanged: `Var_{g_t}(μ_t) ≤ V r² + H_n (sup I - t)` for `t < sup I` (`hleft`), or, when
  `sup I ∈ I`, `Var_{g_{sup I}}(μ_{sup I}) ≤ V r²` (`_of_sSup_mem`), or the literal
  `limsup_{t ↗ sup I} Var_{g_t}(μ_t) ≤ V r²` (`_of_limsup`). It is necessary
  (`superRicciFlowPair_compactnessBounds_iff_of_locallySmooth`); see
  `SuperRicciFlowCompactnessClass` for the counterexample to the printed statement, and
  `SuperRicciFlowCompactness` for why Corollary 7.5 needs it uniformly in `i`.
- For an open bounded `I`, `sup I ∉ I`, so the forms with a greatest time do not arise there.

## Main statements

- `superRicciFlowPair_compactnessBounds_of_locallySmooth`, `…_of_sSup_mem_of_locallySmooth`,
  `…_of_limsup_of_locallySmooth`, `…_iff_of_locallySmooth`, `…_of_isOpen`: journal Lemma 7.3 at
  the level of pairs; `ofPair_superRicciFlowPair_mem_compactnessClass_of_locallySmooth` and
  `…_of_sSup_mem_of_locallySmooth` at the level of classes.
- `superRicciFlowHeatKernelPair_compactnessBounds_of_locallySmooth`,
  `ofPair_superRicciFlowHeatKernelPair_mem_compactnessClass_of_locallySmooth`: the "in particular"
  assertion, membership in `𝔽_I^{*,J}(H_n)`.
- `exists_subseq_tendsto_superRicciFlowPair_of_locallySmooth`, `…_of_sSup_mem_of_locallySmooth`,
  `…_of_isOpen`, `exists_subseq_tendsto_superRicciFlowHeatKernelPair_of_locallySmooth`: journal
  Corollary 7.5.
-/

open Set Filter MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

section Lemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [IM.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric IM M} {I : Set ℝ}

attribute [local instance] borelOf

section LocallySmooth

variable (hI : I.OrdConnected)
  (hloc : ∀ c ∈ I, ∀ d ∈ I, c ≤ d → MetricFamilyLocallySmoothOn g c d)
  (hsrf : IsSuperRicciFlowOn g (interior I))
  (μ : I → ProbabilityMeasure M) (v : ℝ → M → ℝ) (hv0 : ∀ t ∈ I, ∀ x, 0 ≤ v t x)
  (hμ : ∀ t : I, (μ t : Measure M) =
    (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x)))
  (hv : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn g s t v)

/-- **Journal Lemma 7.3, unconditional.** Let `g` be a super Ricci flow over the order-connected
`I` on a compact connected boundaryless `n`-manifold, locally smoothly extendible across every
compact slab of `I`, let `μ_t = v_t dg_t` for a solution `v ≥ 0` of the conjugate heat equation,
and let `J ⊆ I`. Assume
- if `sup I ∈ J`: `(M, d_{g_{sup I}}, μ_{sup I})` obeys the variance and closed-ball mass bounds of
  `𝕄_r(V, b)`;
- if `sup I ∉ J`: `Var_{g_t}(μ_t) ≤ V r² + H_n (sup I - t)` for `t < sup I` (corrected clause (2b),
  not in the printed statement).

Then the metric flow pair of `g` and `μ`, built from the heat kernel of `g` given by the compact
evolving heat-kernel theorem, satisfies journal Definition 7.1 with `H_n = (n - 1)π²/2 + 4`. -/
theorem superRicciFlowPair_compactnessBounds_of_locallySmooth {J : Set ℝ} (hJ : J ⊆ I)
    {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hleft : sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    (superRicciFlowPair hI (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf μ v hv0 hμ
        hv).CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) V b r :=
  superRicciFlowPair_compactnessBounds hI _ _ hsrf μ v hv0 hμ hv hJ hterm hleft

/-- **Journal Lemma 7.3, unconditional, when `t_max = sup I ∈ I`.** If `sup I ∈ J`, the hypothesis
is the printed one; if `sup I ∉ J`, it is `Var_{g_{sup I}}(μ_{sup I}) ≤ V r²`. -/
theorem superRicciFlowPair_compactnessBounds_of_sSup_mem_of_locallySmooth (hT : sSup I ∈ I)
    {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : sSup I ∈ J → Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hT⟩) r V b)
    (hvar : sSup I ∉ J → metricVariance (X := RiemannianSlice (g (sSup I)))
      (μ ⟨sSup I, hT⟩ : Measure M) (μ ⟨sSup I, hT⟩ : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (superRicciFlowPair hI (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf μ v hv0 hμ
        hv).CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) V b r :=
  superRicciFlowPair_compactnessBounds_of_sSup_mem hI _ _ hsrf μ v hv0 hμ hv hT hJ hterm hvar

/-- **Journal Lemma 7.3, unconditional, with the literal clause (2b)**:
`limsup_{t ↗ sup I} Var_{g_t}(μ_t) ≤ V r²` along the times of `I` when `sup I ∉ J`. -/
theorem superRicciFlowPair_compactnessBounds_of_limsup_of_locallySmooth {J : Set ℝ}
    (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hlim : sSup I ∉ J → (comap (Subtype.val : I → ℝ) (𝓝[<] sSup I)).limsup
      (fun t : I => metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M)
        (μ t : Measure M)) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (superRicciFlowPair hI (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf μ v hv0 hμ
        hv).CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) V b r :=
  superRicciFlowPair_compactnessBounds_of_limsup hI _ _ hsrf μ v hv0 hμ hv hJ hterm hlim

/-- **Journal Lemma 7.3, unconditional, corrected form, as an equivalence.** For `I` bounded
above, the pair satisfies journal Definition 7.1 exactly when the terminal bounds hold if
`sup I ∈ J`, and `Var_{g_t}(μ_t) ≤ V r² + H_n (sup I - t)` for `t < sup I` if `sup I ∉ J`. So the
corrected clause (2b) cannot be dropped. -/
theorem superRicciFlowPair_compactnessBounds_iff_of_locallySmooth (hbdd : BddAbove I)
    {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} :
    (superRicciFlowPair hI (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf μ v hv0 hμ
        hv).CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) V b r ↔
      (∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
        (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b) ∧
      (sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
        metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
          ENNReal.ofReal ((V : ℝ) * r ^ 2 +
            (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :=
  superRicciFlowPair_compactnessBounds_iff hI _ _ hsrf μ v hv0 hμ hv hbdd hJ

/-- **Journal Lemma 7.3, unconditional, class membership.** Under the hypotheses of
`superRicciFlowPair_compactnessBounds_of_locallySmooth`, the class of the pair lies in
`𝔽_I^J(H_n, V, b, r)`. -/
theorem ofPair_superRicciFlowPair_mem_compactnessClass_of_locallySmooth {J : Set ℝ}
    (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hleft : sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    MetricFlowPairSpace.ofPair (superRicciFlowPair hI
      (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf μ v hv0 hμ
        hv) hJ ∈
      MetricFlowPairSpace.compactnessClass I J (bamlerHn (Module.finrank ℝ E)) V b r :=
  ofPair_superRicciFlowPair_mem_compactnessClass hI _ _ hsrf μ v hv0 hμ hv hJ hterm hleft

/-- **Journal Lemma 7.3, unconditional, when `t_max = sup I ∈ I`, class membership.** -/
theorem ofPair_superRicciFlowPair_mem_compactnessClass_of_sSup_mem_of_locallySmooth
    (hT : sSup I ∈ I) {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : sSup I ∈ J → Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hT⟩) r V b)
    (hvar : sSup I ∉ J → metricVariance (X := RiemannianSlice (g (sSup I)))
      (μ ⟨sSup I, hT⟩ : Measure M) (μ ⟨sSup I, hT⟩ : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    MetricFlowPairSpace.ofPair (superRicciFlowPair hI
      (metricFamilySmoothOn_of_forall_locallySmooth hloc)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf μ v hv0 hμ
        hv) hJ ∈
      MetricFlowPairSpace.compactnessClass I J (bamlerHn (Module.finrank ℝ E)) V b r :=
  ofPair_superRicciFlowPair_mem_compactnessClass_of_sSup_mem hI _ _ hsrf μ v hv0 hμ hv hT hJ
    hterm hvar

end LocallySmooth

section IsOpen

variable (hI : I.OrdConnected) (hIo : IsOpen I)
  (hg : ∀ c ∈ I, ∀ d ∈ I, ∀ hcd : c ≤ d,
    MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hsrf : IsSuperRicciFlowOn g (interior I))
  (μ : I → ProbabilityMeasure M) (v : ℝ → M → ℝ) (hv0 : ∀ t ∈ I, ∀ x, 0 ≤ v t x)
  (hμ : ∀ t : I, (μ t : Measure M) =
    (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x)))
  (hv : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn g s t v)

/-- **Journal Lemma 7.3 over an open set of times, with the smoothness hypothesis of the
conditional form only.** On an open order-connected `I`, closed-slab smoothness on every compact
slab gives local smooth extendibility, so no heat-kernel hypothesis remains: under the corrected
hypotheses of Lemma 7.3 the pair of the heat kernel given by the compact evolving heat-kernel
theorem satisfies journal Definition 7.1. -/
theorem superRicciFlowPair_compactnessBounds_of_isOpen {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0}
    {b : ℝ → ℝ} {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hleft : sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    (superRicciFlowPair hI hg (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI
      (forall_metricFamilyLocallySmoothOn_of_isOpen hIo hI hg)) hsrf μ v hv0 hμ
        hv).CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) V b r :=
  superRicciFlowPair_compactnessBounds hI hg _ hsrf μ v hv0 hμ hv hJ hterm hleft

end IsOpen

section HeatKernel

variable (hI : I.OrdConnected)
  (hloc : ∀ c ∈ I, ∀ d ∈ I, c ≤ d → MetricFamilyLocallySmoothOn g c d)
  (hsrf : IsSuperRicciFlowOn g (interior I))

/-- **Journal Lemma 7.3, "in particular", unconditional.** For a greatest time `T` of `I` and
`x₀ ∈ M`, the conjugate heat kernel pair based at `(x₀, T)`, for the heat kernel given by the
compact evolving heat-kernel theorem, satisfies journal Definition 7.1 with `H_n` and `V = 0`, for
every `J ⊆ I`, `r ≥ 0` and `b ≤ 1` on `(0, 1]`, and its slice at `T` is a single point. -/
theorem superRicciFlowHeatKernelPair_compactnessBounds_of_locallySmooth {T : ℝ}
    (hT : IsGreatest I T) (x₀ : M) {J : Set ℝ} (hJ : J ⊆ I) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    (superRicciFlowHeatKernelPair hI (metricFamilySmoothOn_of_forall_locallySmooth hloc)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf hT
        x₀).CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 b r ∧
      (superRicciFlowHeatKernelPair hI (metricFamilySmoothOn_of_forall_locallySmooth hloc)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf hT
        x₀).HasSingletonSlice T :=
  ⟨superRicciFlowHeatKernelPair_compactnessBounds hI _ _ hsrf hT x₀ hJ hr hb,
    superRicciFlowHeatKernelPair_hasSingletonSlice hI _ _ hsrf hT x₀⟩

/-- **Journal Lemma 7.3, "in particular", unconditional, class membership.** The class of the
conjugate heat kernel pair lies in `𝔽_I^J(H_n, 0, b, r)`, and when `T ∈ J` it has a single-point
slice at `T`, so it lies in `𝔽_I^{*,J}(H_n)`. -/
theorem ofPair_superRicciFlowHeatKernelPair_mem_compactnessClass_of_locallySmooth {T : ℝ}
    (hT : IsGreatest I T) (x₀ : M) {J : Set ℝ} (hJ : J ⊆ I) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    MetricFlowPairSpace.ofPair (superRicciFlowHeatKernelPair hI
        (metricFamilySmoothOn_of_forall_locallySmooth hloc)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf hT x₀) hJ ∈
        MetricFlowPairSpace.compactnessClass I J (bamlerHn (Module.finrank ℝ E)) 0 b r ∧
      ∀ hTJ : T ∈ J, (MetricFlowPairSpace.ofPair (superRicciFlowHeatKernelPair hI
        (metricFamilySmoothOn_of_forall_locallySmooth hloc)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g hI hloc) hsrf hT x₀)
          hJ).HasSingletonSlice T hTJ :=
  ofPair_superRicciFlowHeatKernelPair_mem_compactnessClass hI _ _ hsrf hT x₀ hJ hr hb

end HeatKernel

end Lemma

section Corollary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold IM ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric IM (M i)} {I : Set ℝ}

attribute [local instance] borelOf

/-- **Journal Corollary 7.5, unconditional.** Let `g^i` be super Ricci flows over the finite
interval `I` on compact connected boundaryless `n`-manifolds `M^i`, each locally smoothly
extendible across every compact slab of `I`, let `μ^i_t = v^i_t dg^i_t` for solutions `v^i ≥ 0` of
the conjugate heat equation, let `J ⊆ I` be finite, `r > 0` and `b > 0` on `(0, 1]`, and assume
the corrected hypotheses of journal Lemma 7.3 uniformly in `i`. Then a subsequence of the classes
of the metric flow pairs, built from the heat kernels given by the compact evolving heat-kernel
theorem, converges in `(𝔽_I^J, d_𝔽^J)` to a class of `𝔽_I^J(H_n, V, b, r)`. -/
theorem exists_subseq_tendsto_superRicciFlowPair_of_locallySmooth (hI : I.OrdConnected)
    (hvol : volume I ≠ (∞ : ℝ≥0∞)) {J : Set ℝ} (hJI : J ⊆ I) (hJ : J.Finite) {V : ℝ≥0} {b : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ)
    (hloc : ∀ i, ∀ c ∈ I, ∀ d ∈ I, c ≤ d → MetricFamilyLocallySmoothOn (g i) c d)
    (hsrf : ∀ i, IsSuperRicciFlowOn (g i) (interior I))
    (μ : ∀ i, I → ProbabilityMeasure (M i)) (v : ∀ i, ℝ → M i → ℝ)
    (hv0 : ∀ i, ∀ t ∈ I, ∀ x, 0 ≤ v i t x)
    (hμ : ∀ i, ∀ t : I, (μ i t : Measure (M i)) =
      (sliceVolume (g i) t).withDensity (fun x => ENNReal.ofReal (v i t x)))
    (hv : ∀ i, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn (g i) s t (v i))
    (hterm : ∀ i, ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g i (sSup I))) (μ i ⟨sSup I, hJI hT⟩) r V b)
    (hleft : ∀ i, sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g i t)) (μ i t : Measure (M i))
          (μ i t : Measure (M i)) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) V b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowPair hI
          (metricFamilySmoothOn_of_forall_locallySmooth (hloc (φ i)))
          (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (φ i)) hI (hloc (φ i)))
          (hsrf (φ i)) (μ (φ i)) (v (φ i)) (hv0 (φ i)) (hμ (φ i)) (hv (φ i))) hJI)
          atTop (𝓝 q) :=
  exists_subseq_tendsto_superRicciFlowPair hI hvol hJI hJ hr hb
    (fun i => metricFamilySmoothOn_of_forall_locallySmooth (hloc i))
    (fun i => forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g i) hI (hloc i))
    hsrf μ v hv0 hμ hv hterm hleft

/-- **Journal Corollary 7.5, unconditional, when `t_max = sup I ∈ I`.** As
`exists_subseq_tendsto_superRicciFlowPair_of_locallySmooth`, with the hypothesis for `sup I ∉ J`
replaced by `Var_{g^i_{sup I}}(μ^i_{sup I}) ≤ V r²` for every `i`. -/
theorem exists_subseq_tendsto_superRicciFlowPair_of_sSup_mem_of_locallySmooth
    (hI : I.OrdConnected) (hvol : volume I ≠ (∞ : ℝ≥0∞)) (hT : sSup I ∈ I) {J : Set ℝ}
    (hJI : J ⊆ I) (hJ : J.Finite) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ)
    (hloc : ∀ i, ∀ c ∈ I, ∀ d ∈ I, c ≤ d → MetricFamilyLocallySmoothOn (g i) c d)
    (hsrf : ∀ i, IsSuperRicciFlowOn (g i) (interior I))
    (μ : ∀ i, I → ProbabilityMeasure (M i)) (v : ∀ i, ℝ → M i → ℝ)
    (hv0 : ∀ i, ∀ t ∈ I, ∀ x, 0 ≤ v i t x)
    (hμ : ∀ i, ∀ t : I, (μ i t : Measure (M i)) =
      (sliceVolume (g i) t).withDensity (fun x => ENNReal.ofReal (v i t x)))
    (hv : ∀ i, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn (g i) s t (v i))
    (hterm : ∀ i, sSup I ∈ J → Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g i (sSup I))) (μ i ⟨sSup I, hT⟩) r V b)
    (hvar : ∀ i, sSup I ∉ J → metricVariance (X := RiemannianSlice (g i (sSup I)))
      (μ i ⟨sSup I, hT⟩ : Measure (M i)) (μ i ⟨sSup I, hT⟩ : Measure (M i)) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) V b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowPair hI
          (metricFamilySmoothOn_of_forall_locallySmooth (hloc (φ i)))
          (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (φ i)) hI (hloc (φ i)))
          (hsrf (φ i)) (μ (φ i)) (v (φ i)) (hv0 (φ i)) (hμ (φ i)) (hv (φ i))) hJI)
          atTop (𝓝 q) :=
  exists_subseq_tendsto_superRicciFlowPair_of_sSup_mem hI hvol hT hJI hJ hr hb
    (fun i => metricFamilySmoothOn_of_forall_locallySmooth (hloc i))
    (fun i => forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g i) hI (hloc i))
    hsrf μ v hv0 hμ hv hterm hvar

/-- **Journal Corollary 7.5 over an open finite interval, with the smoothness hypothesis of the
conditional form only.** On an open `I`, closed-slab smoothness of each `g^i` on every compact
slab suffices; the heat kernels come from the compact evolving heat-kernel theorem. -/
theorem exists_subseq_tendsto_superRicciFlowPair_of_isOpen (hI : I.OrdConnected)
    (hIo : IsOpen I) (hvol : volume I ≠ (∞ : ℝ≥0∞)) {J : Set ℝ} (hJI : J ⊆ I) (hJ : J.Finite)
    {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ)
    (hg : ∀ i, ∀ c ∈ I, ∀ d ∈ I, ∀ hcd : c ≤ d,
      MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) (g i))
    (hsrf : ∀ i, IsSuperRicciFlowOn (g i) (interior I))
    (μ : ∀ i, I → ProbabilityMeasure (M i)) (v : ∀ i, ℝ → M i → ℝ)
    (hv0 : ∀ i, ∀ t ∈ I, ∀ x, 0 ≤ v i t x)
    (hμ : ∀ i, ∀ t : I, (μ i t : Measure (M i)) =
      (sliceVolume (g i) t).withDensity (fun x => ENNReal.ofReal (v i t x)))
    (hv : ∀ i, ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn (g i) s t (v i))
    (hterm : ∀ i, ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g i (sSup I))) (μ i ⟨sSup I, hJI hT⟩) r V b)
    (hleft : ∀ i, sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g i t)) (μ i t : Measure (M i))
          (μ i t : Measure (M i)) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) V b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowPair hI (hg (φ i))
          (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (φ i)) hI
            (forall_metricFamilyLocallySmoothOn_of_isOpen hIo hI (hg (φ i))))
          (hsrf (φ i)) (μ (φ i)) (v (φ i)) (hv0 (φ i)) (hμ (φ i)) (hv (φ i))) hJI)
          atTop (𝓝 q) :=
  exists_subseq_tendsto_superRicciFlowPair hI hvol hJI hJ hr hb hg
    (fun i => forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g i) hI
      (forall_metricFamilyLocallySmoothOn_of_isOpen hIo hI (hg i)))
    hsrf μ v hv0 hμ hv hterm hleft

/-- **Journal Corollary 7.5 for conjugate heat kernels, unconditional.** If `T` is the greatest
time of the finite interval `I` and `x^i ∈ M^i`, a subsequence of the classes of the conjugate heat
kernel pairs based at `(x^i, T)`, for the heat kernels given by the compact evolving heat-kernel
theorem, converges in `(𝔽_I^J, d_𝔽^J)` to a class of `𝔽_I^J(H_n, 0, b, r)`, for finite `J ⊆ I`,
`r > 0` and `0 < b ≤ 1` on `(0, 1]`. No variance hypothesis is needed. -/
theorem exists_subseq_tendsto_superRicciFlowHeatKernelPair_of_locallySmooth
    (hI : I.OrdConnected) (hvol : volume I ≠ (∞ : ℝ≥0∞)) {T : ℝ} (hT : IsGreatest I T)
    {J : Set ℝ} (hJI : J ⊆ I) (hJ : J.Finite) {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ ∧ b δ ≤ 1)
    (hloc : ∀ i, ∀ c ∈ I, ∀ d ∈ I, c ≤ d → MetricFamilyLocallySmoothOn (g i) c d)
    (hsrf : ∀ i, IsSuperRicciFlowOn (g i) (interior I)) (x₀ : ∀ i, M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ q ∈ MetricFlowPairSpace.compactnessClass.{u} I J (bamlerHn (Module.finrank ℝ E)) 0 b r,
        Tendsto (fun i => MetricFlowPairSpace.ofPair (superRicciFlowHeatKernelPair hI
          (metricFamilySmoothOn_of_forall_locallySmooth (hloc (φ i)))
          (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (φ i)) hI (hloc (φ i)))
          (hsrf (φ i)) hT (x₀ (φ i))) hJI) atTop (𝓝 q) :=
  exists_subseq_tendsto_superRicciFlowHeatKernelPair hI hvol hT hJI hJ hr hb
    (fun i => metricFamilySmoothOn_of_forall_locallySmooth (hloc i))
    (fun i => forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g i) hI (hloc i))
    hsrf x₀

end Corollary

end Bamler.SmoothFlow

end
