/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingIntervalHeat

/-!
# Journal Lemma 7.3: super Ricci flows represent classes of `𝔽_I^J(H_n, V, b, r)`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 7.3
(arXiv 2008.09298v2, `Lem_superRF_FHVBr`). Let `(M, (g_t)_{t ∈ I})` be a super Ricci flow on a
compact connected boundaryless `n`-manifold, `n = dim E ≥ 1`, over an order-connected set of times
`I`, and let `μ_t = v_t dg_t` for a solution `v ≥ 0` of the conjugate heat equation. The
hypotheses on `g` are those of journal Theorem 3.36 over `I`
(`evolvingMetricFlowOfSuperRicciFlowOn`): `g` is smooth and the kernel `K` satisfies the evolving
heat-kernel contract on every compact slab of `I`, and `∂ₜg ≥ -2 Ric` at interior times. Those
of `v` are those of the conjugate-heat-flow correspondence
(`evolvingIntervalConjugateHeatFlowOfDensity`). The forms
`exists_superRicciFlowPair_compactnessBounds` and
`exists_superRicciFlowHeatKernelPair_compactnessBounds` assume only heat-kernel existence on
compact slabs (`CompactEvolvingHeatKernelConclusion`) instead of a kernel.

`superRicciFlowPair` is the metric flow pair: the metric flow of journal Theorem 3.36 with every
slice restricted to `supp μ_t` (`MetricFlowPair.ofConjugateHeatFlowSupport`). Its kernels are
`K(x,t;·,s) dg_s` and its probabilities are `v_t dg_t` (`superRicciFlowPair_map_kernel`,
`superRicciFlowPair_map_probability`). Before the last time `μ_t` has full support, because
`K > 0` and `dg_t` charges open sets (`conjugateHeat_support_eq_univ_of_lt`), so these slices are
the whole Riemannian slices (`superRicciFlowPairSliceIsometry`). Only the slice at
`t_max = sup I ∈ I` may be proper: it is `supp μ_{t_max}`, the support convention under which
Lemma 7.3 asserts `(M, d_{g_{t_max}}, v dg_{t_max}) ∈ 𝕄_r(V, b)`.

## Readings of the printed statement, and deviations

- **Clause (2b) of Definition 7.1** (`t_max ∉ J`). The printed lemma assumes nothing when
  `t_max ∉ J`, but Definition 7.1(2b) requires `limsup_{t ↗ t_max} Var(μ_t) ≤ V r²`.
  - *Literal reading* (`V`, `r`, `b` arbitrary, as quantified in the statement): the printed lemma
    is false. For the static flat circle with the normalized volume (constant density, a solution
    of the conjugate heat equation) and `V = 0`, the variance is a positive constant, so the class
    is not in `𝔽_I^J(H_1, 0, b, r)` whenever `t_max ∉ J`: for `I = [0, 1)` (`t_max ∉ I`) as well
    as for `I = [a, t_max]` with `J = ∅`.
  - *Charitable reading* (`V` chosen depending on the data): if `t_max ∈ I`, the lemma holds with
    `V = Var_{g_{t_max}}(μ_{t_max}) / r²` (`superRicciFlowPair_compactnessBounds_of_sSup_mem`; if
    moreover `t_max ∈ J` the printed hypothesis already bounds this variance). It fails only for
    flows over `I ∌ t_max` whose variance blows up at `t_max`. Example (a remark, not formalized):
    on the circle, `g_t = (t_max - t)⁻¹ g_flat`, `t ∈ [a, t_max)`, is a super Ricci flow
    (`∂ₜ g ≥ 0 = -2 Ric`), the normalized volume solves its conjugate heat equation, and its
    variance is a constant multiple of `(t_max - t)⁻¹`, which tends to `∞`.

  Here clause (2b) is the hypothesis `Var_{g_t}(μ_t) ≤ V r² + H_n (t_max - t)` for `t < t_max`.
  It is equivalent to (2b) (`superRicciFlowPair_compactnessBounds_iff`), also at the level of
  classes (`ofPair_superRicciFlowPair_mem_compactnessClass_iff`). The literal form
  `limsup_{t ↗ t_max, t ∈ I} Var_{g_t}(μ_t) ≤ V r²` is
  `superRicciFlowPair_compactnessBounds_of_limsup`
  (`superRicciFlowPair_compactnessBounds_iff_limsup`). If `t_max ∈ I`, the hypothesis follows from
  `Var_{g_{t_max}}(μ_{t_max}) ≤ V r²` (`superRicciFlowPair_compactnessBounds_of_sSup_mem`,
  `ofPair_superRicciFlowPair_mem_compactnessClass_of_sSup_mem`).
- **The terminal metric measure space** is restricted to its support, as above. The
  hypothesis on it is the closed-ball formulation of `𝕄_r(V, b)` used in Definition 7.1, which is
  invariant under passing to the support (`Compactness.hasVarianceMassBounds_onSupport`).
- The order-connectedness of `I` is used; `sup I < ∞` is not needed for this direction (all
  conditions refer to `sSup I`), and it follows from the hypotheses of Corollary 7.5.
- The "in particular" assertion needs a greatest time `T` of `I`, `b ≤ 1` and `r ≥ 0`
  (`superRicciFlowHeatKernelPair_compactnessBounds`).

Corollary 7.5 is in `SuperRicciFlowCompactness`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval MetricFamilySmoothOn)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [IM.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric IM M} {K : KernelFunction M} {I : Set ℝ}

attribute [local instance] borelOf

variable (hI : I.OrdConnected)
  (hg : ∀ c ∈ I, ∀ d ∈ I, ∀ hcd : c ≤ d,
    MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ I, ∀ d ∈ I, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior I))

section Support

/-- **Strictly backward rows have full support.** For `s < t` in `I`, the row
`K(x,t;·,s) dg_s` of the metric flow of journal Theorem 3.36 charges every open set, since
`K > 0` and the Riemannian volume charges open sets. Hence the intrinsic support of the slice at
`s` is all of `M`. -/
theorem sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ {s t : I} (hst : s < t) :
    (evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf).sliceSupport s = univ := by
  have := borelSpace_borelOf M
  have : (sliceVolume g s).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  obtain ⟨x⟩ : Nonempty M := inferInstance
  rw [MetricFlow.sliceSupport_eq_kernel_support _ s t hst x]
  refine eq_univ_of_forall fun y => (Measure.mem_support_iff_forall y).mpr fun U hU => ?_
  rw [evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply hI hg hK hsrf hst x U]
  have hmeas : Measurable fun z => ENNReal.ofReal (K x t z s) :=
    ENNReal.measurable_ofReal.comp
      (((isReproducingDensity_of_forall_isEvolvingHeatKernel hK).measurable s s.2 t t.2
        hst).comp measurable_prodMk_left)
  have hsupp : Function.support (fun z => ENNReal.ofReal (K x t z s)) = univ :=
    eq_univ_of_forall fun z => (ENNReal.ofReal_pos.mpr
      ((hK s s.2 t t.2 hst.le).positive s t le_rfl hst le_rfl x z)).ne'
  rw [lintegral_pos_iff_support hmeas, hsupp]
  have hUpos : 0 < sliceVolume g s (U : Set M) :=
    Measure.measure_pos_of_mem_nhds (X := M) (sliceVolume g s) (x := (y : M)) hU
  exact hUpos.trans_eq (Measure.restrict_apply_univ _).symm

variable (μ : I → ProbabilityMeasure M) (v : ℝ → M → ℝ) (hv0 : ∀ t ∈ I, ∀ x, 0 ≤ v t x)
  (hμ : ∀ t : I, (μ t : Measure M) =
    (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x)))
  (hv : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn g s t v)

include hI hg hK hsrf hv0 hμ hv in
/-- **Full support before the last time.** If `μ_t = v_t dg_t` for a conjugate heat solution
`v ≥ 0` and `s < t` in `I`, then `supp μ_s = M`. -/
theorem conjugateHeat_support_eq_univ_of_lt {s t : I} (hst : s < t) :
    (μ s : Measure M).support = univ := by
  have h := MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _
    (evolvingIntervalConjugateHeatFlowOfDensity hI hg hK hsrf μ v hv0 hμ hv) s t hst
  rw [sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ hI hg hK hsrf hst] at h
  exact h

end Support

section General

variable (μ : I → ProbabilityMeasure M) (v : ℝ → M → ℝ) (hv0 : ∀ t ∈ I, ∀ x, 0 ≤ v t x)
  (hμ : ∀ t : I, (μ t : Measure M) =
    (sliceVolume g t).withDensity (fun x => ENNReal.ofReal (v t x)))
  (hv : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsConjugateHeatOn g s t v)

/-- **The metric flow pair of journal Lemma 7.3.** The metric flow of the super Ricci flow `g`
over `I` (journal Theorem 3.36) with the conjugate heat flow `μ_t = v_t dg_t`, every slice
restricted to `supp μ_t`. The slice at `t` is `supp μ_t ⊆ (M, d_{g_t})`, which is all of `M`
before the last time (`superRicciFlowPairSliceIsometry`); its kernels are `K(x,t;·,s) dg_s` and its
probabilities are `μ_t`. It is defined at every time of `I`. -/
abbrev superRicciFlowPair : MetricFlowPair.{u} I :=
  MetricFlowPair.ofConjugateHeatFlowSupport
    (evolvingIntervalConjugateHeatFlowOfDensity hI hg hK hsrf μ v hv0 hμ hv)

/-- The slices of `superRicciFlowPair` are the supports of `μ_t` in the Riemannian slices. -/
theorem superRicciFlowPair_slice (t : I) :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).flow.Slice t =
      ↥(μ t : Measure M).support :=
  rfl

/-- **Before the last time the slice is the whole Riemannian slice** `(M, d_{g_t})`. -/
noncomputable def superRicciFlowPairSliceIsometry {s : I} (t : I) (hst : s < t) :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).flow.Slice s ≃ᵢ RiemannianSlice (g s) :=
  MetricFlowPair.ofConjugateHeatFlowSupportSliceIsometry _ s
    (conjugateHeat_support_eq_univ_of_lt hI hg hK hsrf μ v hv0 hμ hv hst)

/-- The underlying map of `superRicciFlowPairSliceIsometry` is the inclusion. -/
theorem superRicciFlowPairSliceIsometry_apply {s : I} (t : I) (hst : s < t)
    (x : (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).flow.Slice s) :
    superRicciFlowPairSliceIsometry hI hg hK hsrf μ v hv0 hμ hv t hst x = x.val :=
  rfl

/-- **The kernels are the conjugate heat kernels** `K(x,t;·,s) dg_s`, for `s < t`. -/
theorem superRicciFlowPair_map_kernel {s t : I} (hst : s < t)
    (x : (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).flow.Slice t) (A : Set M) :
    ((superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).flow.kernel s t hst.le x).map
        Subtype.val A =
      ∫⁻ y in A, ENNReal.ofReal (K x.val t y s) ∂sliceVolume g s := by
  rw [MetricFlowPair.ofConjugateHeatFlowSupport_map_kernel]
  exact evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply hI hg hK hsrf hst x.val A

/-- **The probabilities are the given measures** `μ_t = v_t dg_t`. -/
theorem superRicciFlowPair_map_probability (t : I) :
    ((superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).conjugate.probability t :
        Measure ((superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).flow.Slice t)).map
        Subtype.val =
      (μ t : Measure M) :=
  MetricFlowPair.ofConjugateHeatFlowSupport_map_probability _ t

/-- The variance of the pair is the variance of `μ_t` for the length distance of `g_t`. -/
theorem superRicciFlowPair_variance (t : I) :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).conjugate.variance t =
      metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) :=
  MetricFlowPair.ofConjugateHeatFlowSupport_variance _ t

/-- **Journal Lemma 7.3, with clause (2b) as a hypothesis.** Let `g` be a super Ricci flow over
the order-connected `I` on a compact connected boundaryless `n`-manifold (hypotheses of journal
Theorem 3.36 over `I`), let `μ_t = v_t dg_t` for a solution `v ≥ 0` of the conjugate heat
equation, and let `J ⊆ I`. Assume
- if `sup I ∈ J`: `(M, d_{g_{sup I}}, μ_{sup I})` obeys the variance and closed-ball mass bounds of
  `𝕄_r(V, b)`;
- if `sup I ∉ J`: `Var_{g_t}(μ_t) ≤ V r² + H_n (sup I - t)` for `t < sup I` (not in the printed
  statement; necessary by `superRicciFlowPair_compactnessBounds_iff`).

Then `superRicciFlowPair` satisfies the conditions of journal Definition 7.1 with
`H_n = (n - 1)π²/2 + 4`. -/
theorem superRicciFlowPair_compactnessBounds {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ}
    {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hleft : sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).CompactnessBounds J
      (bamlerHn (Module.finrank ℝ E)) V b r :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport _ hJ
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hI hg hK hsrf) hterm hleft

/-- **Journal Lemma 7.3, corrected form, as an equivalence.** For `I` bounded above,
`superRicciFlowPair` satisfies journal Definition 7.1 exactly when the terminal bounds hold if
`sup I ∈ J`, and `Var_{g_t}(μ_t) ≤ V r² + H_n (sup I - t)` for `t < sup I` if `sup I ∉ J`. -/
theorem superRicciFlowPair_compactnessBounds_iff (hbdd : BddAbove I) {J : Set ℝ} (hJ : J ⊆ I)
    {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).CompactnessBounds J
        (bamlerHn (Module.finrank ℝ E)) V b r ↔
      (∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
        (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b) ∧
      (sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
        metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
          ENNReal.ofReal ((V : ℝ) * r ^ 2 +
            (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_iff _ hI hbdd hJ
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hI hg hK hsrf)

/-- **Journal Lemma 7.3 with the literal clause (2b).** If the terminal bounds hold when
`sup I ∈ J`, and `limsup_{t ↗ sup I} Var_{g_t}(μ_t) ≤ V r²` along the times `t ∈ I`, `t < sup I`,
when `sup I ∉ J`, then `superRicciFlowPair` satisfies journal Definition 7.1. -/
theorem superRicciFlowPair_compactnessBounds_of_limsup {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0}
    {b : ℝ → ℝ} {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hlim : sSup I ∉ J → (comap (Subtype.val : I → ℝ) (𝓝[<] sSup I)).limsup
      (fun t : I => metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M)
        (μ t : Measure M)) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).CompactnessBounds J
      (bamlerHn (Module.finrank ℝ E)) V b r :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_of_leftVarianceLimsup _ hJ
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hI hg hK hsrf) hterm hlim

/-- **Journal Lemma 7.3 with the literal clause (2b), as an equivalence.** `superRicciFlowPair`
satisfies journal Definition 7.1 exactly when the terminal bounds hold if `sup I ∈ J`, and
`limsup_{t ↗ sup I} Var_{g_t}(μ_t) ≤ V r²` along the times of `I` if `sup I ∉ J`. -/
theorem superRicciFlowPair_compactnessBounds_iff_limsup {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0}
    {b : ℝ → ℝ} {r : ℝ} :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).CompactnessBounds J
        (bamlerHn (Module.finrank ℝ E)) V b r ↔
      (∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
        (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b) ∧
      (sSup I ∉ J → (comap (Subtype.val : I → ℝ) (𝓝[<] sSup I)).limsup
        (fun t : I => metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M)
          (μ t : Measure M)) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_iff_leftVarianceLimsup _ hJ
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hI hg hK hsrf)

include hI hg hK hsrf hv0 hμ hv in
/-- **Variance propagation from the last time** (journal Proposition 3.23 with Theorem 3.36(B)).
If `sup I ∈ I` and `Var_{g_{sup I}}(μ_{sup I}) ≤ B`, then `Var_{g_t}(μ_t) ≤ B + H_n (sup I - t)`
for every `t < sup I`. -/
theorem conjugateHeat_metricVariance_le_of_sSup_mem (hT : sSup I ∈ I) {B : ℝ} (hB : 0 ≤ B)
    (hvar : metricVariance (X := RiemannianSlice (g (sSup I)))
      (μ ⟨sSup I, hT⟩ : Measure M) (μ ⟨sSup I, hT⟩ : Measure M) ≤ ENNReal.ofReal B)
    (t : I) (ht : (t : ℝ) < sSup I) :
    metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
      ENNReal.ofReal (B + (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t)) :=
  (evolvingIntervalConjugateHeatFlowOfDensity hI hg hK hsrf μ v hv0 hμ hv).variance_le_of_sSup_mem
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hI hg hK hsrf) hT hB hvar t ht

/-- **Journal Lemma 7.3 when `t_max = sup I ∈ I`.** If `sup I ∈ J`, the hypothesis is the printed
one: `(M, d_{g_{t_max}}, μ_{t_max})` obeys the bounds of `𝕄_r(V, b)`. If `sup I ∉ J`, it is
`Var_{g_{t_max}}(μ_{t_max}) ≤ V r²`, from which clause (2b) follows by `H_n`-concentration. -/
theorem superRicciFlowPair_compactnessBounds_of_sSup_mem (hT : sSup I ∈ I) {J : Set ℝ}
    (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : sSup I ∈ J → Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hT⟩) r V b)
    (hvar : sSup I ∉ J → metricVariance (X := RiemannianSlice (g (sSup I)))
      (μ ⟨sSup I, hT⟩ : Measure M) (μ ⟨sSup I, hT⟩ : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv).CompactnessBounds J
      (bamlerHn (Module.finrank ℝ E)) V b r :=
  superRicciFlowPair_compactnessBounds hI hg hK hsrf μ v hv0 hμ hv hJ hterm fun hTJ =>
    conjugateHeat_metricVariance_le_of_sSup_mem hI hg hK hsrf μ v hv0 hμ hv hT
      (mul_nonneg V.property (sq_nonneg r)) (hvar hTJ)

/-- **Journal Lemma 7.3, class membership.** Under the hypotheses of
`superRicciFlowPair_compactnessBounds`, the class of `superRicciFlowPair` in `𝔽_I^J` lies in
`𝔽_I^J(H_n, V, b, r)` (journal Definition 7.1). -/
theorem ofPair_superRicciFlowPair_mem_compactnessClass {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0}
    {b : ℝ → ℝ} {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hleft : sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    MetricFlowPairSpace.ofPair (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv) hJ ∈
      MetricFlowPairSpace.compactnessClass I J (bamlerHn (Module.finrank ℝ E)) V b r :=
  ⟨_, superRicciFlowPair_compactnessBounds hI hg hK hsrf μ v hv0 hμ hv hJ hterm hleft, rfl⟩

/-- **Journal Lemma 7.3 when `t_max = sup I ∈ I`, class membership.** Under the hypotheses of
`superRicciFlowPair_compactnessBounds_of_sSup_mem`, the class of `superRicciFlowPair` lies in
`𝔽_I^J(H_n, V, b, r)`. -/
theorem ofPair_superRicciFlowPair_mem_compactnessClass_of_sSup_mem (hT : sSup I ∈ I)
    {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : sSup I ∈ J → Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hT⟩) r V b)
    (hvar : sSup I ∉ J → metricVariance (X := RiemannianSlice (g (sSup I)))
      (μ ⟨sSup I, hT⟩ : Measure M) (μ ⟨sSup I, hT⟩ : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    MetricFlowPairSpace.ofPair (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv) hJ ∈
      MetricFlowPairSpace.compactnessClass I J (bamlerHn (Module.finrank ℝ E)) V b r :=
  ⟨_, superRicciFlowPair_compactnessBounds_of_sSup_mem hI hg hK hsrf μ v hv0 hμ hv hT hJ hterm
    hvar, rfl⟩

/-- **Journal Lemma 7.3, corrected form, at the level of classes.** For `I` bounded above, the
class of `superRicciFlowPair` lies in `𝔽_I^J(H_n, V, b, r)` exactly when the terminal bounds hold if
`sup I ∈ J`, and `Var_{g_t}(μ_t) ≤ V r² + H_n (sup I - t)` for `t < sup I` if `sup I ∉ J`. In
particular, under the literal reading (`V` arbitrary), the printed lemma, which assumes nothing
when `sup I ∉ J`, fails whenever the second condition fails. -/
theorem ofPair_superRicciFlowPair_mem_compactnessClass_iff (hbdd : BddAbove I) {J : Set ℝ}
    (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} :
    MetricFlowPairSpace.ofPair (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv) hJ ∈
        MetricFlowPairSpace.compactnessClass I J (bamlerHn (Module.finrank ℝ E)) V b r ↔
      (∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
        (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b) ∧
      (sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
        metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
          ENNReal.ofReal ((V : ℝ) * r ^ 2 +
            (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :=
  (MetricFlowPairSpace.ofPair_mem_compactnessClass_iff hI hbdd
    (superRicciFlowPair hI hg hK hsrf μ v hv0 hμ hv) hJ
    (MetricFlow.IsHConcentrated.restrictSupport
      (evolvingIntervalConjugateHeatFlowOfDensity hI hg hK hsrf μ v hv0 hμ hv)
      (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hI hg hK hsrf))).trans
    (superRicciFlowPair_compactnessBounds_iff hI hg hK hsrf μ v hv0 hμ hv hbdd hJ)

/-- **Journal Lemma 7.3, existence form.** If `g` has a heat kernel on every compact slab of `I`
(`CompactEvolvingHeatKernelConclusion`), then one kernel `K` satisfies the evolving heat-kernel
contract on every compact slab, and under the hypotheses of `superRicciFlowPair_compactnessBounds`
its pair satisfies journal Definition 7.1. -/
theorem exists_superRicciFlowPair_compactnessBounds
    (hex : ∀ c ∈ I, ∀ d ∈ I, c ≤ d → CompactEvolvingHeatKernelConclusion g c d)
    {J : Set ℝ} (hJ : J ⊆ I) {V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hterm : ∀ hT : sSup I ∈ J, Compactness.HasVarianceMassBounds
      (X := RiemannianSlice (g (sSup I))) (μ ⟨sSup I, hJ hT⟩) r V b)
    (hleft : sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      metricVariance (X := RiemannianSlice (g t)) (μ t : Measure M) (μ t : Measure M) ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 +
          (bamlerHn (Module.finrank ℝ E) : ℝ) * (sSup I - t))) :
    ∃ (K' : KernelFunction M) (hK' : ∀ c ∈ I, ∀ d ∈ I, c ≤ d → IsEvolvingHeatKernel g c d K'),
      (superRicciFlowPair hI hg hK' hsrf μ v hv0 hμ hv).CompactnessBounds J
        (bamlerHn (Module.finrank ℝ E)) V b r := by
  obtain ⟨K', hK'⟩ := exists_isEvolvingHeatKernel_of_ordConnected hI hg fun c hc d hd hcd =>
    compactEvolvingHeatKernelConclusion_iff.mp (hex c hc d hd hcd)
  exact ⟨K', hK', superRicciFlowPair_compactnessBounds hI hg hK' hsrf μ v hv0 hμ hv hJ hterm
    hleft⟩

end General

section HeatKernel

/-- **The conjugate heat kernel pair of journal Lemma 7.3.** For a greatest time `T` of `I` and
`x₀ ∈ M`, the metric flow of journal Theorem 3.36 with the conjugate heat kernel
`ν_{x₀;s} = K(x₀,T;·,s) dg_s`, every slice restricted to the support. The slice at `T` is the
single point `x₀`. -/
abbrev superRicciFlowHeatKernelPair {T : ℝ} (hT : IsGreatest I T) (x₀ : M) :
    MetricFlowPair.{u} I :=
  MetricFlowPair.ofConjugateHeatFlowSupport
    ((evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf).conjugateHeatKernelOfGreatest hT x₀)

/-- The probabilities of the heat kernel pair are `ν_{x₀;s} = K(x₀,T;·,s) dg_s` for `s < T`. -/
theorem superRicciFlowHeatKernelPair_map_probability {T : ℝ} (hT : IsGreatest I T) (x₀ : M)
    (s : I) (hs : (s : ℝ) < T) (A : Set M) :
    ((superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).conjugate.probability s :
        Measure ((superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).flow.Slice s)).map
        Subtype.val A =
      ∫⁻ y in A, ENNReal.ofReal (K x₀ T y s) ∂sliceVolume g s := by
  have h := (MetricFlowPair.ofConjugateHeatFlowSupport_map_probability
    ((evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf).conjugateHeatKernelOfGreatest hT x₀)
    s).trans (MetricFlow.conjugateHeatKernelOfGreatest_probability
      (evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf) hT x₀ s)
  exact (congrArg (fun m => m A) h).trans
    (evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply hI hg hK hsrf (s := s) (t := ⟨T, hT.1⟩)
      hs x₀ A)

/-- The kernels of the heat kernel pair are the conjugate heat kernels `K(x,t;·,s) dg_s`. -/
theorem superRicciFlowHeatKernelPair_map_kernel {T : ℝ} (hT : IsGreatest I T) (x₀ : M)
    {s t : I} (hst : s < t)
    (x : (superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).flow.Slice t) (A : Set M) :
    ((superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).flow.kernel s t hst.le x).map
        Subtype.val A =
      ∫⁻ y in A, ENNReal.ofReal (K x.val t y s) ∂sliceVolume g s := by
  rw [MetricFlowPair.ofConjugateHeatFlowSupport_map_kernel]
  exact evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply hI hg hK hsrf hst x.val A

/-- **Before the greatest time the slices of the heat kernel pair are the whole Riemannian
slices** `(M, d_{g_s})`, since `ν_{x₀;s}` has full support. -/
noncomputable def superRicciFlowHeatKernelPairSliceIsometry {T : ℝ} (hT : IsGreatest I T)
    (x₀ : M) (s : I) (hs : (s : ℝ) < T) :
    (superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).flow.Slice s ≃ᵢ RiemannianSlice (g s) :=
  MetricFlowPair.ofConjugateHeatFlowSupportSliceIsometry _ s (by
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ s ⟨T, hT.1⟩ hs]
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ hI hg hK hsrf
      (t := ⟨T, hT.1⟩) hs)

/-- At the greatest time the probability of the heat kernel pair is the point mass `δ_{x₀}`. -/
theorem superRicciFlowHeatKernelPair_map_probability_self {T : ℝ} (hT : IsGreatest I T)
    (x₀ : M) :
    ((superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).conjugate.probability ⟨T, hT.1⟩ :
        Measure ((superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).flow.Slice
          ⟨T, hT.1⟩)).map Subtype.val =
      Measure.dirac x₀ := by
  exact (MetricFlowPair.ofConjugateHeatFlowSupport_map_probability
    ((evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf).conjugateHeatKernelOfGreatest hT x₀)
    ⟨T, hT.1⟩).trans (MetricFlow.conjugateHeatKernelOfGreatest_probability_self
      (evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf) hT x₀)

/-- **Journal Lemma 7.3, "in particular": the conjugate heat kernel pair is in `𝔽_I^{*,J}(H_n)`.**
For every `J ⊆ I`, every scale `r ≥ 0` and every `b ≤ 1` on `(0, 1]`, the pair satisfies journal
Definition 7.1 with `H_n` and `V = 0`. Its slice at `T` is a single point
(`superRicciFlowHeatKernelPair_hasSingletonSlice`). -/
theorem superRicciFlowHeatKernelPair_compactnessBounds {T : ℝ} (hT : IsGreatest I T) (x₀ : M)
    {J : Set ℝ} (hJ : J ⊆ I) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    (superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).CompactnessBounds J
      (bamlerHn (Module.finrank ℝ E)) 0 b r :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    (F := evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf) hT x₀ hJ
    (isHConcentrated_evolvingMetricFlowOfSuperRicciFlowOn_bamlerHn hI hg hK hsrf) hr hb

/-- The slice of the heat kernel pair at the greatest time is a single point (journal
Definition 5.2, `𝔽_I^{J,*}`). -/
theorem superRicciFlowHeatKernelPair_hasSingletonSlice {T : ℝ} (hT : IsGreatest I T) (x₀ : M) :
    (superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀).HasSingletonSlice T :=
  MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    (F := evolvingMetricFlowOfSuperRicciFlowOn hI hg hK hsrf) hT x₀

/-- **Journal Lemma 7.3, "in particular", class membership.** The class of the conjugate heat
kernel pair lies in `𝔽_I^J(H_n, 0, b, r)`, and when `T ∈ J` it has a single-point slice at `T`,
so it lies in `𝔽_I^{*,J}(H_n)`. -/
theorem ofPair_superRicciFlowHeatKernelPair_mem_compactnessClass {T : ℝ} (hT : IsGreatest I T)
    (x₀ : M) {J : Set ℝ} (hJ : J ⊆ I) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    MetricFlowPairSpace.ofPair (superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀) hJ ∈
        MetricFlowPairSpace.compactnessClass I J (bamlerHn (Module.finrank ℝ E)) 0 b r ∧
      ∀ hTJ : T ∈ J, (MetricFlowPairSpace.ofPair
        (superRicciFlowHeatKernelPair hI hg hK hsrf hT x₀) hJ).HasSingletonSlice T hTJ :=
  ⟨⟨_, superRicciFlowHeatKernelPair_compactnessBounds hI hg hK hsrf hT x₀ hJ hr hb, rfl⟩,
    fun _ => superRicciFlowHeatKernelPair_hasSingletonSlice hI hg hK hsrf hT x₀⟩

/-- **Journal Lemma 7.3, "in particular", existence form.** If `g` has a heat kernel on every
compact slab of `I`, then one kernel `K` satisfies the evolving heat-kernel contract on every
compact slab and its conjugate heat kernel pair satisfies journal Definition 7.1 with `V = 0`. -/
theorem exists_superRicciFlowHeatKernelPair_compactnessBounds
    (hex : ∀ c ∈ I, ∀ d ∈ I, c ≤ d → CompactEvolvingHeatKernelConclusion g c d) {T : ℝ}
    (hT : IsGreatest I T) (x₀ : M) {J : Set ℝ} (hJ : J ⊆ I) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    ∃ (K' : KernelFunction M) (hK' : ∀ c ∈ I, ∀ d ∈ I, c ≤ d → IsEvolvingHeatKernel g c d K'),
      (superRicciFlowHeatKernelPair hI hg hK' hsrf hT x₀).CompactnessBounds J
        (bamlerHn (Module.finrank ℝ E)) 0 b r ∧
      (superRicciFlowHeatKernelPair hI hg hK' hsrf hT x₀).HasSingletonSlice T := by
  obtain ⟨K', hK'⟩ := exists_isEvolvingHeatKernel_of_ordConnected hI hg fun c hc d hd hcd =>
    compactEvolvingHeatKernelConclusion_iff.mp (hex c hc d hd hcd)
  exact ⟨K', hK', superRicciFlowHeatKernelPair_compactnessBounds hI hg hK' hsrf hT x₀ hJ hr hb,
    superRicciFlowHeatKernelPair_hasSingletonSlice hI hg hK' hsrf hT x₀⟩

end HeatKernel

end Bamler.SmoothFlow

end
