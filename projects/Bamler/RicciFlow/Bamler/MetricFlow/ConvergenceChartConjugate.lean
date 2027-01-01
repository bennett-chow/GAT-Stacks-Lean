/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAdapter
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateWeak
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.LimitMapKernelDensity

/-!
# Theorem 9.21(f) chartwise for `φ_∞` (lane L7F)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(f) chartwise for the chart `φ_∞` of the proof of Lemma 9.23 (F0's field
`ConjugateTendsto` for A0d's atlas member, on V-9's corrected domain: chart times in
`interior lim.times = (lo, hi)` and below `T none`). Conjugate heat flows converge in the sense of
Definitions 6.7 / 6.10 (retained set `J₀` arbitrary); their densities are identified as in
Claim 9.23.4(a) (Lemma 6.9 for the weak convergence at fixed times). Route of scout S-L9, with the
deviations recorded in P-L7F's `the project notes`.

## Main results

* `Realization.tendsto_map_embedding_of_conjugateFlowConvergesWithinOnCompacts`: the embedded
  stage measures converge weakly at the times of the window off `E_∞` of a downward-closed
  truncation (Claim 9.23.1, weak form, through the Setting of the field `Realization.timewise`).
* `LimitMap.comap_map_eq_withDensity_of_conjugateFlowConvergesWithinOnCompacts`: Claim 9.23.4(a)
  at a time of `Q` for conjugate heat flows converging within the correspondence (S3′ with the
  weak convergence above).
* `Realization.ofReal_eq_of_comap_slice_eq`: the stage version of a chart density, read on the
  limit domain through `toCarrier` (the positive parts of the two densities agree).
* `CInfLocConvergesOn.of_comp_sub_const_of_pos`: `C^∞_loc` convergence transferred along a time
  shift and a smooth map, to functions that agree with the shifted ones where those are positive.
* `support_probability_restrict_eq_univ`: a conjugate heat flow of a restricted pair flow has full
  support before a later time.
* `KernelExtension.ofReal_eq_of_comap_eq_withDensity`: the limit version of a chart density, read
  on `M'` through `φ_∞ = X.toRegularChart` (the positive parts agree).
* `KernelExtension.pos_of_comap_eq_withDensity`: the limit density on `M'` of a conjugate heat
  flow of `X^∞` is positive (strong maximum principle and full support).
* `KernelExtension.eq_of_forall_mem_Q_of_pos`: the limit density on a slab, given positivity.
* `KernelExtension.cInfLocConvergesOn_of_forall_ofReal_eq`: the transfer of a slab to the chart
  `φ_∞`, from `C^∞_loc` convergence on `ℝ × L.Q` and the identifications of the densities.
* `KernelExtension.exists_subseq_cInfLocConvergesOn_slab`: on a slab `(lo, c')`, `c' < min hi
  (T none)`, every subsequence has a further subsequence along which the chart densities converge
  in `C^∞_loc`, given the positivity hypothesis `hpos`.
* `KernelExtension.conjugateTendsto_toRegularChart_of_pos`: A0d's `hf` for every `κ`, given `hpos`.
* `KernelExtension.conjugateTendsto_toRegularChart`: A0d's `hf` for every `κ` (headline).
* `KernelExtension.exists_convergenceChart_of_isChartRealization`: the atlas member (corollary).

Positivity is needed because `IsChartDensityBefore` asks for no sign, so it pins only the positive
part of a density.

## Labels

The headline and the corollary are **C** (F0's field (f) for A0d's member, statement level). The
other declarations are **P**. No new K, and no named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **Claim 9.23.1 at a time of the window off `E_∞`, weak form** (Thm 9.21(f) chartwise; Def 6.7
/ Def 6.10 for the convergence of the flows, Lemma 6.9 for weak convergence at a fixed time). Let
conjugate heat flows `μ` of the flows reindexed along `D.idx ∘ ρ`, on downward-closed truncations
`S o` (the domain of F0's field: `S o = I ∩ (-∞, T o)`), converge within the correspondence on
compact time-intervals, with any retained set `J₀`. At a time `w ∈ (lo, hi)` off `E_∞` of the
order-connected limit truncation, followed by a later time of it and embedded for the limit, the
embedded stage measures `μ^{ψ n}_w` converge weakly to `μ^∞_w`, along every `ψ → ∞` at whose stages
`w` is a time of the truncation and of the correspondence. In the application `w` is below
`T none` and inside `interior lim.times = (lo, hi)`. Proof: the Setting of the field
`Realization.timewise` along `ρ`, with `w` added to the time-wise set, and the weak form of Claim
9.23.1 (`Setting.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts`), made weak
convergence by `tendsto_probabilityMeasure_of_forall_lipschitz_unitInterval`. Plan S-L9 (weak in
place of `W₁`, since the flows of (f) need not have first moments). -/
theorem Realization.tendsto_map_embedding_of_conjugateFlowConvergesWithinOnCompacts
    (D : Realization P C J H L τ xInf xs) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {S : Option ℕ → Set ℝ} (hS₀ : ∀ o, S o ⊆ (P (o.map (D.idx ∘ ρ))).times)
    (hdown : ∀ o, ∀ s ∈ (P (o.map (D.idx ∘ ρ))).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P (o.map (D.idx ∘ ρ))).flow.restrict (hS₀ o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : (C.reindex (Option.map (D.idx ∘ ρ))).ConjugateFlowConvergesWithinOnCompacts S hS₀ μ J₀)
    (hSc : (S none).OrdConnected) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hwE : w ∉ D.E)
    (hwS : w ∈ S none) (hlater : ∃ s ∈ S none, w < s) (hcn : w ∈ C.times none) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (hS : ∀ k, w ∈ S (some (ψ k)))
    (hc : ∀ k, w ∈ C.times (some (D.idx (ρ (ψ k))))) :
    Tendsto (fun k : ℕ => ProbabilityMeasure.map ((μ (some (ψ k))).probability ⟨w, hS k⟩)
        (C.embedding (some (D.idx (ρ (ψ k)))) ⟨w, hc k⟩)) atTop
      (𝓝 (ProbabilityMeasure.map ((μ none).probability ⟨w, hwS⟩)
        (C.embedding none ⟨w, hcn⟩))) := by
  have hset := D.timewise w ⟨(P none).subset (D.times_none hw), hwE⟩ ρ hρ
  refine tendsto_probabilityMeasure_of_forall_lipschitz_unitInterval fun f K hfK hf01 => ?_
  have key := hset.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts hS₀ hdown hμ hSc
    (mem_union_right J rfl) hwS hlater (C.subset_ambient none hcn) f hfK hf01
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hψ.eventually (key.2 (ε / 2) (half_pos hε))] with k hk
  have h := hk (hS k) ⟨hc k, hcn⟩
  have e₁ := integral_map (μ := ((μ (some (ψ k))).probability ⟨w, hS k⟩).toMeasure)
    (C.continuous_embedding (some (D.idx (ρ (ψ k)))) ⟨w, hc k⟩).aemeasurable
    f.continuous.aestronglyMeasurable
  have e₂ := integral_map (μ := ((μ none).probability ⟨w, hwS⟩).toMeasure)
    (C.continuous_embedding none ⟨w, hcn⟩).aemeasurable f.continuous.aestronglyMeasurable
  exact ((Real.dist_eq _ _).trans (congrArg₂ (fun a b => |a - b|) e₁ e₂)).trans_lt
    (h.trans_lt (half_lt_self hε))

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

/-- **Claim 9.23.4(a) at a time `w ∈ Q` for conjugate heat flows converging within the
correspondence** (Thm 9.21(f) chartwise; Def 6.7 / Def 6.10 for the flows, retained set `J₀`
arbitrary; Lemma 6.9 for the weak convergence at `w`). In the setting of
`Realization.tendsto_map_embedding_of_conjugateFlowConvergesWithinOnCompacts` along `Φ.d ∘ ρ`, at
a time `w ∈ Q` of the truncation `S none` (below `T none` and inside `interior lim.times` in the
application): if the pulled-back stage densities along `Φ.d ∘ ρ ∘ ψ` converge uniformly on
compacts of `(a, b) × domain` to a continuous `V` and are eventually the densities of the
pulled-back stage measures at `w`, then `φ_{∞,w}^* μ^∞_w = V(w - t(x_∞), ·) dg'_w` on `M'`. Proof:
S3′ (`LimitMap.comap_map_eq_withDensity_of_tendsto`) with the weak convergence of
`Realization.tendsto_map_embedding_of_conjugateFlowConvergesWithinOnCompacts`. Plan S-L9. -/
theorem LimitMap.comap_map_eq_withDensity_of_conjugateFlowConvergesWithinOnCompacts
    {D : Realization P C J H L τ xInf xs} (Φ : LimitMap D) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {S : Option ℕ → Set ℝ} (hS₀ : ∀ o, S o ⊆ (P (o.map (D.idx ∘ Φ.d ∘ ρ))).times)
    (hdown : ∀ o, ∀ s ∈ (P (o.map (D.idx ∘ Φ.d ∘ ρ))).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P (o.map (D.idx ∘ Φ.d ∘ ρ))).flow.restrict (hS₀ o)).ConjugateHeatFlow}
    {J₀ : Set ℝ}
    (hμ : (C.reindex (Option.map (D.idx ∘ Φ.d ∘ ρ))).ConjugateFlowConvergesWithinOnCompacts S hS₀
      μ J₀)
    (hSc : (S none).OrdConnected) {w : ℝ} (hwQ : w ∈ Φ.Q) (hwS : w ∈ S none)
    (hlater : ∃ s ∈ S none, w < s) (u : ∀ i, ℝ → M i → ℝ) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) {a b : ℝ} (hab : w - (xInf.time : ℝ) ∈ Ioo a b)
    {V : ℝ × L.Q → ℝ} (hVc : ContinuousOn V (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hVu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ρ (ψ n)))) V atTop K)
    (hcont : ∀ᶠ n in atTop, Continuous fun q : L.domain =>
      L.pullbackFun u (Φ.d (ρ (ψ n))) (w - τ (L.sub (Φ.d (ρ (ψ n)))), q.val))
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ρ (ψ n)))))) (hS : ∀ n, w ∈ S (some (ψ n)))
    (hν : ∀ᶠ n in atTop, ((μ (some (ψ n))).probability ⟨w, hS n⟩).toMeasure.comap
        (D.slice (Φ.d (ρ (ψ n))) (Φ.good w hwQ).1) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
        (L.pullback (Φ.d (ρ (ψ n))) (w - τ (L.sub (Φ.d (ρ (ψ n))))))).withDensity
        fun q => ENNReal.ofReal
          (L.pullbackFun u (Φ.d (ρ (ψ n))) (w - τ (L.sub (Φ.d (ρ (ψ n)))), q.val))) :
    ((μ none).probability ⟨w, hwS⟩).toMeasure.comap
        (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (V (w - (xInf.time : ℝ), (p.1 : L.Q))) :=
  Φ.comap_map_eq_withDensity_of_tendsto hwQ u (ψ := fun n => ρ (ψ n))
    (hρ.tendsto_atTop.comp hψ) hab hVc hVu hcont hc
    (fun n => (μ (some (ψ n))).probability ⟨w, hS n⟩) hν ((μ none).probability ⟨w, hwS⟩)
    (D.tendsto_map_embedding_of_conjugateFlowConvergesWithinOnCompacts (Φ.strictMono_d.comp hρ)
      hS₀ hdown hμ hSc (Φ.good w hwQ).1 (Φ.good w hwQ).2.1 hwS hlater (Φ.good w hwQ).2.2.1 hψ hS
      hc)

/-- **The stage version of a chart density** (Thm 9.21(f) chartwise, the densities `v^k` of the
stage flows read on the limit domain; Def 6.7 / Def 6.10 for the flows, Claim 9.23.4(a) for the
stage identity). Let `ν` be a measure on the stage slice at a window time `w ∈ (lo, hi)` (below
`T none` and inside `interior lim.times` where it is used). If its pull-back along `φ_{k,w}` has a
continuous density `f₁` for the pulled-back metric `g'^k_w`, and its pull-back along the chart
slice has a continuous density `f₂` for the chart metric, then `f₁` and `f₂ ∘ toCarrier` have the
same positive parts. Proof: the chart identity pulled back along the isometric local
diffeomorphism `toCarrier` (`RegularChart.comap_slice_comp_eq_withDensity`, the metric identity of
`IsSmooth`), and uniqueness of continuous densities (`ofReal_comp_eq_of_withDensity_eq`). Plan
S-L9, step 4. -/
theorem Realization.ofReal_eq_of_comap_slice_eq {D : Realization P C J H L τ xInf xs}
    (hD : D.IsSmooth) (k : ℕ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    (ν : Measure ((P (some (D.idx k))).flow.Slice ⟨w, D.times_some k hw⟩))
    {f₁ : L.domain → ℝ} (hf₁ : Continuous f₁) {f₂ : (D.chart k).Carrier → ℝ}
    (hf₂ : Continuous f₂)
    (h₁ : ν.comap (D.slice k hw) = (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
      (L.pullback k (w - τ (L.sub k)))).withDensity fun q => ENNReal.ofReal (f₁ q))
    (h₂ : ν.comap ((D.chart k).slice ⟨w, (D.window_openTimes k (Ioo_subset_Icc_self hw)).1⟩) =
      (riemannianVolumeMeasure (𝓡 (D.chart k).dim) (D.chart k).Carrier
        ((D.chart k).metric w)).withDensity fun z => ENNReal.ofReal (f₂ z))
    (q : L.domain) : ENNReal.ofReal (f₁ q) = ENNReal.ofReal (f₂ (D.toCarrier k q)) := by
  have : BorelSpace L.domain := borelSpace_borelOf _
  have : BorelSpace (D.chart k).Carrier := borelSpace_borelOf _
  have := riemannianVolumeMeasure_sigmaFinite (I := 𝓘(ℝ, E)) (L.pullback k (w - τ (L.sub k)))
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, E))
    (L.pullback k (w - τ (L.sub k)))
  have key := RegularChart.comap_slice_comp_eq_withDensity (D.chart k)
    (L.pullback k (w - τ (L.sub k))) (hD k).1 (D.injective_toCarrier k) _ ((hD k).2 w hw) ν
    (ENNReal.measurable_ofReal.comp hf₂.measurable) h₂
  exact ofReal_comp_eq_of_withDensity_eq (f₂ := fun q => f₂ (D.toCarrier k q)) hf₁
    (hf₂.comp (hD k).1.contMDiff.continuous) (h₁.symm.trans key) q

end General

section Transfer

/-- **The chart densities converge where the stage densities are positive** (Theorem 9.21(f)
chartwise, the transfer of Claim 9.23.4(a) to the chart `φ_∞`, on a slab of the domain below
`T none` inside `interior lim.times`; Def 6.7 / Def 6.10 and Lemma 6.9 for the flows). If
`F_k → F_∞` in `C^∞_loc` on an open `W ⊆ ℝ × N` (eventually smoothly, `F_∞` smooth), `ι` is
smooth and `a_k → a`, `F_∞(t - a, ι p) > 0` on an open `S ⊆ ℝ × M` mapped into `W`, `f_∞ = F_∞(·
- a, ι ·)` on `S`, and `f_k = F_k(· - a_k, ι ·)` wherever the latter is defined and positive, then
`f_k → f_∞` in `C^∞_loc` on `S`. Proof: `CInfLocConvergesOn.comp_sub_const`, then
`CInfLocConvergesOn.congr_eventually` with the margin of a compact neighbourhood. Plan S-L9. -/
theorem CInfLocConvergesOn.of_comp_sub_const_of_pos {m n : ℕ} (hmn : m = n) {M : Type w}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [LocallyCompactSpace M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {W : Set (ℝ × N)}
    (hW : IsOpen W) {F : ℕ → ℝ × N → ℝ} {Finf : ℝ × N → ℝ}
    (hF : CInfLocConvergesOn (n := n) W F Finf)
    (hFs : ∀ᶠ k in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (F k) W)
    (hFinf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ Finf W)
    {ι : M → N} (hι : ContMDiff (𝓡 m) (𝓡 n) ∞ ι) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) {S : Set (ℝ × M)} (hS : IsOpen S)
    (hSW : ∀ z ∈ S, (z.1 - a₀, ι z.2) ∈ W) (hpos : ∀ z ∈ S, 0 < Finf (z.1 - a₀, ι z.2))
    {f : ℕ → ℝ × M → ℝ} {fInf : ℝ × M → ℝ}
    (hf : ∀ k, ∀ z ∈ S, (z.1 - a k, ι z.2) ∈ W → 0 < F k (z.1 - a k, ι z.2) →
      f k z = F k (z.1 - a k, ι z.2))
    (hfInf : ∀ z ∈ S, fInf z = Finf (z.1 - a₀, ι z.2)) :
    CInfLocConvergesOn (n := m) S f fInf := by
  subst hmn
  have hconv := (hF.comp_sub_const hW hFs hFinf hι ha).mono hSW
  have hcS : ContinuousOn (fun z : ℝ × M => Finf (z.1 - a₀, ι z.2)) S :=
    hFinf.continuousOn.comp ((continuous_fst.sub continuous_const).prodMk
      (hι.continuous.comp continuous_snd)).continuousOn hSW
  refine hconv.congr_eventually hS (fun K hKS hK => ?_) hfInf
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isOpen_empty, subset_rfl, Eventually.of_forall fun _ => eqOn_empty _ _⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne (hcS.mono hKS)
  have hm := hpos z₀ (hKS hz₀)
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK
    (hcS.isOpen_inter_preimage hS (isOpen_Ioi (a := Finf (z₀.1 - a₀, ι z₀.2) / 2)))
    fun z hz => ⟨hKS hz, (half_lt_self hm).trans_le (isMinOn_iff.1 hmin z hz)⟩
  have hK'S : K' ⊆ S := fun z hz => (hK'U hz).1
  have hcont : Continuous fun p : ℝ × (ℝ × M) => (p.2.1 - p.1, ι p.2.2) :=
    (continuous_snd.fst.sub continuous_fst).prodMk (hι.continuous.comp continuous_snd.snd)
  have hmargin : ∀ᶠ s in 𝓝 a₀, ∀ z ∈ K', (z.1 - s, ι z.2) ∈ W :=
    hK'.eventually_forall_of_forall_eventually fun z hz =>
      hcont.continuousAt.preimage_mem_nhds (hW.mem_nhds (hSW z (hK'S hz)))
  have hunif := Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact
    hS).1 hconv.1 K' hK'S hK') _ (half_pos hm)
  refine ⟨interior K', isOpen_interior, hKK', ?_⟩
  filter_upwards [hunif, ha.eventually hmargin] with k hk hak z hz
  have hzK' := interior_subset hz
  have h₁ : dist (Finf (z.1 - a₀, ι z.2)) (F k (z.1 - a k, ι z.2)) <
      Finf (z₀.1 - a₀, ι z₀.2) / 2 := hk z hzK'
  have h₂ : Finf (z₀.1 - a₀, ι z₀.2) / 2 < Finf (z.1 - a₀, ι z.2) := (hK'U hzK').2
  rw [Real.dist_eq] at h₁
  have h₃ := (abs_lt.1 h₁).2
  exact hf k z (hK'S hzK') (hak z hzK') (by linarith only [h₂, h₃])

end Transfer

section Support

/-- **Full support of a conjugate heat flow of a pair before a later time** (Thm 9.21(f)
chartwise, for the positivity of the densities `v^∞` of Claim 9.23.4(a); the flows of Def 6.7 /
Def 6.10 are restrictions of flows of pairs). Every conjugate heat flow `μ'` of a restriction of
the flow of a metric flow pair has full support at every time `t₁` of the restriction before a
later time `t₂`: the restricted distinguished flow of the pair has full support and is absolutely
continuous with respect to `μ'` at `t₁` (`ConjugateHeatFlow.absolutelyContinuous`). Plan S-L9,
step 6 (P-L7F). -/
theorem support_probability_restrict_eq_univ {I₀ : Set ℝ} (P₀ : MetricFlowPair.{u} I₀)
    {J' : Set ℝ} (hJ' : J' ⊆ P₀.times) (μ' : (P₀.flow.restrict hJ').ConjugateHeatFlow)
    {t₁ t₂ : J'} (h₁₂ : t₁ < t₂) :
    (μ'.probability t₁ : Measure ((P₀.flow.restrict hJ').Slice t₁)).support = univ :=
  eq_univ_of_univ_subset <| (P₀.fullSupport ⟨t₁, hJ' t₁.2⟩).symm.subset.trans
    (ConjugateHeatFlow.absolutelyContinuous _ (P₀.conjugate.restrict _ hJ') μ' t₁ t₂
      h₁₂).support_mono

end Support

section Limit

variable {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens uliftChartedSpace
  isManifold_ulift
attribute [-instance] Subtype.instMeasurableSpace

/-- **The limit version of a chart density** (Thm 9.21(f) chartwise, the density `v^∞` read on
`M'` through `φ_∞`; Def 6.7 / Def 6.10 for the flows, Claim 9.23.4(a) for the identity on `M'`).
Let `μ` be a conjugate heat flow of `X^∞` before `T₀` with chart densities `v₀` before `T₀`
(`IsChartDensityBefore`), and `w ∈ (lo, hi)` below `T₀` (the domain below `T none`, inside
`interior lim.times`). If `φ_{∞,w}^* μ_w = f dg'_w` on `M'` with `f` continuous, then
`v₀ (φ_∞ (p, w))` and `f p` have the same positive parts. Proof: the identity read on
`ULift M'` (`comap_comp_measurableEquiv_eq_withDensity`, `riemannianVolumeMeasure_uliftMetric`, as
in `toRegularChart`) and uniqueness of continuous densities. Plan S-L9, step 6. -/
theorem KernelExtension.ofReal_eq_of_comap_eq_withDensity (X : KernelExtension Φ Cs)
    (hheat : X.HeatField) (hconj : X.ConjugateField) {T₀ : ℝ}
    {μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio T₀ ⊆ _)).ConjugateHeatFlow}
    {v₀ : (P none).flow.SpaceTime → ℝ} (hv : IsChartDensityBefore (P none).flow T₀ μ v₀)
    {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T₀) {f : D.spaceOpens → ℝ} (hf : Continuous f)
    (hμ : (μ.probability ⟨w, D.times_none hw, hwT⟩).toMeasure.comap
        (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (f p)) (p : D.spaceOpens) :
    ENNReal.ofReal (v₀ ((X.toRegularChart hheat hconj).toSpaceTime (ULift.up p, ⟨w, hw⟩))) =
      ENNReal.ofReal (f p) := by
  have hs : w ∈ (X.toRegularChart hheat hconj).openTimes :=
    ⟨hw, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hw.1 hw.2)⟩
  obtain ⟨hc, hid⟩ := hv (X.toRegularChart hheat hconj) w hs hwT
  have hU : (μ.probability ⟨w, D.times_none hw, hwT⟩).toMeasure.comap
      ((X.toRegularChart hheat hconj).slice ⟨w, hs.1⟩) =
      (riemannianVolumeMeasure (𝓡 n) (ULift.{u} D.spaceOpens)
        (uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens))).withDensity
        fun q => ENNReal.ofReal (f q.down) := by
    have key := comap_comp_measurableEquiv_eq_withDensity
      (uliftDownMeasurableEquiv.{u} D.spaceOpens) hμ
    rw [riemannianVolumeMeasure_uliftMetric]
    exact key
  have hB : @BorelSpace (ULift.{u} D.spaceOpens) _ (borelOf _) := borelSpace_borelOf _
  have hσ := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 n) (M := ULift.{u} D.spaceOpens)
    (uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens))
  have hop := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 n) (M := ULift.{u} D.spaceOpens)
    (uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens))
  have key := @ofReal_comp_eq_of_withDensity_eq (ULift.{u} D.spaceOpens) _ (borelOf _)
    (@BorelSpace.opensMeasurable _ _ (borelOf _) hB)
    (riemannianVolumeMeasure (𝓡 n) (ULift.{u} D.spaceOpens)
      (uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens))) hσ hop
    (fun q => v₀ ((X.toRegularChart hheat hconj).toSpaceTime (q, ⟨w, hs.1⟩)))
    (fun q => f q.down) hc (hf.comp continuous_uliftDown) (hid.symm.trans hU) (ULift.up p)
  exact key

/-- **The positivity of the limit density on `M'`** (Thm 9.21(f) chartwise: the density `v^∞`
of Claim 9.23.4(a) is positive, so that `IsChartDensityBefore` (Def 6.7 / Def 6.10) pins it; the
times lie in `(lo, c)`, below `T none` and inside `interior lim.times` where it is used). Let
`μ'` be a conjugate heat flow of `X^∞` over `(lo, c)`, `c ≤ hi`, and `V ≥ 0` a smooth solution of
the conjugate heat equation of the limit flow on `(a, b) × domain`, `(a, b)` in the window, with
`φ_{∞,w}^* μ'_w = V(w - t(x_∞), ·) dg'_w` and `w - t(x_∞) ∈ (a, b)` at every `w ∈ (lo, c)`. Then
`V(w - t(x_∞), p) > 0` for all such `w` and all `p ∈ M'`. Proof: a zero at `(w, p)` vanishes on
the connected component `U` of `p` in the domain at time `w` (the strong maximum principle
`conjugateHeat_zero_on_of_zero`), so `μ'_w(φ_{∞,w}(U ∩ M')) = 0`; that set is open and contains
`φ_{∞,w}(p)` (`isOpenEmbedding_map_spaceOpens`), while `μ'_w` has full support before the later
time `(w + c)/2` (`support_probability_restrict_eq_univ`). Plan S-L9, step 6 (P-L7F's route in
place of the kernel bound). -/
theorem KernelExtension.pos_of_comap_eq_withDensity (X : KernelExtension Φ Cs) {c : ℝ}
    (hc : c ≤ D.hi)
    (μ' : ((P none).flow.restrict
      ((Ioo_subset_Ioo_right hc).trans D.times_none)).ConjugateHeatFlow) {a b : ℝ}
    (hab : Ioo a b ⊆ Ioo ((s + t) / 2) t)
    (hcab : ∀ w ∈ Ioo D.lo c, w - (xInf.time : ℝ) ∈ Ioo a b) {V : ℝ × L.Q → ℝ}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hpde : ∀ σ ∈ Ioo a b, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
      (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
        metricScalarAt (L.limit σ) x * V (σ, x.val))) σ)
    (hV0 : ∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ V z)
    (hμ' : ∀ w (hw : w ∈ Ioo D.lo c), (μ'.probability ⟨w, hw⟩).toMeasure.comap
        (fun p : D.spaceOpens => X.map w (Ioo_subset_Ioo_right hc hw) ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q))))
    (w : ℝ) (hw : w ∈ Ioo D.lo c) (p : D.spaceOpens) : 0 < V (w - xInf.time, (p.1 : L.Q)) := by
  have hσ := hcab w hw
  refine (hV0 (w - xInf.time, (p.1 : L.Q)) ⟨hσ, p.1.2⟩).lt_of_ne' fun hzero => ?_
  have : LocallyConnectedSpace L.domain :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) L.domain
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  -- the strong maximum principle on the component of `p`
  have hz := RicciFlow.Analysis.Parabolic.BackwardPositivity.conjugateHeat_zero_on_of_zero
    L.limit (L.contMDiffOn_limit_inner.mono (prod_mono hab subset_rfl))
    (U := connectedComponent p.1) isOpen_connectedComponent
    isConnected_connectedComponent.isPreconnected
    (L.continuousOn_limit_scalar.mono (prod_mono (hab.trans Ioo_subset_Icc_self) (subset_univ _)))
    (fun σ (x : L.domain) => V (σ, x.val))
    (hV.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
      fun q hq => ⟨hq.1, q.2.2⟩)
    (fun σ hσ' x _ => hV0 (σ, x.val) ⟨hσ', x.2⟩) (fun σ hσ' x _ => hpde σ hσ' x) hσ
    mem_connectedComponent hzero
  -- its image in `X^∞_w` is an open `μ'_w`-null set containing `φ_{∞,w}(p)`
  have hemb := X.isOpenEmbedding_map_spaceOpens (Ioo_subset_Ioo_right hc hw)
  have hUo : IsOpen (Subtype.val ⁻¹' connectedComponent p.1 : Set D.spaceOpens) :=
    isOpen_connectedComponent.preimage continuous_subtype_val
  have h0 : (μ'.probability ⟨w, hw⟩).toMeasure
      ((fun q : D.spaceOpens => X.map w (Ioo_subset_Ioo_right hc hw) ⟨q.1, q.2⟩) ''
        (Subtype.val ⁻¹' connectedComponent p.1)) = 0 :=
    (hemb.measurableEmbedding.comap_apply (μ'.probability ⟨w, hw⟩).toMeasure
      (Subtype.val ⁻¹' connectedComponent p.1)).symm.trans <|
      (congrArg (fun m => m (Subtype.val ⁻¹' connectedComponent p.1)) (hμ' w hw)).trans <|
        (withDensity_apply _ hUo.measurableSet).trans <|
          setLIntegral_eq_zero hUo.measurableSet fun q hq =>
            ENNReal.ofReal_eq_zero.2 (hz _ ⟨le_rfl, hσ.2⟩ q.1 hq).le
  -- full support before the later time `(w + c)/2`
  have hsupp := support_probability_restrict_eq_univ (P none)
    ((Ioo_subset_Ioo_right hc).trans D.times_none) μ' (t₁ := ⟨w, hw⟩)
    (t₂ := ⟨(w + c) / 2, by linarith only [hw.1, hw.2], by linarith only [hw.2]⟩)
    (Subtype.mk_lt_mk.2 (by linarith only [hw.2]))
  exact ((Measure.mem_support_iff_forall _).1
    (eq_univ_iff_forall.1 hsupp (X.map w (Ioo_subset_Ioo_right hc hw) ⟨p.1, p.2⟩)) _
    ((hemb.isOpenMap _ hUo).mem_nhds (mem_image_of_mem _ mem_connectedComponent))).ne' h0

/-- **The limit density on a slab, given positivity** (Thm 9.21(f) chartwise, the density `v^∞`
of Claim 9.23.4(a) on `(lo, c') × M'`, below `T none` and inside `interior lim.times`; Def 6.7 /
Def 6.10 for the flows). Let `μ` be a conjugate heat flow of `X^∞` before `T₀ ≥ c'` with chart
densities `v₀` (`IsChartDensityBefore`), and `V ≥ 0` a smooth solution of the conjugate heat
equation of the limit flow on `(a, b) × domain` (IC-77's output), with `w - t(x_∞) ∈ (a, b)` and
`φ_{∞,w}^* μ_w = V_w dg'_w`, `V_w = V(w - t(x_∞), ·)`, at the times `w ∈ Q` of `(lo, c')`. Then,
at every `w ∈ (lo, c')`, `V_w > 0` and `v₀ ∘ φ_∞(·, w) = V_w`. Proof: S5
(`comap_eq_withDensity_of_forall_mem_Q_of_continuousOn`) at every time, the positivity hypothesis
`hpos` (discharged by `pos_of_comap_eq_withDensity`), and `ofReal_eq_of_comap_eq_withDensity`.
Plan S-L9, steps 5–7. -/
theorem KernelExtension.eq_of_forall_mem_Q_of_pos (X : KernelExtension Φ Cs)
    (hheat : X.HeatField) (hconj : X.ConjugateField)
    (hpos : ∀ (c : ℝ) (hc : c ≤ D.hi)
      (μ' : ((P none).flow.restrict
        ((Ioo_subset_Ioo_right hc).trans D.times_none)).ConjugateHeatFlow) (a b : ℝ),
      Ioo a b ⊆ Ioo ((s + t) / 2) t →
      (∀ w ∈ Ioo D.lo c, w - (xInf.time : ℝ) ∈ Ioo a b) → ∀ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo a b ×ˢ (L.domain : Set L.Q)) →
      (∀ σ ∈ Ioo a b, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * V (σ, x.val))) σ) →
      (∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ V z) →
      (∀ w (hw : w ∈ Ioo D.lo c), (μ'.probability ⟨w, hw⟩).toMeasure.comap
          (fun p : D.spaceOpens => X.map w (Ioo_subset_Ioo_right hc hw) ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q)))) →
      ∀ w ∈ Ioo D.lo c, ∀ p : D.spaceOpens, 0 < V (w - xInf.time, (p.1 : L.Q)))
    {T₀ : ℝ} {μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio T₀ ⊆ _)).ConjugateHeatFlow}
    {v₀ : (P none).flow.SpaceTime → ℝ} (hv : IsChartDensityBefore (P none).flow T₀ μ v₀)
    {c' : ℝ} (hc'h : c' ≤ D.hi) (hc'T : c' ≤ T₀) {a b : ℝ} (hab : Ioo a b ⊆ Ioo ((s + t) / 2) t)
    (hcab : ∀ w ∈ Ioo D.lo c', w - (xInf.time : ℝ) ∈ Ioo a b) {V : ℝ × L.Q → ℝ}
    (hVs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hVp : ∀ σ ∈ Ioo a b, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
      (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
        metricScalarAt (L.limit σ) x * V (σ, x.val))) σ)
    (hV0 : ∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ V z)
    (hQ : ∀ w (hwQ : w ∈ Φ.Q) (hw : w ∈ Ioo D.lo c'),
      (μ.probability ⟨w, D.times_none (Φ.good w hwQ).1, hw.2.trans_le hc'T⟩).toMeasure.comap
          (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q))))
    (w : ℝ) (hw : w ∈ Ioo D.lo c') (p : D.spaceOpens) :
    0 < V (w - xInf.time, (p.1 : L.Q)) ∧ v₀ ((X.toRegularChart hheat hconj).toSpaceTime
      (ULift.up p, ⟨w, Ioo_subset_Ioo_right hc'h hw⟩)) = V (w - xInf.time, (p.1 : L.Q)) := by
  have hsub : Ioo D.lo c' ⊆ Ioo D.lo D.hi := Ioo_subset_Ioo_right hc'h
  have hJ'T : Ioo D.lo c' ⊆ (P none).times ∩ Iio T₀ :=
    fun r' hr' => ⟨D.times_none (hsub hr'), hr'.2.trans_le hc'T⟩
  have hval : Continuous fun p : D.spaceOpens => ((p.1 : L.domain) : L.Q) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hVc : ContinuousOn (fun q : ℝ × D.spaceOpens => V (q.1 - xInf.time, (q.2.1 : L.Q)))
      (Ioo D.lo c' ×ˢ univ) :=
    hVs.continuousOn.comp ((continuous_fst.sub continuous_const).prodMk
      (hval.comp continuous_snd)).continuousOn fun q hq => ⟨hcab q.1 hq.1, q.2.1.2⟩
  have hall : ∀ r' (hr' : r' ∈ Ioo D.lo c'),
      ((μ.crossRestrict (hsub.trans D.times_none) hJ'T).probability ⟨r', hr'⟩).toMeasure.comap
          (fun p : D.spaceOpens => X.map r' (hsub hr') ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
          ((D.limitMetric r').restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V (r' - xInf.time, (p.1 : L.Q))) := by
    intro r' hr'
    have hr'' : r' < (r' + c') / 2 := by linarith only [hr'.2]
    have hIcc : Icc r' ((r' + c') / 2) ⊆ Ioo D.lo c' :=
      Icc_subset_Ioo hr'.1 (by linarith only [hr'.2])
    refine X.comap_eq_withDensity_of_forall_mem_Q_of_continuousOn (Ioo D.lo c') hsub
      (μ.crossRestrict (hsub.trans D.times_none) hJ'T)
      (fun w p => V (w - xInf.time, (p.1 : L.Q))) hr' hr'' hIcc
      (hVc.mono (prod_mono hIcc subset_rfl)) fun t₁ ht₁ ht₁Q _ => ?_
    rw [X.map_eq t₁ ht₁Q]
    exact hQ t₁ ht₁Q ht₁
  have hpw := hpos c' hc'h (μ.crossRestrict (hsub.trans D.times_none) hJ'T) a b hab hcab V hVs
    hVp hV0 hall w hw p
  have hVw : Continuous fun p : D.spaceOpens => V (w - xInf.time, (p.1 : L.Q)) :=
    hVc.comp_continuous (continuous_const.prodMk continuous_id) fun q => ⟨hw, mem_univ q⟩
  exact ⟨hpw, eq_of_ofReal_eq_of_pos (X.ofReal_eq_of_comap_eq_withDensity hheat hconj hv
    (hsub hw) (hw.2.trans_le hc'T) hVw (hall w hw) p) hpw⟩

end Limit

section Chart

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens uliftChartedSpace
  isManifold_ulift
attribute [-instance] Subtype.instMeasurableSpace

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs} {Φ : LimitMap D}
  {Cs : ℝ}

/-- **The transfer of a slab to the chart `φ_∞`** (Thm 9.21(f) chartwise, the last step of the
slab of `exists_subseq_cInfLocConvergesOn_slab`, on `(lo, c') × M'`, below `T none` and inside
`interior lim.times`; Claim 9.23.4(a) for the identification of the limit density, Def 6.7 / Def
6.10 for the flows). Let functions `F_k` on `(a, b) × domain`, `a = (s + t)/2`, `b = c' - t(x_∞)`,
smooth and converging in `C^∞_loc` to a smooth `V`, read the chart densities of the stage flows
along `Φ.d ∘ κ ∘ ρ` where they are positive (`hstage`), and let `V(· - t(x_∞), ·) > 0` read the
chart density of the limit flow on the slab (`hlim`). Then the chart densities converge in
`C^∞_loc` on the slab of the chart `φ_∞`. Proof: `CInfLocConvergesOn.of_comp_sub_const_of_pos`
along `ULift.down` and the open inclusions, with the base times `t(x_{k})` as time shifts. Plan
S-L9, step 7. -/
theorem KernelExtension.cInfLocConvergesOn_of_forall_ofReal_eq (X : KernelExtension Φ Cs)
    (hheat : X.HeatField) (hconj : X.ConjugateField) {κ : ℕ → ℕ}
    {v : ∀ o, (P (o.map (D.idx ∘ Φ.d ∘ κ))).flow.SpaceTime → ℝ} {c' : ℝ} (hc' : c' ≤ D.hi)
    {ρ : ℕ → ℕ} (hρ : StrictMono fun k => Φ.d (κ (ρ k))) {F : ℕ → ℝ × L.Q → ℝ}
    {V : ℝ × L.Q → ℝ}
    (hF : CInfLocConvergesOn (n := n)
      (Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (c' - xInf.time) ×ˢ (L.domain : Set L.Q)) F V)
    (hFs : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (F k)
      (Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (c' - xInf.time) ×ˢ (L.domain : Set L.Q)))
    (hVs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V
      (Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (c' - xInf.time) ×ˢ (L.domain : Set L.Q)))
    (hlim : ∀ w (hw : w ∈ Ioo D.lo c') (p : D.spaceOpens), 0 < V (w - xInf.time, (p.1 : L.Q)) ∧
      v none ((X.toRegularChart hheat hconj).toSpaceTime
          (ULift.up p, ⟨w, Ioo_subset_Ioo_right hc' hw⟩)) = V (w - xInf.time, (p.1 : L.Q)))
    (hstage : ∀ k w (hw : w ∈ Ioo D.lo D.hi), w < c' →
      w - ((xs (φ₀ (L.sub (Φ.d (κ (ρ k)))))).time : ℝ) < c' - xInf.time → ∀ q : L.domain,
      ENNReal.ofReal (F k (w - ((xs (φ₀ (L.sub (Φ.d (κ (ρ k)))))).time : ℝ), q.val)) =
        ENNReal.ofReal (v (some (ρ k)) ((D.chart (Φ.d (κ (ρ k)))).toSpaceTime
          (D.toCarrier _ q, ⟨w, (D.window_openTimes _ (Ioo_subset_Icc_self hw)).1⟩)))) :
    CInfLocConvergesOn (n := (X.toRegularChart hheat hconj).dim)
      {z : ℝ × (X.toRegularChart hheat hconj).Carrier | z.1 ∈ Ioo D.lo c'}
      (fun k => pullFun (D.chart (Φ.d (κ (ρ k)))) (X.stageMap hheat hconj (κ (ρ k)))
        (v (some (ρ k))))
      (pullFun (X.toRegularChart hheat hconj) id (v none)) := by
  have hsub : Ioo D.lo c' ⊆ Ioo D.lo D.hi := Ioo_subset_Ioo_right hc'
  have : LocallyCompactSpace (X.toRegularChart hheat hconj).Carrier :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 (X.toRegularChart hheat hconj).dim)
  have hι₀ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (Subtype.val ∘ (ULift.down : ULift.{u} D.spaceOpens → D.spaceOpens)) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val D.spaceOpens)
      isLocalDiffeomorph_ulift_down
  have hι₁ : ContMDiff (𝓡 n) (𝓡 n) ∞
      fun q : ULift.{u} D.spaceOpens => ((ULift.down q).1 : L.Q) :=
    contMDiff_subtype_val.comp hι₀.contMDiff
  have hι : ContMDiff (𝓡 (X.toRegularChart hheat hconj).dim) (𝓡 n) ∞
      fun q : (X.toRegularChart hheat hconj).Carrier =>
        ((ULift.down (q : ULift.{u} D.spaceOpens)).1 : L.Q) := hι₁
  refine CInfLocConvergesOn.of_comp_sub_const_of_pos (X.toRegularChart_dim hheat hconj)
    (isOpen_Ioo.prod L.domain.isOpen) hF (Eventually.of_forall hFs) hVs hι
    (D.tendsto_base_time.comp hρ.tendsto_atTop) (isOpen_Ioo.preimage continuous_fst)
    (fun z hz => ⟨⟨(D.sub_time_mem_Ioo (hsub (show z.1 ∈ Ioo D.lo c' from hz))).1,
      sub_lt_sub_right (show z.1 ∈ Ioo D.lo c' from hz).2 _⟩,
      (ULift.down (z.2 : ULift.{u} D.spaceOpens)).1.2⟩)
    (fun z hz => (hlim z.1 hz (ULift.down z.2)).1) (fun k z hz hW hpk => ?_) fun z hz => ?_
  · have hz' : z.1 ∈ Ioo D.lo c' := hz
    exact (dite_eq_left (D.window_openTimes (Φ.d (κ (ρ k)))
      (Ioo_subset_Icc_self (hsub hz'))).1).trans (eq_of_ofReal_eq_of_pos
        (hstage k z.1 (hsub hz') hz'.2 hW.1.2 (ULift.down (z.2 : ULift.{u} D.spaceOpens)).1).symm
        hpk)
  · have hz' : z.1 ∈ Ioo D.lo c' := hz
    exact (dite_eq_left (show z.1 ∈ (X.toRegularChart hheat hconj).times from hsub hz')).trans
      (hlim z.1 hz' (ULift.down z.2)).2

/-- **One slab of Theorem 9.21(f) chartwise for `φ_∞`, along a further subsequence** (Claim
9.23.4(a) for the flows of (f); Def 6.7 / Def 6.10, retained set `J₀` arbitrary; Lemma 6.9 for the
weak convergence at the times of `Q`). Fix `κ`, conjugate heat flows `μ` with chart densities `v`
before `T` as in F0's `ConjugateTendsto` for the flows along `D.idx ∘ Φ.d ∘ κ`, and
`lo < c' < c < min hi (T none)`. Along every subsequence `σ` there is a further subsequence along
which the chart densities converge in `C^∞_loc` on the slab `(lo, c') × M'` of the chart `φ_∞`
(below `T none`, inside `interior lim.times`). The hypothesis `hpos` is the positivity on `M'` of
limit densities of conjugate heat flows of `X^∞`, in IC-77's form (needed because
`IsChartDensityBefore` pins only the positive part of a density; discharged by
`pos_of_comap_eq_withDensity`). Proof (plan S-L9, with the deviations of P-L7F's `the project notes`):
- a tail on which `c < T (some ·)` and the base times are close to `t(x_∞)`;
- stage densities `u` (CP-M-b's `chartFlowDensityOf`) of the stage flows over pair-indexed
  intervals, IC-77's slab limit `V` along a further subsequence;
- Claim 9.23.4(a) at the times of `Q`
  (`LimitMap.comap_map_eq_withDensity_of_conjugateFlowConvergesWithinOnCompacts`), and S5 at
  every time of `(lo, c')`;
- the versions of `v` (`Realization.ofReal_eq_of_comap_slice_eq`,
  `KernelExtension.ofReal_eq_of_comap_eq_withDensity`) pinned by positivity;
- the transfer to the chart `φ_∞` (`cInfLocConvergesOn_of_finrank`,
  `KernelExtension.cInfLocConvergesOn_of_forall_ofReal_eq`). -/
theorem KernelExtension.exists_subseq_cInfLocConvergesOn_slab [NeZero n] {α : ℝ}
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    (hpos : ∀ (c : ℝ) (hc : c ≤ D.hi)
      (μ' : ((P none).flow.restrict
        ((Ioo_subset_Ioo_right hc).trans D.times_none)).ConjugateHeatFlow) (a b : ℝ),
      Ioo a b ⊆ Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (rc ^ 2 / 3) →
      (∀ w ∈ Ioo D.lo c, w - (xInf.time : ℝ) ∈ Ioo a b) → ∀ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo a b ×ˢ (L.domain : Set L.Q)) →
      (∀ σ ∈ Ioo a b, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * V (σ, x.val))) σ) →
      (∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ V z) →
      (∀ w (hw : w ∈ Ioo D.lo c), (μ'.probability ⟨w, hw⟩).toMeasure.comap
          (fun p : D.spaceOpens => X.map w (Ioo_subset_Ioo_right hc hw) ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q)))) →
      ∀ w ∈ Ioo D.lo c, ∀ p : D.spaceOpens, 0 < V (w - xInf.time, (p.1 : L.Q)))
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {T : Option ℕ → ℝ}
    (hT : Tendsto (fun k => T (some k)) atTop (𝓝 (T none)))
    {μ : ∀ o, ((P (o.map (D.idx ∘ Φ.d ∘ κ))).flow.restrict
      (inter_subset_left : (P (o.map (D.idx ∘ Φ.d ∘ κ))).times ∩ Iio (T o) ⊆ _)).ConjugateHeatFlow}
    {v : ∀ o, (P (o.map (D.idx ∘ Φ.d ∘ κ))).flow.SpaceTime → ℝ} {J₀ : Set ℝ}
    (hμ : (C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ))).ConjugateFlowConvergesWithinOnCompacts
      (fun o => (P (o.map (D.idx ∘ Φ.d ∘ κ))).times ∩ Iio (T o)) (fun _ => inter_subset_left)
      μ J₀)
    (hv : ∀ o, IsChartDensityBefore (P (o.map (D.idx ∘ Φ.d ∘ κ))).flow (T o) (μ o) (v o))
    {c' c : ℝ} (hlc : D.lo < c') (hcc : c' < c) (hch : c < D.hi) (hcT : c < T none)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ τ' : ℕ → ℕ, StrictMono τ' ∧ CInfLocConvergesOn (n := (X.toRegularChart hheat hconj).dim)
      {z : ℝ × (X.toRegularChart hheat hconj).Carrier | z.1 ∈ Ioo D.lo c'}
      (fun k => pullFun (D.chart (Φ.d (κ (σ (τ' k))))) (X.stageMap hheat hconj (κ (σ (τ' k))))
        (v (some (σ (τ' k)))))
      (pullFun (X.toRegularChart hheat hconj) id (v none)) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  have hr2 := pow_pos hrc 2
  have hc'I : c' ∈ Ioo D.lo D.hi := ⟨hlc, hcc.trans hch⟩
  have hc'w := D.sub_time_mem_Ioo hc'I
  have hcw := D.sub_time_mem_Ioo (show c ∈ Ioo D.lo D.hi from ⟨hlc.trans hcc, hch⟩)
  have hsub : Ioo D.lo c' ⊆ Ioo D.lo D.hi := Ioo_subset_Ioo_right (hcc.trans hch).le
  -- a tail
  have hρ : StrictMono fun k => Φ.d (κ (σ k)) := Φ.strictMono_d.comp (hκ.comp hσ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hσ.tendsto_atTop.eventually
    (hT.eventually (lt_mem_nhds hcT))).and (hρ.tendsto_atTop.eventually
      (D.tendsto_base_time.eventually (Ioo_mem_nhds
        (show (xInf.time : ℝ) - rc ^ 2 / 3 < xInf.time by linarith)
        (show (xInf.time : ℝ) < min (xInf.time + (c - c')) (xInf.time + rc ^ 2 / 3) from
          lt_min (by linarith) (by linarith))))))
  have hNj : ∀ j, c < T (some (σ (j + N))) ∧
      ((xs (φ₀ (L.sub (Φ.d (κ (σ (j + N))))))).time : ℝ) ∈ Ioo ((xInf.time : ℝ) - rc ^ 2 / 3)
        (min (xInf.time + (c - c')) (xInf.time + rc ^ 2 / 3)) :=
    fun j => hN (j + N) (Nat.le_add_left N j)
  have hρN : StrictMono fun j => Φ.d (κ (σ (j + N))) :=
    hρ.comp fun i j hij => Nat.add_lt_add_right hij N
  -- the pair-indexed intervals of the stage flows
  refine (show ∃ Jm : ℕ → Set ℝ, ∀ m w, w ∈ Jm m ↔
      w ∈ Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) c ∧
        Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) c ⊆ (P (some m)).times from
    ⟨fun m => {w | w ∈ Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) c ∧
      Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) c ⊆ (P (some m)).times}, fun _ _ => Iff.rfl⟩).elim
    fun Jm hJm => ?_
  have hJ : ∀ m, Jm m ⊆ (P (some m)).times :=
    fun m w hw => ((hJm m w).1 hw).2 ((hJm m w).1 hw).1
  have hJc : ∀ m, (Jm m).OrdConnected := fun m => ⟨fun w₁ h₁ w₂ h₂ w' hw' =>
    (hJm m w').2 ⟨⟨((hJm m w₁).1 h₁).1.1.trans_le hw'.1, hw'.2.trans_lt ((hJm m w₂).1 h₂).1.2⟩,
      ((hJm m w₁).1 h₁).2⟩⟩
  have hwin : ∀ j, Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) c ⊆
      (P (some (φ₀ (L.sub (Φ.d (κ (σ (j + N)))))))).times := fun j =>
    (Ioo_subset_Ioo (by linarith [(hNj j).2.2.trans_le (min_le_right _ _)])
      (by linarith [(hNj j).2.1, hcw.2])).trans
      (Ioo_subset_times_of_window (fun k => ((xs (φ₀ k)).time : ℝ)) hwk _)
  have hwin' : ∀ j, Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) c ⊆
      (P (some (D.idx (Φ.d (κ (σ (j + N))))))).times := fun j => by
    rw [h.idx_eq]
    exact hwin j
  have hJT : ∀ j, Jm (D.idx (Φ.d (κ (σ (j + N))))) ⊆
      (P (some (D.idx (Φ.d (κ (σ (j + N))))))).times ∩ Iio (T (some (σ (j + N)))) :=
    fun j w hw => ⟨hJ _ hw, ((hJm _ w).1 hw).1.2.trans (hNj j).1⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow, ∀ j,
      μ' (D.idx (Φ.d (κ (σ (j + N))))) = (μ (some (σ (j + N)))).crossRestrict (hJ _) (hJT j) :=
    exists_pi_comp_eq_of_injective
      (F := fun m => ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow)
      (D.strictMono_idx.comp hρN).injective _ fun m => (P (some m)).conjugate.restrict _ (hJ m)
  -- the stage densities and IC-77's slab limit
  have hJi : ∀ j, Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2 +
      ((xs (φ₀ (L.sub (Φ.d (κ (σ (j + N))))))).time : ℝ))
      (c' - xInf.time + ((xs (φ₀ (L.sub (Φ.d (κ (σ (j + N))))))).time : ℝ)) ⊆
        Jm (φ₀ (L.sub (Φ.d (κ (σ (j + N)))))) :=
    fun j w hw => (hJm _ w).2 ⟨⟨by linarith [hw.1, (hNj j).2.1],
      by linarith [hw.2, (hNj j).2.2.trans_le (min_le_left _ _)]⟩, hwin j⟩
  have key := fun j => chartFlowDensityOf_spec hrc ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hwk
    hJ hJc μ' le_rfl (by linarith [hc'w.2]) (L.sub (Φ.d (κ (σ (j + N))))) (hJi j)
  obtain ⟨φ, V, hφ, hVs, hVloc, hVu, hVc, hVp, hV0⟩ :=
    LocalFlowLimit.exists_density_smooth_limit_of_subset_of_total_mass
      (L.restrict (fun j => Φ.d (κ (σ (j + N)))) hρN)
      (fun k => ChartFlowLimit.isSolutionOn_toSolutionOn hb L (Φ.d (κ (σ (k + N)))))
      (ChartFlowLimit.Icc_window_subset_carrier rc) (ChartFlowLimit.Ioo_window_subset_regular rc)
      le_rfl hc'w.1 (by linarith [hc'w.2])
      (chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hJ hJc μ') zero_le_one
      (fun j => (key j).1) (fun j => (key j).2.1) (fun j => (key j).2.2.1)
      (fun j => (key j).2.2.2)
  -- the stage identity (CP-M-b) at the window times below `c'`
  have hstage : ∀ j w (hw : w ∈ Ioo D.lo D.hi) (hwc : w < c'),
      ((μ (some (σ (j + N)))).probability (Subtype.mk w (mem_inter
          (D.times_some (Φ.d (κ (σ (j + N)))) hw)
          (mem_Iio.2 ((hwc.trans hcc).trans (hNj j).1))))).toMeasure.comap
          (D.slice (Φ.d (κ (σ (j + N)))) hw) =
        (riemannianVolumeMeasure (𝓡 n) L.domain (L.pullback (Φ.d (κ (σ (j + N))))
          (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub (Φ.d (κ (σ (j + N)))))))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun
            (chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hJ hJc μ')
            (Φ.d (κ (σ (j + N))))
            (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub (Φ.d (κ (σ (j + N))))), q.val)) := by
    intro j w hw hwc
    have hwσ := D.sub_time_mem_Ioo hw
    have hwJ : w ∈ Jm (D.idx (Φ.d (κ (σ (j + N))))) :=
      (hJm _ w).2 ⟨⟨by linarith [hwσ.1], hwc.trans hcc⟩, hwin' j⟩
    have key₂ := h.comap_slice_eq_withDensity_chartFlowDensityOf hJ hJc μ' (Φ.d (κ (σ (j + N))))
      w hw hwJ ⟨(w + c) / 2, (hJm _ _).2 ⟨⟨by linarith [hwσ.1], by linarith⟩, hwin' j⟩,
        (D.window_openTimes _ ⟨by linarith [hw.1], by linarith⟩).1, by linarith⟩
    rw [hμ' j] at key₂
    exact key₂
  -- the limit identity at the times of `Q` below `c'` (S3′ with Claim 9.23.1, weak form)
  have hφN : StrictMono fun j => φ j + N := fun i j hij => Nat.add_lt_add_right (hφ hij) N
  have hQid : ∀ w (hwQ : w ∈ Φ.Q) (hw : w ∈ Ioo D.lo c'),
      ((μ none).probability (Subtype.mk w (mem_inter (D.times_none (Φ.good w hwQ).1)
          (mem_Iio.2 (hw.2.trans_le (hcc.trans hcT).le))))).toMeasure.comap
          (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q))) := by
    intro w hwQ hw'
    have hwc : w < c' := hw'.2
    have hgood := Φ.good w hwQ
    have hw := hgood.1
    have hab' : w - (xInf.time : ℝ) ∈ Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (c' - xInf.time) :=
      ⟨(D.sub_time_mem_Ioo hw).1, by linarith⟩
    have hwE : w ∉ D.E := hgood.2.1
    have hev₀ : ∀ᶠ k in atTop, w ∈ C.times (some (D.idx k)) := D.eventually_mem_times_some hw hwE
    have hev : ∀ᶠ j in atTop, w ∈ C.times (some (D.idx (Φ.d (κ (σ (φ j + N)))))) :=
      (hρ.comp hφN).tendsto_atTop.eventually hev₀
    refine (eventually_atTop.1 hev).elim fun N' hN' => ?_
    have hψ : StrictMono fun j => φ (j + N') + N :=
      hφN.comp fun i j hij => Nat.add_lt_add_right hij N'
    have hc : ∀ j, w ∈ C.times (some (D.idx (Φ.d (κ (σ (φ (j + N') + N)))))) :=
      fun j => hN' (j + N') (Nat.le_add_left _ _)
    have hS : ∀ j, w ∈ (P (some (D.idx (Φ.d (κ (σ (φ (j + N') + N))))))).times ∩
        Iio (T (some (σ (φ (j + N') + N)))) :=
      fun j => ⟨D.times_some _ hw, (hwc.trans hcc).trans (hNj (φ (j + N'))).1⟩
    have htend : Tendsto (fun j =>
        w - ((xs (φ₀ (L.sub (Φ.d (κ (σ (φ (j + N') + N))))))).time : ℝ)) atTop
        (𝓝 (w - xInf.time)) :=
      tendsto_const_nhds.sub (D.tendsto_base_time.comp (hρ.comp hψ).tendsto_atTop)
    have hSc : ((P none).times ∩ Iio (T none)).OrdConnected :=
      ((D.timewise w ⟨(P none).subset (D.times_none hw), hwE⟩ _
        (Φ.strictMono_d.comp hκ)).ordConnected_times none).inter ordConnected_Iio
    have hlater : ∃ s ∈ (P none).times ∩ Iio (T none), w < s :=
      ⟨(w + c) / 2, ⟨D.times_none ⟨by linarith [hw.1, hwc, hcc], by linarith [hw.2, hch]⟩,
        mem_Iio.2 (by linarith [hwc, hcc, hcT])⟩, by linarith [hwc, hcc]⟩
    exact Φ.comap_map_eq_withDensity_of_conjugateFlowConvergesWithinOnCompacts hκ
      (S := fun o => (P (o.map (D.idx ∘ Φ.d ∘ κ))).times ∩ Iio (T o))
      (fun _ => inter_subset_left) (fun o s hs t ht hst => ⟨hs, hst.trans_lt ht.2⟩) hμ hSc hwQ
      ⟨D.times_none hw, (hwc.trans hcc).trans hcT⟩ hlater
      (chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hJ hJc μ')
      (ψ := fun j => σ (φ (j + N') + N)) (hσ.comp hψ).tendsto_atTop hab' hVs.continuousOn
      (fun K hK hKc => (hVu K hK hKc).seq_tendstoUniformlyOn (fun j => j + N')
        (tendsto_add_atTop_nat N'))
      ((htend.eventually (Ioo_mem_nhds hab'.1 hab'.2)).mono fun j hj =>
        ((L.restrict (fun j => Φ.d (κ (σ (j + N)))) hρN).contMDiffOn_pullbackFun _
          (fun j => (key j).1) (φ (j + N'))).continuousOn.comp_continuous
          (continuous_const.prodMk continuous_subtype_val) fun q => ⟨hj, q.2⟩)
      hc hS (Eventually.of_forall fun j => hstage (φ (j + N')) w hw hwc)
  -- the limit density on the slab (S5, positivity, step 6)
  have hlim := X.eq_of_forall_mem_Q_of_pos hheat hconj hpos (hv none) (hcc.trans hch).le
    (hcc.trans hcT).le (Ioo_subset_Ioo_right hc'w.2.le)
    (fun w hw => ⟨(D.sub_time_mem_Ioo (hsub hw)).1, sub_lt_sub_right hw.2 _⟩) hVs hVp hV0 hQid
  -- the stage version of `v` (step 4)
  have hstageEq : ∀ j w (hw : w ∈ Ioo D.lo D.hi) (hwc : w < c'),
      w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub (Φ.d (κ (σ (j + N))))) < c' - xInf.time →
      ∀ q : L.domain, ENNReal.ofReal (L.pullbackFun
          (chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hJ hJc μ')
          (Φ.d (κ (σ (j + N))))
          (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub (Φ.d (κ (σ (j + N))))), q.val)) =
        ENNReal.ofReal (v (some (σ (j + N))) ((D.chart (Φ.d (κ (σ (j + N))))).toSpaceTime
          (D.toCarrier _ q, ⟨w, (D.window_openTimes _ (Ioo_subset_Icc_self hw)).1⟩))) := by
    intro j w hw hwc hwτ q
    obtain ⟨hcv, hid⟩ := hv (some (σ (j + N))) (D.chart (Φ.d (κ (σ (j + N))))) w
      (D.window_openTimes _ (Ioo_subset_Icc_self hw)) ((hwc.trans hcc).trans (hNj j).1)
    exact Realization.ofReal_eq_of_comap_slice_eq h.isSmooth _ hw _
      (((L.restrict (fun j => Φ.d (κ (σ (j + N)))) hρN).contMDiffOn_pullbackFun _
        (fun j => (key j).1) j).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val)
        fun q => ⟨⟨(D.window _ w hw).1, hwτ⟩, q.2⟩) hcv (hstage j w hw hwc) hid q
  -- the transfer to `φ_∞` (IC-77's chart convergence, `ℝ × L.Q → ℝ × ULift M'`)
  have hF : CInfLocConvergesOn (n := n)
      (Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (c' - xInf.time) ×ˢ (L.domain : Set L.Q))
      (fun k => L.pullbackFun
        (chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hJ hJc μ')
        (Φ.d (κ (σ (φ k + N))))) V :=
    cInfLocConvergesOn_of_finrank hVloc hVc
  exact ⟨fun k => φ k + N, hφN, X.cInfLocConvergesOn_of_forall_ofReal_eq hheat hconj
    (hcc.trans hch).le (ρ := fun k => σ (φ k + N)) (hρN.comp hφ) hF
    (fun k => (L.restrict (fun j => Φ.d (κ (σ (j + N)))) hρN).contMDiffOn_pullbackFun _
      (fun j => (key j).1) (φ k)) hVs hlim fun k => hstageEq (φ k)⟩

/-- **Theorem 9.21(f) chartwise for `φ_∞`, given positivity** (A0d's `hf` for every `κ`; Def 6.7
/ Def 6.10 for the conjugate heat flows, retained set `J₀` arbitrary; Claim 9.23.4(a) for the
identification of the limit density; Lemma 6.9 for weak convergence at fixed times). The domain is
V-9's: chart times in `interior lim.times = (lo, hi)` and below `T none`. The hypothesis `hpos` is
the positivity on `M'` of limit densities of conjugate heat flows of `X^∞`
(`exists_subseq_cInfLocConvergesOn_slab`; discharged in `conjugateTendsto_toRegularChart`).
Proof: reindexing along `Option.map_comp_map`
(`ConjugateTendsto.reindex_congr`); the domain is the increasing union of the slabs
`(lo, c_i)`, `c_i ↑ min hi (T none)` (`CInfLocConvergesOn.iUnion_of_directed`); on each slab every
subsequence has a convergent further subsequence (`exists_subseq_cInfLocConvergesOn_slab`), so the
sequence converges (`CInfLocConvergesOn.of_forall_subseq`). Plan S-L9. -/
theorem KernelExtension.conjugateTendsto_toRegularChart_of_pos [NeZero n] {α : ℝ}
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    (hpos : ∀ (c : ℝ) (hc : c ≤ D.hi)
      (μ' : ((P none).flow.restrict
        ((Ioo_subset_Ioo_right hc).trans D.times_none)).ConjugateHeatFlow) (a b : ℝ),
      Ioo a b ⊆ Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (rc ^ 2 / 3) →
      (∀ w ∈ Ioo D.lo c, w - (xInf.time : ℝ) ∈ Ioo a b) → ∀ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo a b ×ˢ (L.domain : Set L.Q)) →
      (∀ σ ∈ Ioo a b, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * V (σ, x.val))) σ) →
      (∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ V z) →
      (∀ w (hw : w ∈ Ioo D.lo c), (μ'.probability ⟨w, hw⟩).toMeasure.comap
          (fun p : D.spaceOpens => X.map w (Ioo_subset_Ioo_right hc hw) ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q)))) →
      ∀ w ∈ Ioo D.lo c, ∀ p : D.spaceOpens, 0 < V (w - xInf.time, (p.1 : L.Q))) :
    ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)) := by
  intro κ hκ
  have hfg : Option.map (D.idx ∘ Φ.d ∘ κ) = Option.map (D.idx ∘ Φ.d) ∘ Option.map κ :=
    (Option.map_comp_map κ (D.idx ∘ Φ.d)).symm
  refine ConjugateTendsto.reindex_congr hfg HEq.rfl HEq.rfl HEq.rfl ?_
  intro T hT μ v J₀ hμ hv
  have : LocallyCompactSpace (X.toRegularChart hheat hconj).Carrier :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 (X.toRegularChart hheat hconj).dim)
  have hint : interior (X.toRegularChart hheat hconj).times = Ioo D.lo D.hi := interior_Ioo
  rcases le_or_gt (min D.hi (T none)) D.lo with hle | hlt
  · -- the domain is empty
    refine CInfLocConvergesOn.mono (S := ∅) ⟨fun _ _ x hx => False.elim hx,
      fun c _ K _ hK p ε _ => ⟨0, fun k _ r _ x hx => False.elim (hK hx).2⟩⟩ fun z hz => ?_
    have h₁ : z.1 ∈ Ioo D.lo D.hi := hint ▸ hz.1
    exact absurd (h₁.1.trans (lt_min h₁.2 hz.2)) (not_lt.2 hle)
  -- the slabs `(lo, u i)`, `u i ↑ min hi (T none)`
  obtain ⟨u, hu, hu₁, hu₂⟩ := exists_seq_strictMono_tendsto' hlt
  refine (CInfLocConvergesOn.iUnion_of_directed
    (S := fun i : ℕ => {z : ℝ × (X.toRegularChart hheat hconj).Carrier | z.1 ∈ Ioo D.lo (u i)})
    (fun i => isOpen_Ioo.preimage continuous_fst)
    (Monotone.directed_le fun i j hij z hz => ⟨hz.1, hz.2.trans_le (hu.monotone hij)⟩)
    fun i => ?_).mono fun z hz => ?_
  · refine CInfLocConvergesOn.of_forall_subseq (isOpen_Ioo.preimage continuous_fst)
      fun σ hσ => ?_
    have h₁ := hu₁ i
    have h₂ := min_le_left D.hi (T none)
    have h₃ := min_le_right D.hi (T none)
    exact X.exists_subseq_cInfLocConvergesOn_slab hheat hconj h hb hwk hpos hκ hT hμ hv
      (c := (u i + min D.hi (T none)) / 2) h₁.1 (by linarith only [h₁.2])
      (by linarith only [h₁.2, h₂]) (by linarith only [h₁.2, h₃]) hσ
  · have h₁ : z.1 ∈ Ioo D.lo D.hi := hint ▸ hz.1
    obtain ⟨i, hi⟩ := (hu₂.eventually (lt_mem_nhds (lt_min h₁.2 hz.2))).exists
    exact mem_iUnion.2 ⟨i, h₁.1, hi⟩

/-- **The atlas member of `φ_∞`, given positivity** (Theorem 9.21 for the chart `φ_∞` of the proof
of Lemma 9.23, with field (f) on V-9's domain: chart times in `interior lim.times = (lo, hi)` and
below `T none`; Def 6.7 / Def 6.10, Lemma 6.9 and Claim 9.23.4(a) through
`conjugateTendsto_toRegularChart_of_pos`). A0d's `exists_convergenceChart_of_conjugateTendsto`
with its `hf` discharged and `hsm := h.isSmooth`. Plan S-L9. -/
theorem KernelExtension.exists_convergenceChart_of_pos [NeZero n] {α : ℝ}
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    (hpos : ∀ (c : ℝ) (hc : c ≤ D.hi)
      (μ' : ((P none).flow.restrict
        ((Ioo_subset_Ioo_right hc).trans D.times_none)).ConjugateHeatFlow) (a b : ℝ),
      Ioo a b ⊆ Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) (rc ^ 2 / 3) →
      (∀ w ∈ Ioo D.lo c, w - (xInf.time : ℝ) ∈ Ioo a b) → ∀ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo a b ×ˢ (L.domain : Set L.Q)) →
      (∀ σ ∈ Ioo a b, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * V (σ, x.val))) σ) →
      (∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ V z) →
      (∀ w (hw : w ∈ Ioo D.lo c), (μ'.probability ⟨w, hw⟩).toMeasure.comap
          (fun p : D.spaceOpens => X.map w (Ioo_subset_Ioo_right hc hw) ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q)))) →
      ∀ w ∈ Ioo D.lo c, ∀ p : D.spaceOpens, 0 < V (w - xInf.time, (p.1 : L.Q))) :
    ∃ K : ConvergenceChart (fun o => P (o.map (D.idx ∘ Φ.d)))
        (C.reindex (Option.map (D.idx ∘ Φ.d))) J,
      K.lim = X.toRegularChart hheat hconj ∧ ∀ k, K.chart k = D.chart (Φ.d k) :=
  X.exists_convergenceChart_of_conjugateTendsto hheat hconj h.isSmooth
    (X.conjugateTendsto_toRegularChart_of_pos hheat hconj h hb hwk hpos)

/-- **Theorem 9.21(f) chartwise for `φ_∞`: A0d's `hf`** (F0's field (f), the hereditary
`ConjugateTendsto`, for the chart `φ_∞ = X.toRegularChart` of the proof of Lemma 9.23, along every
`κ`; Def 6.7 / Def 6.10 for the flows, Lemma 6.9 for the weak convergence at the times of `Q`,
Claim 9.23.4(a) for the densities). The domain is V-9's: chart times in
`interior lim.times = (lo, hi)` and below `T none`. Proof: `conjugateTendsto_toRegularChart_of_pos`
with its positivity hypothesis discharged by `pos_of_comap_eq_withDensity`. Plan S-L9. -/
theorem KernelExtension.conjugateTendsto_toRegularChart [NeZero n] {α : ℝ}
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)) :=
  X.conjugateTendsto_toRegularChart_of_pos hheat hconj h hb hwk
    fun _ hc μ' _ _ hab hcab _ hV hpde hV0 hμ' =>
      X.pos_of_comap_eq_withDensity hc μ' hab hcab hV hpde hV0 hμ'

/-- **The atlas member of `φ_∞`** (Theorem 9.21 for the chart `φ_∞` of the proof of Lemma 9.23,
with field (f) on V-9's domain: chart times in `interior lim.times = (lo, hi)` and below
`T none`; Def 6.7 / Def 6.10, Lemma 6.9 and Claim 9.23.4(a) through
`conjugateTendsto_toRegularChart`). A0d's `exists_convergenceChart_of_conjugateTendsto` with its
`hf` discharged and `hsm := h.isSmooth`. Plan S-L9. -/
theorem KernelExtension.exists_convergenceChart_of_isChartRealization [NeZero n] {α : ℝ}
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    ∃ K : ConvergenceChart (fun o => P (o.map (D.idx ∘ Φ.d)))
        (C.reindex (Option.map (D.idx ∘ Φ.d))) J,
      K.lim = X.toRegularChart hheat hconj ∧ ∀ k, K.chart k = D.chart (Φ.d k) :=
  X.exists_convergenceChart_of_conjugateTendsto hheat hconj h.isSmooth
    (X.conjugateTendsto_toRegularChart hheat hconj h hb hwk)

end Chart

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
