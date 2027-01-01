/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenRestrictionVolume
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Bamler.MetricFlow.Lemma923ChartOpen
import RicciFlow.Bamler.MetricFlow.LimitMapVagueConvergence
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitMovingStageSlab

/-!
# The density identity at a time of `Q` (lane L6c, step S3)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, the fourth claim environment of that proof (Claim 9.23.4), assertion (a), at
one time `w` of the countable dense set `Q` of good times, in sequence form. The data:

* the limit maps `φ_{∞,w} : M' → X^∞_w` (`LimitMap.map`, Claim 9.23.3) on `M' = D.spaceOpens`;
* stage densities `u` on the manifolds of the local flow limit `L`, whose pull-backs along
  `d ∘ ψ` converge on a slab `(a, b) × domain` to `v` (the output of
  `LocalFlowLimit.exists_density_smooth_limit_of_subset`, IC-77 S1a), with
  `w - t(x_∞) ∈ (a, b)`;
* the stage identities `φ_{k,w}^* ν_k = u_k(w - τ_k, ·) d(φ_k^* g_k)` at the moving L-times
  `w - τ_k`, `k = d(ψ n)`;
* `W₁` convergence in `Z_w` of the embedded stage measures `ν_n` to the embedded `ν'` on `X^∞_w`
  (Claim 9.23.1, the first claim environment, for conjugate heat flows; its kernel form
  `eventually_wassersteinOnePrimal_kernel_le` for conjugate heat kernels).

The conclusion is `φ_{∞,w}^* ν' = v(w - t(x_∞), ·) dg'_w` on `M'`.

## Main results

* `comap_withDensity_of_measurableEmbedding`, `comap_val_eq_withDensity_restrictOpen`: pulling a
  density identity back along a measurable embedding, and restricting it to an open subset of a
  manifold (with `riemannianVolumeMeasure_restrictOpen_eq_comap`).
* `Realization.continuous_slice`, `Realization.measurableEmbedding_slice_domain`,
  `Realization.measurableEmbedding_slice_spaceOpens`, `LimitMap.measurableEmbedding_map_of_mem_Q`:
  the slice maps `φ_{k,w}` (on the limit domain and on `M'`) and the pulled-back limit map
  `φ_{∞,w}` at a time of `Q` are measurable embeddings, with no hypothesis (continuous, injective,
  σ-compact domain: the σ-compact Lusin–Souslin lemma of the library). These discharge S2's `hemb`
  and `hφm`; the route is reviewer R-S2's.
* `LimitMap.isOpenEmbedding_map_of_mem_Q`: at a time of `Q` the limit map `φ_{∞,w}` is an open
  embedding, for every `Φ` (the probe form's `hopen`): an extension `X` exists
  (`LimitMap.exists_kernelExtension`, Claim 9.23.5(a)), `X.map w = Φ.map w`
  (`KernelExtension.map_eq`) and `X.map w` is an open embedding (Air's
  `KernelExtension.isOpenEmbedding_map`, Claim 9.23.7(b), CP-B).
* `LimitMap.comap_map_eq_withDensity_of_eventually_spaceOpens`: **S3 with the weakest hypotheses
  found**: the stage data on `M'` and only on a tail, `ψ → ∞`, and no openness or measurability
  hypothesis.
* `LimitMap.comap_map_eq_withDensity_of_eventually`: the same with the stage data on the limit
  domain (the form in which CP-M produces it), only on a tail.
* `LimitMap.comap_map_eq_withDensity`: **S3 in the form of the scout probe**
  (the project notes, l.303).

## Proof, and the paper's route

The paper (proof of Claim 9.23.4(a)) compares two limits at a time `t ∈ Q`: the pulled-back
densities converge smoothly, and the pulled-back measures
`(ṽ_{i,t} ∘ φ_{i,t}) d(φ_{i,t}^* g^i_t) = d(φ_{i,t}^* μ̃_{i,t})` converge weakly to
`d(φ_{∞,t}^* μ̃_{∞,t})` by Claims 9.23.1 and 9.23.3. Here:

* the weak convergence on `M'` is S2 (IC-83,
  `LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding`), from
  `W₁` convergence in `Z_w`;
* the stage identity is restricted from the limit domain to `M'`
  (`comap_val_eq_withDensity_restrictOpen`);
* the densities converge locally uniformly at the moving stages `w - τ_k → w - t(x_∞)`
  (S1b, `LocalFlowLimit.tendstoLocallyUniformly_pullbackFun_of_tendsto_of_subset`, IC-77), and the
  pulled-back metrics in `C⁰` on compacts
  (`LocalFlowLimit.eventually_metricDerivNormSupOn_pullback_lt`, transported to `M'` by
  `metricDerivNormSupOn_restrictOpen`);
* the identification is Q2's core `eq_withDensity_of_tendsto_integral` on `N = M'`.

Differences from the paper: S3 is only the identification step of (a), at one time of `Q`; the
smooth convergence of the densities and the conjugate heat equation of the limit are S1a's output,
here the hypotheses `hvc`, `hvu`. The stage times are the re-centred L-times `w - τ_k`, which
move with `k`. The weak convergence on `M'`, which the paper reads off Claims 9.23.1 and 9.23.3,
is proved (S2) from `W₁` convergence in `Z_w` and the uniform convergence of the slice maps on
compacts. Openness of `φ_{∞,w}(M')` is not used (see below).

## The hypotheses (answers to the lead's questions)

* **`hopen` and `hemb` are not needed.** Q2's `comap_eq_withDensity_of_tendsto_integral` uses its
  open embedding `hι'` only to make `ν'.comap ι'` finite on compacts; for the probability measure
  `ν'` every pull-back is finite (Mathlib's instance `IsFiniteMeasure_comap`), so the underlying
  `eq_withDensity_of_tendsto_integral` is applied directly, and Q2's `_of_isOpenEmbedding` form is
  not used. S2 needs the measurable embeddings `hφm` (of `φ_{∞,w}` on `M'`) and `hemb` (of the
  slices on `M'`); both hold unconditionally (`LimitMap.measurableEmbedding_map_of_mem_Q`,
  `Realization.measurableEmbedding_slice_spaceOpens`), without CP-B.
* `hψ : StrictMono ψ` is used only through `Tendsto ψ atTop atTop` (the metric convergence uses
  `eventually_metricDerivNormSupOn_pullback_lt`, which needs only `d ∘ ψ → ∞`).
* `hcont` and `hν` are needed only on a tail (as R-S1 A1 found for S1c): the proof runs along
  `ψ (· + N)`. `hc` appears in the type of `hW` and is kept for every `n`; it holds on a tail
  (`Realization.eventually_mem_times_some`), so a consumer shifts `ψ`.
* `ha : (s + t)/2 ≤ a` and `hb : b ≤ t` are not needed: the re-centred time `w - t(x_∞)` lies in
  the open convergence window for every `w` of the window (`Realization.sub_time_mem_Ioo`). The
  probe form discharges this condition from `ha`, `hb` and `hab`, as S1c does.

## Labels

Everything here is **P** given its hypotheses; the theorems quantify over `Φ : LimitMap D`, which
exists under `Realization.MassPos` (`Realization.exists_limitMap`, **C on `MassPos`**).
`LimitMap.isOpenEmbedding_map_of_mem_Q` is **C** on statement-level grounds: it is Claim 9.23.7(b)
at the times of `Q` on the corrected domain (the realization's open window `(lo, hi)`, which
excludes `t_max`, and `M' = D.space`), and it depends on `Φ`. Its proof goes through Air's
`LimitMap.exists_kernelExtension` and `KernelExtension.isOpenEmbedding_map`; nothing else here
depends on it. There is no K and no named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
  (riemannianVolumeMeasure_restrictOpen_eq_comap)
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### Restricting a density identity to an open subset -/

section Restriction

/-- **Pulling a density back along a measurable embedding**:
`(f dμ).comap g = (f ∘ g) d(μ.comap g)`. -/
theorem comap_withDensity_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {g : α → β} (hg : MeasurableEmbedding g) (μ : Measure β)
    (f : β → ℝ≥0∞) : (μ.withDensity f).comap g = (μ.comap g).withDensity fun x => f (g x) := by
  ext s hs
  rw [hg.comap_apply, withDensity_apply _ (hg.measurableSet_image.2 hs), withDensity_apply _ hs,
    hg.restrict_comap, ← hg.lintegral_map (μ := (μ.restrict (g '' s)).comap g) f, hg.map_comap,
    Measure.restrict_restrict hg.measurableSet_range,
    inter_eq_right.2 (image_subset_range g s)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N]

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **A density identity restricts to an open subset**: if a measure `ν` on `X` pulls back along
a measurable embedding `ι : N → X` to `F dvol(g)`, then it pulls back along `ι` restricted to an
open `U ⊆ N` to `F|_U dvol(g|_U)`. This is the step from the limit domain to `M'` in Claim
9.23.4(a) (`riemannianVolumeMeasure_restrictOpen_eq_comap`). -/
theorem comap_val_eq_withDensity_restrictOpen (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens N) [SigmaCompactSpace U] {X : Type*} [MeasurableSpace X]
    {ι : N → X} (hι : MeasurableEmbedding ι) (ν : Measure X) {F : N → ℝ≥0∞}
    (hν : ν.comap ι = (riemannianVolumeMeasure I N g).withDensity F) :
    ν.comap (fun p : U => ι p) =
      (riemannianVolumeMeasure I U (g.restrictOpen U)).withDensity fun p => F p := by
  have : BorelSpace N := borelSpace_borelOf N
  have : BorelSpace U := borelSpace_borelOf U
  have hval : MeasurableEmbedding (Subtype.val : U → N) := U.isOpenEmbedding'.measurableEmbedding
  rw [riemannianVolumeMeasure_restrictOpen_eq_comap,
    ← comap_withDensity_of_measurableEmbedding hval, ← hν,
    Measure.comap_comap hval.measurableSet_image' hι.injective hι.measurableSet_image']
  rfl

end Restriction

/-! ### Measurable slices and limit maps -/

section Realization

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime} {D : Realization P C J H L τ xInf xs}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

/-- **The slice maps of a realization are continuous**: `φ_{k,w}` is `1`-Lipschitz from the
pulled-back metric `φ_k^* g_k` at the L-time `w - τ_k` (`Realization.edist_slice_le`), whose
distance balls are neighbourhoods. -/
theorem Realization.continuous_slice (D : Realization P C J H L τ xInf xs) (k : ℕ) {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi) : Continuous (D.slice k hw) := by
  refine continuous_iff_continuousAt.2 fun p => EMetric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [setOf_riemannianEDistOf_lt_mem_nhds (L.pullback k (w - τ (L.sub k))) p hε]
    with q hq
  rw [edist_comm]
  exact (D.edist_slice_le k hw p q).trans_lt hq

/-- **The slice maps of a realization are measurable embeddings**, with no hypothesis: `φ_{k,w}`
is continuous (`Realization.continuous_slice`) and injective (the chart slice and the map into
the chart are), and the limit domain is σ-compact, so the σ-compact Lusin–Souslin lemma
`measurableEmbedding_of_continuous_of_injective_of_sigmaCompact` applies. This is the statement
of the scout's S0′ (`L6cProbe.lean` l.268). Air's CP-M slice lemmas, which assume smoothness of
the realization, follow from it (R-S3 A2). Credit: reviewer R-S2. -/
theorem Realization.measurableEmbedding_slice_domain (D : Realization P C J H L τ xInf xs)
    (k : ℕ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) : MeasurableEmbedding (D.slice k hw) := by
  have : BorelSpace L.domain := borelSpace_borelOf _
  refine Bamler.MetricFlow.measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
    (D.continuous_slice k hw) fun a b hab => ?_
  have ht : w ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self hw)).1
  have hab' : (D.chart k).slice ⟨w, ht⟩ (D.toCarrier k a) =
      (D.chart k).slice ⟨w, ht⟩ (D.toCarrier k b) := hab
  exact D.injective_toCarrier k ((D.chart k).injective_slice _ hab')

/-- **The slice maps restricted to `M'` are measurable embeddings**, with no hypothesis (the
hypothesis `hemb` of S2 on `M'`): `Realization.measurableEmbedding_slice_domain` composed with
the inclusion of the open set `M'`. -/
theorem Realization.measurableEmbedding_slice_spaceOpens (D : Realization P C J H L τ xInf xs)
    (k : ℕ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    MeasurableEmbedding fun p : D.spaceOpens => D.slice k hw p.1 := by
  have : BorelSpace L.domain := borelSpace_borelOf _
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  exact (D.measurableEmbedding_slice_domain k hw).comp
    D.spaceOpens.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding

/-- **The pulled-back limit map at a time of `Q` is a measurable embedding of `M'`**, with no
hypothesis (the hypothesis `hφm` of S2): `φ_{∞,w}` is a topological embedding of the limit
domain's subset `M'` (`LimitMap.isEmbedding`, Claim 9.23.3), and `M'` is σ-compact (Air's CP-C,
`LocalFlowLimit.sigmaCompactSpace_opens`), so the σ-compact Lusin–Souslin lemma applies.
Openness (CP-B) is not used. Credit: reviewer R-S2. -/
theorem LimitMap.measurableEmbedding_map_of_mem_Q (Φ : LimitMap D) {w : ℝ} (hwQ : w ∈ Φ.Q) :
    MeasurableEmbedding fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩ := by
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  refine Bamler.MetricFlow.measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
    ((Φ.isEmbedding w hwQ).continuous.comp (continuous_subtype_val.subtype_mk _))
    fun a b hab => ?_
  exact Subtype.ext (congrArg Subtype.val ((Φ.isEmbedding w hwQ).injective hab))

/-- **The limit map at a time of `Q` is an open embedding** (Claim 9.23.7(b) at the times of `Q`,
for every `Φ`; the hypothesis `hopen` of the probe form): Claim 9.23.5(a) gives an extension `X`
(`LimitMap.exists_kernelExtension`), whose map at `w ∈ Q` is `Φ.map w` (`KernelExtension.map_eq`)
and an open embedding into `X^∞_w` (Air's `KernelExtension.isOpenEmbedding_map`, CP-B). -/
theorem LimitMap.isOpenEmbedding_map_of_mem_Q (Φ : LimitMap D) {w : ℝ} (hwQ : w ∈ Φ.Q) :
    IsOpenEmbedding (Φ.map w hwQ) := by
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  rw [← X.map_eq w hwQ]
  exact X.isOpenEmbedding_map (Φ.good w hwQ).1

/-! ### The density identity at a time of `Q` -/

/-- **The core of S3** (Claim 9.23.4(a) at a time `w ∈ Q`): the form
`LimitMap.comap_map_eq_withDensity_of_eventually_spaceOpens` with the re-centred time
`w - t(x_∞)` assumed in the open convergence window `((s + t)/2, t)` of `L` and the measurable
embedding `hφm` assumed (so that the probe form consumes its `hopen`). Along the tail `ψ (· + N)`
on which the stage data hold, S2 gives the vague convergence of the pulled-back stage measures on
`M'`, S1b the locally uniform convergence of the densities at the moving stages, and the
convergence of the pulled-back metrics transfers to `M'`; Q2's core identifies the limit. -/
private theorem LimitMap.comap_map_eq_withDensity_core (Φ : LimitMap D) {w : ℝ}
    (hwQ : w ∈ Φ.Q) (hσ₀ : w - (xInf.time : ℝ) ∈ Ioo ((s + t) / 2) t)
    (hφm : MeasurableEmbedding fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩)
    (u : ∀ i, ℝ → M i → ℝ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {a b : ℝ}
    (hab : w - (xInf.time : ℝ) ∈ Ioo a b) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ψ n))) v atTop K)
    (hcont : ∀ᶠ n in atTop, Continuous fun p : D.spaceOpens =>
      L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), (p.1 : L.Q)))
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (hν : ∀ᶠ n in atTop, (ν n : Measure _).comap
        (fun p : D.spaceOpens => D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))))).restrictOpen
          D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal
          (L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), (p.1 : L.Q))))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hW : Tendsto (fun n => wassersteinOnePrimal
      ((ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩))) atTop (𝓝 0)) :
    (ν' : Measure _).comap (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (v (w - (xInf.time : ℝ), (p.1 : L.Q))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcont.and hν)
  have hN' : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hψ' : Tendsto (fun n => ψ (n + N)) atTop atTop := hψ.comp hN'
  have hk : Tendsto (fun n => Φ.d (ψ (n + N))) atTop atTop :=
    Φ.strictMono_d.tendsto_atTop.comp hψ'
  have hσ : Tendsto (fun n => w - τ (L.sub (Φ.d (ψ (n + N))))) atTop
      (𝓝 (w - (xInf.time : ℝ))) :=
    tendsto_const_nhds.sub (D.tendsto_base_time.comp hk)
  have hvu' : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ψ (n + N)))) v atTop K :=
    fun K hKs hKc U hU => hN'.eventually (hvu K hKs hKc U hU)
  -- S2 along the tail: vague convergence of the pulled-back stage measures on `M'`
  have hconv := Φ.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding
    hwQ hφm hψ' (fun n => hc (n + N)) (fun n => D.measurableEmbedding_slice_spaceOpens _ _)
    (fun n => ν (n + N)) ν' (hW.comp hN')
  refine eq_withDensity_of_tendsto_integral (I := 𝓘(ℝ, E))
    (hs := fun n => (L.pullback (Φ.d (ψ (n + N))) (w - τ (L.sub (Φ.d (ψ (n + N)))))).restrictOpen
      D.spaceOpens)
    (hRef := (L.metric.restrictOpen L.domain).restrictOpen D.spaceOpens)
    (fun K hK ε hε => ?_)
    (w := fun n p => L.pullbackFun u (Φ.d (ψ (n + N)))
      (w - τ (L.sub (Φ.d (ψ (n + N)))), (p.1 : L.Q)))
    (fun n => (hN (n + N) (Nat.le_add_left N n)).1) ?_ _
    fun f hf hfc _ => (hconv f hf hfc).congr fun n => by
      rw [(hN (n + N) (Nat.le_add_left N n)).2]
  · -- the pulled-back metrics converge in `C⁰` on compacts of `M'`
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hσ.prodMk hk).eventually
      (L.eventually_metricDerivNormSupOn_pullback_lt hσ₀ (hK.image continuous_subtype_val) 0 hε))
    exact ⟨n₀, fun n hn =>
      (metricDerivNormSupOn_restrictOpen _ _ _ D.spaceOpens K 0).trans_lt (hn₀ n hn)⟩
  · -- the densities converge locally uniformly on `M'` (S1b on the limit domain)
    exact (L.tendstoLocallyUniformly_pullbackFun_of_tendsto_of_subset u hvc hvu' hab hσ).comp
      Subtype.val continuous_subtype_val

/-- **S3: Claim 9.23.4(a) at a time `w ∈ Q`, with the weakest hypotheses found** (the fourth claim
environment in the proof of Lemma 9.23, assertion (a), in sequence form; L6c step S3). Let the
pulled-back stage densities `L.pullbackFun u (d (ψ n))` converge to `v` on a slab
`(a, b) × domain` containing the time `w - t(x_∞)` (IC-45's slab output, S1a), with `ψ → ∞`. If,
on a tail, the stage densities at the moving stages `w - τ_k` are continuous on `M'` and the
stage measures `ν_n` on `X^{idx(d(ψ n))}_w` pull back to `M'` as `u_k(w - τ_k, ·) dg_k`, and if
their embeddings converge in `W₁` (inside `Z_w`) to the embedding of `ν'` (Claim 9.23.1), then
`φ_{∞,w}^* ν' = v(w - t(x_∞), ·) dg'_w` on `M'`. No openness or measurability hypothesis on
`φ_{∞,w}` (Claim 9.23.3) or on the slices is needed (`LimitMap.measurableEmbedding_map_of_mem_Q`,
`Realization.measurableEmbedding_slice_spaceOpens`). -/
theorem LimitMap.comap_map_eq_withDensity_of_eventually_spaceOpens (Φ : LimitMap D) {w : ℝ}
    (hwQ : w ∈ Φ.Q) (u : ∀ i, ℝ → M i → ℝ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {a b : ℝ}
    (hab : w - (xInf.time : ℝ) ∈ Ioo a b) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ψ n))) v atTop K)
    (hcont : ∀ᶠ n in atTop, Continuous fun p : D.spaceOpens =>
      L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), (p.1 : L.Q)))
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (hν : ∀ᶠ n in atTop, (ν n : Measure _).comap
        (fun p : D.spaceOpens => D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))))).restrictOpen
          D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal
          (L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), (p.1 : L.Q))))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hW : Tendsto (fun n => wassersteinOnePrimal
      ((ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩))) atTop (𝓝 0)) :
    (ν' : Measure _).comap (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (v (w - (xInf.time : ℝ), (p.1 : L.Q))) :=
  LimitMap.comap_map_eq_withDensity_core Φ hwQ (D.sub_time_mem_Ioo (Φ.good w hwQ).1)
    (Φ.measurableEmbedding_map_of_mem_Q hwQ) u hψ hab hvc hvu hcont hc ν hν ν' hW

/-- **S3 with the stage data on the limit domain**, on a tail (Claim 9.23.4(a) at a time `w ∈ Q`,
the fourth claim environment in the proof of Lemma 9.23; L6c step S3). As
`LimitMap.comap_map_eq_withDensity_of_eventually_spaceOpens`, with the stage continuity and the
stage identities stated on the limit domain of `L` (the form produced by Air's CP-M) and required
only for large `n`; they restrict to `M'` (`comap_val_eq_withDensity_restrictOpen`, the slices
being measurable embeddings by `Realization.measurableEmbedding_slice_domain`). -/
theorem LimitMap.comap_map_eq_withDensity_of_eventually (Φ : LimitMap D) {w : ℝ}
    (hwQ : w ∈ Φ.Q) (u : ∀ i, ℝ → M i → ℝ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {a b : ℝ}
    (hab : w - (xInf.time : ℝ) ∈ Ioo a b) {v : ℝ × L.Q → ℝ}
    (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ψ n))) v atTop K)
    (hcont : ∀ᶠ n in atTop, Continuous fun q : L.domain =>
      L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), q.val))
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (hν : ∀ᶠ n in atTop, (ν n : Measure _).comap (D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
        (L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n)))))).withDensity
        fun q => ENNReal.ofReal (L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), q.val)))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hW : Tendsto (fun n => wassersteinOnePrimal
      ((ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩))) atTop (𝓝 0)) :
    (ν' : Measure _).comap (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (v (w - (xInf.time : ℝ), (p.1 : L.Q))) :=
  Φ.comap_map_eq_withDensity_of_eventually_spaceOpens hwQ u hψ hab hvc hvu
    (hcont.mono fun _ h => h.comp continuous_subtype_val) hc ν
    (hν.mono fun n h => (comap_val_eq_withDensity_restrictOpen _ D.spaceOpens
      (D.measurableEmbedding_slice_domain (Φ.d (ψ n)) (Φ.good w hwQ).1) _ h :)) ν' hW

/-- **S3 in the form of the scout probe** (`L6cProbe.lean`, l.303; Claim 9.23.4(a) at a time
`w ∈ Q`, the fourth claim environment in the proof of Lemma 9.23, sequence form; L6c step S3).
IC-45's slab output `v` along `d ∘ ψ` on `(a, b) × domain` with `(s + t)/2 ≤ a`, `b ≤ t` and
`w - t(x_∞) ∈ (a, b)`, stage identities at the moving stages `w - τ_k`, measurable slices, and
`W₁` convergence of the embedded stage measures in `Z_w`: the pull-back of the limit measure to
`M'` by `φ_{∞,w}` (an open embedding, Air's CP-B (7b), here a hypothesis) is
`v(w - t(x_∞), ·) dg'_w`. The window condition on `w - t(x_∞)` is discharged from `ha`, `hb` and
`hab`; the weaker forms (`LimitMap.comap_map_eq_withDensity_of_eventually`) show that `ha`, `hb`,
`hopen`, `hemb`, strict monotonicity of `ψ` and the stage data for small `n` are not needed. -/
theorem LimitMap.comap_map_eq_withDensity (Φ : LimitMap D) {w : ℝ} (hwQ : w ∈ Φ.Q)
    (hopen : IsOpenEmbedding (Φ.map w hwQ))
    (u : ∀ i, ℝ → M i → ℝ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {a b : ℝ} (ha : (s + t) / 2 ≤ a) (hb : b ≤ t) (hab : w - (xInf.time : ℝ) ∈ Ioo a b)
    {v : ℝ × L.Q → ℝ} (hvc : ContinuousOn v (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hvu : ∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
      TendstoUniformlyOn (fun n => L.pullbackFun u (Φ.d (ψ n))) v atTop K)
    (hcont : ∀ n, Continuous fun q : L.domain =>
      L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), q.val))
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (hemb : ∀ n, MeasurableEmbedding (D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1))
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (hν : ∀ n, (ν n : Measure _).comap (D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
        (L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n)))))).withDensity
        fun q => ENNReal.ofReal (L.pullbackFun u (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))), q.val)))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hW : Tendsto (fun n => wassersteinOnePrimal
      ((ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩))) atTop (𝓝 0)) :
    (ν' : Measure _).comap (fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
        fun p => ENNReal.ofReal (v (w - (xInf.time : ℝ), (p.1 : L.Q))) := by
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  have hopen' : IsOpenEmbedding fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩ :=
    hopen.comp IsOpenEmbedding.id
  exact LimitMap.comap_map_eq_withDensity_core Φ hwQ ⟨ha.trans_lt hab.1, hab.2.trans_le hb⟩
    hopen'.measurableEmbedding u hψ.tendsto_atTop hab hvc hvu
    (.of_forall fun n => (hcont n).comp continuous_subtype_val) hc ν
    (.of_forall fun n =>
      (comap_val_eq_withDensity_restrictOpen _ D.spaceOpens (hemb n) _ (hν n) :)) ν' hW

end Realization

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
