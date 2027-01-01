/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlowCrossRestrict
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityHyp
import RicciFlow.Bamler.MetricFlow.LimitMapDensityAllTimes
import RicciFlow.Bamler.MetricFlow.LimitMapDensityIdentity
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicDensitySlab
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitRestrict
import RicciFlow.Geometry.RicciFlowConjugateHeat

/-!
# Claim 9.23.4(a) at the times of `Q` for conjugate heat kernels

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`). Claim numbers
count the claim environments in that proof: 9.23.1 is the `W₁` convergence, 9.23.4(a) the
convergence of the conjugate heat densities (l.5631–5710), 9.23.5 the extension `φ_{∞,t}` (Air's
`KernelExtension`), 9.23.8 the chart claim. Lane L6c, step S3K of the scout S-L6C.

For a chart realization `D` (`Realization.IsChartRealization`), a limit map `Φ`, a kernel
extension `X`, a time `T ∈ Q` and a point `x ∈ X^∞_T`, the conjugate heat kernel `ν^∞_{x;·}` has
on `M' = D.spaceOpens` a nonnegative density `v` solving the conjugate heat equation of `g'|M'`
on `(lo, T)`, with `φ_{∞,w}^* ν^∞_{x;w} = v_w dg'_w` at every `w ∈ (lo, T)` (in particular at
every `w ∈ Q`, `w < T`, the probe's statement) and `∫_{M'} v_w dg'_w ≤ 1` at every `w ∈ (lo, T)`.

## Main results

* `exists_pi_comp_eq_of_injective`: a dependent function prescribed on the range of an injective
  map extends to the whole domain.
* `ofReal_eq_of_withDensity_eq`: two continuous nonnegative densities of the same measure with
  respect to a σ-finite measure positive on open sets coincide.
* `Realization.isConjugateHeatOn_of_limit`: a solution of the conjugate heat equation of the limit
  flow on a slab of the limit domain, read on `M'` at the original times, is a classical solution
  of the conjugate heat equation of `g'|M'`.
* `KernelExtension.exists_kernel_density_of_slab` (generic `E`): slab densities of the kernel,
  identified at the times of `Q` below the slab end, glue to a density on all of `(lo, T)`.
* `KernelExtension.exists_kernel_slab_density_of_stage` (generic `E`): one slab density, from
  stage densities of the kernels of lifts of `x` along every tail of the limit map's subsequence,
  by IC-77's slab limit and S3.
* `KernelExtension.exists_kernel_slab_density` (chart realizations): the stage densities are
  CP-M-b's `chartFlowDensityOf` of the stage kernels.
* `KernelExtension.exists_kernel_density_forall`: the density at every time of `(lo, T)`, with
  the mass bound.
* `KernelExtension.exists_kernel_density`: **S3K** in the form of the scout's probe
  (`L6cProbe.lean` l.345), for chart realizations.

## Proof, and where it differs from the paper

The paper (proof of Claim 9.23.4(a)) pulls back the kernels `ν^i_{x_i;·}` of points `x_i → x` by
the chart embeddings, writes them as `v^i dg^i` with conjugate heat densities `v^i` of the chart
flows, extracts a locally smoothly convergent subsequence by parabolic estimates, and identifies
the limit at the times of `Q` by the `W₁` convergence of the kernels (Claim 9.23.1). Here:

* **Lifts.** `x` is lifted along a tail `ρ = Φ.d (· + N)` of the limit map's subsequence
  (`Realization.exists_tendsto_embedding`); `N` is chosen so that `T` is a time of the
  correspondence at every stage and the stage base times are close to `t(x_∞)`. The local flow
  limit is restricted along `ρ` (`LocalFlowLimit.restrict`) instead of padding the early stages
  with the density `0`; `D` and `Φ` are not changed.
* **Stage densities.** The kernels of the lifts are conjugate heat flows of the stage flows over
  `Jm m = (t(x_∞) - 2r²/3, T)` (or `∅` off the relevant stages, so that `Jm m` is order-connected
  without any assumption on the pair's times); they are indexed by the pair index through
  `exists_pi_comp_eq_of_injective`, and CP-M-b's `chartFlowDensityOf` gives their chart
  densities with IC-45's hypotheses (`chartFlowDensityOf_spec`) and the stage identity
  (`IsChartRealization.comap_slice_eq_withDensity_chartFlowDensityOf`), wired as in R-AIR13's
  template `s3_chartFlowDensityOf`.
* **Slabs.** IC-77's slab limit (`exists_density_smooth_limit_of_subset_of_total_mass`) runs on
  the restricted local flow limit along `ρ`, on slabs `((s + t)/2, b)` with `b < T - t(x_∞)`;
  the paper's single limit on `(lo, T)` is replaced by these slabs because the stage kernels live
  only up to `T` and the stage base times move.
* **Identification.** At each `w ∈ Q` below the slab end, S3
  (`LimitMap.comap_map_eq_withDensity_of_eventually`) with the kernel `W₁` convergence
  (`Realization.eventually_wassersteinOnePrimal_kernel_le`) along a further shift.
* **Gluing.** S5 (`KernelExtension.comap_eq_withDensity_of_forall_mem_Q`) carries the identity of
  each slab from the times of `Q` to every time below the slab end; two slabs then give the same
  measure, and continuous nonnegative densities of the same measure coincide. The glued density
  at `w` is the density of the slab ending at `(w + T)/2 - t(x_∞)`.
* **The equation on `M'`.** The time shift by `t(x_∞)`, the restriction to the open subset `M'`
  (`laplacian_restrictOpen_of_contMDiffAt`, `metricScalarAt_restrictOpen`) and the Ricci flow
  form of the conjugate heat equation (`IsRicciFlowOn.isConjugateHeatOn_iff`).
* **Mass.** The identity at every time of `(lo, T)` bounds the mass of `v_w` by the mass of the
  kernel (`Measure.comap_apply_le`).

## Labels

`exists_pi_comp_eq_of_injective`, `ofReal_eq_of_withDensity_eq`,
`Realization.isConjugateHeatOn_of_limit`, `KernelExtension.exists_kernel_density_of_slab` and
`KernelExtension.exists_kernel_slab_density_of_stage` are **P** given their hypotheses. The
results on chart realizations are **C** on statement-level grounds: they are stated for `X`, on
the corrected domain (the realization's window `(lo, hi)`, `M' = D.spaceOpens`), and through
`Φ`, which exists on `MassPos` (`Realization.exists_limitMap`). They are **P** given
`IsChartRealization`, `[NeZero n]` (IC-77's mean-value bound; the dimension `0` is the scout's
S7) and the plain hypotheses `hb` (the bounds of Definition 9.20, used only for IC-77's `hS`)
and `hwk` (the chart windows, used only for CP-M-b's stage densities).
There is no new K and no named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### Two generic lemmas -/

/-- **Extension of a dependent function from the range of an injective map**: values `κ a` in the
fibres `F (f a)` extend to a dependent function on all of `β` (with the default `d` off the
range of `f`). -/
theorem exists_pi_comp_eq_of_injective {α β : Sort*} {F : β → Sort*} {f : α → β}
    (hf : Function.Injective f) (κ : ∀ a, F (f a)) (d : ∀ b, F b) :
    ∃ μ : ∀ b, F b, ∀ a, μ (f a) = κ a := by
  classical
  refine ⟨fun b => if h : ∃ a, f a = b then cast (congrArg F h.choose_spec) (κ h.choose)
    else d b, fun a => ?_⟩
  have key : ∀ a' (e : f a' = f a), cast (congrArg F e) (κ a') = κ a := by
    intro a' e
    obtain rfl := hf e
    rfl
  dsimp only
  split_ifs with h
  · exact key _ h.choose_spec
  · exact absurd ⟨a, rfl⟩ h

/-- **Uniqueness of continuous densities**: if two continuous nonnegative functions are densities
of the same measure with respect to a σ-finite measure that is positive on open sets, they are
equal. -/
theorem ofReal_eq_of_withDensity_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {f₁ f₂ : X → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (h₁ : ∀ x, 0 ≤ f₁ x)
    (h₂ : ∀ x, 0 ≤ f₂ x)
    (h : μ.withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      μ.withDensity (fun x => ENNReal.ofReal (f₂ x))) : f₁ = f₂ := by
  have c₁ : Continuous fun x => ENNReal.ofReal (f₁ x) := ENNReal.continuous_ofReal.comp hf₁
  have c₂ : Continuous fun x => ENNReal.ofReal (f₂ x) := ENNReal.continuous_ofReal.comp hf₂
  have hae := (withDensity_eq_iff_of_sigmaFinite c₁.measurable.aemeasurable
    c₂.measurable.aemeasurable).1 h
  have heq := (c₁.ae_eq_iff_eq μ c₂).1 hae
  funext x
  exact (ENNReal.ofReal_eq_ofReal_iff (h₁ x) (h₂ x)).1 (congrFun heq x)

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-! ### The conjugate heat equation on `M'`, and the gluing of slab densities -/

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **The conjugate heat equation of the limit flow, read on `M'`** (the last step of the proof of
Claim 9.23.4(a) in the chart): if `V` is smooth on `(a, b) × domain` and solves
`-∂_σ V = Δ V - R V` for the limit flow `L.limit` there, then
`(w, p) ↦ V(w - t(x_∞), p)` is a classical solution of the conjugate heat equation of `g'|M'` on
every `[c, d]` in the window with `[c, d] - t(x_∞) ⊆ (a, b)` (the time shift, the restriction to
the open subset `M'` and the Ricci flow form of the equation). -/
theorem Realization.isConjugateHeatOn_of_limit (D : Realization P C J H L τ xInf xs) {a b : ℝ}
    {V : ℝ × L.Q → ℝ}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ V (Ioo a b ×ˢ (L.domain : Set L.Q)))
    (hpde : ∀ σ ∈ Ioo a b, ∀ x : L.domain,
      HasDerivAt (fun σ' => V (σ', x.val))
        (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
          metricScalarAt (L.limit σ) x * V (σ, x.val))) σ)
    {c d : ℝ} (hlo : D.lo ≤ c) (hhi : d ≤ D.hi) (hac : a < c - xInf.time)
    (hdb : d - xInf.time < b) :
    IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d
      (fun w p => V (w - xInf.time, (p.1 : L.Q))) := by
  have hmaps : ∀ w ∈ Icc c d, ∀ p : D.spaceOpens,
      (w - (xInf.time : ℝ), (p.1 : L.Q)) ∈ Ioo a b ×ˢ (L.domain : Set L.Q) :=
    fun w hw p => ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, p.1.2⟩
  have hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun p : D.spaceOpens => ((p.1 : L.domain) : L.Q) :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      fun q : ℝ × D.spaceOpens => (q.1 - (xInf.time : ℝ), ((q.2.1 : L.domain) : L.Q)) :=
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      (hval.comp contMDiff_snd)
  have hsl : ∀ σ ∈ Ioo a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun z : L.domain => V (σ, z.val) :=
    fun σ hσ => hV.comp_contMDiff (contMDiff_const.prodMk contMDiff_subtype_val)
      fun z => ⟨hσ, z.2⟩
  rw [(D.isRicciFlowOn_limitMetric_restrictOpen D.spaceOpens).isConjugateHeatOn_iff
    (Ioo_subset_Ioo hlo hhi)]
  refine ⟨hV.comp hmap.contMDiffOn fun q hq => hmaps q.1 (Ioo_subset_Icc_self hq.1) q.2,
    hV.continuousOn.comp hmap.continuous.continuousOn fun q hq => hmaps q.1 hq.1 q.2,
    fun w hw => hV.comp_contMDiff (contMDiff_const.prodMk hval) fun p => hmaps w hw p,
    fun w hw p => ?_⟩
  have hσ : w - (xInf.time : ℝ) ∈ Ioo a b := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have e₁ : laplacian (LeviCivita ((L.limit (w - xInf.time)).restrictOpen D.spaceOpens))
      ((L.limit (w - xInf.time)).restrictOpen D.spaceOpens)
      (fun q : D.spaceOpens => V (w - xInf.time, ((q.1 : L.domain) : L.Q))) p =
      laplacian (LeviCivita (L.limit (w - xInf.time))) (L.limit (w - xInf.time))
        (fun z : L.domain => V (w - xInf.time, z.val)) p.1 :=
    laplacian_restrictOpen_of_contMDiffAt _ _ (f := fun z : L.domain => V (w - xInf.time, z.val))
      ((hsl _ hσ).contMDiffAt.of_le (by decide))
  have e₂ := metricScalarAt_restrictOpen (L.limit (w - xInf.time)) D.spaceOpens p
  refine (HasDerivAt.comp_sub_const w (xInf.time : ℝ) (hpde _ hσ p.1)).congr_deriv ?_
  change _ = -(laplacian (LeviCivita ((L.limit (w - xInf.time)).restrictOpen D.spaceOpens))
      ((L.limit (w - xInf.time)).restrictOpen D.spaceOpens)
      (fun q : D.spaceOpens => V (w - xInf.time, ((q.1 : L.domain) : L.Q))) p -
    metricScalarAt ((L.limit (w - xInf.time)).restrictOpen D.spaceOpens) p *
      V (w - xInf.time, ((p.1 : L.domain) : L.Q)))
  rw [e₁, e₂]

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **Gluing slab densities of a conjugate heat kernel** (Claim 9.23.4(a) for the kernel
`ν^∞_{x;·}`, `x ∈ X^∞_T`, `T ∈ Q`, from its slab form). Suppose that for every slab end
`b ∈ ((s + t)/2, T - t(x_∞))` there is a nonnegative smooth solution `V` of the conjugate heat
equation of the limit flow on `((s + t)/2, b) × domain` with `φ_{∞,w}^* ν^∞_{x;w} =
V(w - t(x_∞), ·) dg'_w` at the times `w ∈ Q` with `w - t(x_∞) < b`. Then there is one
nonnegative `v` on `M'` solving the conjugate heat equation of `g'|M'` on `(lo, T)`, with
`φ_{∞,w}^* ν^∞_{x;w} = v_w dg'_w` and `∫_{M'} v_w dg'_w ≤ 1` at every `w ∈ (lo, T)`. The
identity of each slab passes from `Q` to every time below its end by S5
(`comap_eq_withDensity_of_forall_mem_Q`, for the kernel flow from `(T, x)`), so overlapping slabs
have the same continuous densities (`ofReal_eq_of_withDensity_eq`); `v_w` is the density of the
slab ending at `(w + T)/2 - t(x_∞)`. -/
theorem KernelExtension.exists_kernel_density_of_slab (X : KernelExtension Φ Cs) {T : ℝ}
    (hTQ : T ∈ Φ.Q) (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩)
    (hslab : ∀ b, (s + t) / 2 < b → b < T - xInf.time → ∃ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ V
        (Ioo ((s + t) / 2) b ×ˢ (L.domain : Set L.Q)) ∧
      (∀ σ ∈ Ioo ((s + t) / 2) b, ∀ x : L.domain,
        HasDerivAt (fun σ' => V (σ', x.val))
          (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
            metricScalarAt (L.limit σ) x * V (σ, x.val))) σ) ∧
      (∀ z ∈ Ioo ((s + t) / 2) b ×ˢ (L.domain : Set L.Q), 0 ≤ V z) ∧
      ∀ w (hwQ : w ∈ Φ.Q) (hwT : w < T), w - xInf.time < b →
        ((P none).flow.kernelProbability ⟨w, D.times_none (Φ.good w hwQ).1⟩
            ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
            (fun p : D.spaceOpens => X.map w (Φ.good w hwQ).1 ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q)))) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
      (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
        ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
            ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
            (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (v w p)) ∧
      (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure 𝓘(ℝ, E)
          D.spaceOpens ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
      ∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v := by
  classical
  have hT := (Φ.good T hTQ).1
  have hTw := D.sub_time_mem_Ioo hT
  choose! V hVs hVp hV0 hVQ using hslab
  -- each slab: the identity at every time below its end (S5)
  have hall : ∀ b, (s + t) / 2 < b → b < T - xInf.time → ∀ w (hw : w ∈ Ioo D.lo D.hi)
      (hwT : w < T), w < b + xInf.time →
      ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
          ⟨T, D.times_none hT⟩ hwT.le x : Measure _).comap
          (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (V b (w - xInf.time, (p.1 : L.Q))) := by
    intro b hb₁ hb₂ w hw _ hwb
    have hJ : Ioo D.lo (b + xInf.time) ⊆ Ioo D.lo D.hi :=
      Ioo_subset_Ioo_right (by linarith [hT.2])
    have hJT : Ioo D.lo (b + xInf.time) ⊆ (P none).times ∩ Iic T :=
      fun w' hw' => ⟨D.times_none (hJ hw'), show w' ≤ T by linarith [hw'.2]⟩
    exact X.comap_eq_withDensity_of_forall_mem_Q (Ioo D.lo (b + xInf.time)) hJ ordConnected_Ioo
      (fun w' hw' => ⟨(w' + (b + xInf.time)) / 2, ⟨by linarith [hw'.1, hw'.2], by
        linarith [hw'.2]⟩, by linarith [hw'.2]⟩)
      ((conjugateHeatKernel (P none).flow ⟨T, D.times_none hT⟩ x).crossRestrict
        (hJ.trans D.times_none) hJT)
      (fun w' p => V b (w' - xInf.time, (p.1 : L.Q)))
      (fun c hc d hd _ => D.isConjugateHeatOn_of_limit (hVs b hb₁ hb₂) (hVp b hb₁ hb₂)
        hc.1.le (by linarith [hd.2, hT.2]) (by linarith [(D.sub_time_mem_Ioo (hJ hc)).1])
        (by linarith [hd.2]))
      (fun w' hw' hw'Q => hVQ b hb₁ hb₂ w' hw'Q (by linarith [hw'.2]) (by linarith [hw'.2]))
      w ⟨hw.1, hwb⟩
  -- uniqueness on overlaps
  have hcont : ∀ b, (s + t) / 2 < b → b < T - xInf.time → ∀ w : ℝ,
      w - xInf.time ∈ Ioo ((s + t) / 2) b →
      Continuous fun p : D.spaceOpens => V b (w - xInf.time, (p.1 : L.Q)) :=
    fun b hb₁ hb₂ w hw => (hVs b hb₁ hb₂).continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))
      fun p => ⟨hw, p.1.2⟩
  have huniq : ∀ b b', (s + t) / 2 < b → b < T - xInf.time → (s + t) / 2 < b' →
      b' < T - xInf.time → ∀ w (hw : w ∈ Ioo D.lo D.hi), w < T → w < b + xInf.time →
      w < b' + xInf.time →
      (fun p : D.spaceOpens => V b (w - xInf.time, (p.1 : L.Q))) =
        fun p => V b' (w - xInf.time, (p.1 : L.Q)) := by
    intro b b' hb₁ hb₂ hb₁' hb₂' w hw hwT hwb hwb'
    have hσ := D.sub_time_mem_Ioo hw
    have : BorelSpace D.spaceOpens := borelSpace_borelOf _
    have := riemannianVolumeMeasure_sigmaFinite (I := 𝓘(ℝ, E))
      ((D.limitMetric w).restrictOpen D.spaceOpens)
    have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, E))
      ((D.limitMetric w).restrictOpen D.spaceOpens)
    refine ofReal_eq_of_withDensity_eq (μ := riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
      ((D.limitMetric w).restrictOpen D.spaceOpens)) (hcont b hb₁ hb₂ w ⟨hσ.1, by linarith⟩)
      (hcont b' hb₁' hb₂' w ⟨hσ.1, by linarith⟩)
      (fun p => hV0 b hb₁ hb₂ _ ⟨⟨hσ.1, by linarith⟩, p.1.2⟩)
      (fun p => hV0 b' hb₁' hb₂' _ ⟨⟨hσ.1, by linarith⟩, p.1.2⟩) ?_
    rw [← hall b hb₁ hb₂ w hw hwT hwb, ← hall b' hb₁' hb₂' w hw hwT hwb']
  -- the glued density
  have hbw : ∀ w ∈ Ioo D.lo T, (s + t) / 2 < (w - xInf.time + (T - xInf.time)) / 2 ∧
      (w - xInf.time + (T - xInf.time)) / 2 < T - xInf.time ∧
      w < (w - xInf.time + (T - xInf.time)) / 2 + xInf.time := by
    intro w hw
    have hσ := D.sub_time_mem_Ioo ⟨hw.1, hw.2.trans hT.2⟩
    exact ⟨by linarith [hσ.1, hw.2], by linarith [hw.2], by linarith [hw.2]⟩
  let v : ℝ → D.spaceOpens → ℝ := fun w p =>
    if w ∈ Ioo D.lo T then V ((w - xInf.time + (T - xInf.time)) / 2) (w - xInf.time, (p.1 : L.Q))
    else 0
  have hv : ∀ b, (s + t) / 2 < b → b < T - xInf.time → ∀ w ∈ Ioo D.lo T, w < b + xInf.time →
      v w = fun p => V b (w - xInf.time, (p.1 : L.Q)) := by
    intro b hb₁ hb₂ w hw hwb
    obtain ⟨h₁, h₂, h₃⟩ := hbw w hw
    have e := huniq _ b h₁ h₂ hb₁ hb₂ w ⟨hw.1, hw.2.trans hT.2⟩ hw.2 h₃ hwb
    funext p
    simp only [v, hw, ↓reduceIte]
    exact congrFun e p
  have hid : ∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
      ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
          ⟨T, D.times_none hT⟩ hwT.le x : Measure _).comap
          (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (v w p) := by
    intro w hw hwT
    obtain ⟨h₁, h₂, h₃⟩ := hbw w ⟨hw.1, hwT⟩
    rw [hv _ h₁ h₂ w ⟨hw.1, hwT⟩ h₃]
    exact hall _ h₁ h₂ w hw hwT h₃
  refine ⟨v, fun w p => ?_, hid, fun w hw => ?_, fun c d hc hcd hd => ?_⟩
  · by_cases hw : w ∈ Ioo D.lo T
    · obtain ⟨h₁, h₂, h₃⟩ := hbw w hw
      simp only [v, hw, ↓reduceIte]
      exact hV0 _ h₁ h₂ _
        ⟨⟨(D.sub_time_mem_Ioo ⟨hw.1, hw.2.trans hT.2⟩).1, by linarith⟩, p.1.2⟩
    · simp only [v, hw, ↓reduceIte, le_refl]
  · rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← hid w ⟨hw.1, hw.2.trans hT.2⟩ hw.2]
    exact (Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet).trans prob_le_one
  · have hdT : d ∈ Ioo D.lo T := ⟨hc.trans_le hcd, hd⟩
    obtain ⟨h₁, h₂, h₃⟩ := hbw d hdT
    refine (D.isConjugateHeatOn_of_limit (hVs _ h₁ h₂) (hVp _ h₁ h₂) hc.le
      (by linarith [hT.2]) (by linarith [(D.sub_time_mem_Ioo ⟨hc, by linarith [hT.2]⟩).1])
      (by linarith)).congr fun w hw => (hv _ h₁ h₂ w ⟨hc.trans_le hw.1, hw.2.trans_lt hd⟩
        (by linarith [hw.2])).symm

/-- **One slab of the kernel density, from stage densities of the kernels of lifts** (Claim
9.23.4(a) for the kernel `ν^∞_{x;·}` on the slab `((s + t)/2, b)`, `b < T - t(x_∞)`, generic
model space). Suppose that the local flow limit satisfies IC-45's hypotheses `hS`, `hslab`,
`hreg`, and that along every tail `ρ = Φ.d (· + N)` on which an eventually true condition `G`
holds, every family `z_j` of points of the stage slices at `T` has stage densities `u` of its
kernels: IC-45's hypotheses for `u` on the slab at the stages `L.sub (ρ j)`, and the stage
identities `φ_{ρ j,w}^* ν^{z_j}_w = u(w - t_{ρ j}, φ_{ρ j}(·)) dg'_{ρ j}` at every time `w` of the
window below `T`. Then there is a nonnegative smooth solution `V` of the conjugate heat equation
of the limit flow on the slab with `φ_{∞,w}^* ν^∞_{x;w} = V(w - t(x_∞), ·) dg'_w` at every
`w ∈ Q` with `w - t(x_∞) < b`. Proof: a tail on which `G` holds and `T` is a time of the
correspondence (`Realization.eventually_mem_times_some`), lifts `z_j → x`
(`Realization.exists_tendsto_embedding`), IC-77's slab limit
(`exists_density_smooth_limit_of_subset_of_total_mass`) on the local flow limit restricted along
the tail, and S3 (`LimitMap.comap_map_eq_withDensity_of_eventually`) at each `w` along a further
shift, with the kernel `W₁` convergence of Claim 9.23.1
(`Realization.eventually_wassersteinOnePrimal_kernel_le`) as `hW`. -/
theorem KernelExtension.exists_kernel_slab_density_of_stage [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (X : KernelExtension Φ Cs) {Dt : RealTimeInterval}
    (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) Dt))
    (hslab : Icc ((s + t) / 2) t ⊆ Dt.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ Dt.regular)
    {T : ℝ} (hTQ : T ∈ Φ.Q) (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩)
    {b : ℝ} (hab : (s + t) / 2 < b) (hbT : b < T - xInf.time) {G : ℕ → Prop}
    (hG : ∀ᶠ k in atTop, G k)
    (hstage : ∀ N, (∀ j, G (Φ.d (j + N))) →
      ∀ z : ∀ j, (P (some (D.idx (Φ.d (j + N))))).flow.Slice
        ⟨T, D.times_some (Φ.d (j + N)) (Φ.good T hTQ).1⟩,
      ∃ u : ∀ i, ℝ → M i → ℝ,
        (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (Function.uncurry (u (L.sub (Φ.d (j + N))))) (Ioo ((s + t) / 2) b ×ˢ univ)) ∧
        (∀ j, ∀ σ ∈ Ioo ((s + t) / 2) b, ∀ y,
          HasDerivAt (fun σ' => u (L.sub (Φ.d (j + N))) σ' y)
            (-(laplacian (LeviCivita (g (L.sub (Φ.d (j + N))) σ)) (g (L.sub (Φ.d (j + N))) σ)
                (u (L.sub (Φ.d (j + N))) σ) y -
              metricScalarAt (g (L.sub (Φ.d (j + N))) σ) y * u (L.sub (Φ.d (j + N))) σ y)) σ) ∧
        (∀ j, ∀ σ ∈ Ioo ((s + t) / 2) b, ∀ y, 0 ≤ u (L.sub (Φ.d (j + N))) σ y) ∧
        (∀ j, ∀ σ ∈ Ioo ((s + t) / 2) b,
          ∫⁻ y, ENNReal.ofReal (u (L.sub (Φ.d (j + N))) σ y) ∂riemannianVolumeMeasure 𝓘(ℝ, E)
            (M (L.sub (Φ.d (j + N)))) (g (L.sub (Φ.d (j + N))) σ) ≤ ENNReal.ofReal 1) ∧
        ∀ j w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
          ((P (some (D.idx (Φ.d (j + N))))).flow.kernelProbability ⟨w, D.times_some _ hw⟩
              ⟨T, D.times_some _ (Φ.good T hTQ).1⟩ hwT.le (z j) : Measure _).comap
              (D.slice (Φ.d (j + N)) hw) =
            (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain
              (L.pullback (Φ.d (j + N)) (w - τ (L.sub (Φ.d (j + N)))))).withDensity
              fun q => ENNReal.ofReal
                (L.pullbackFun u (Φ.d (j + N)) (w - τ (L.sub (Φ.d (j + N))), q.val))) :
    ∃ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ V
        (Ioo ((s + t) / 2) b ×ˢ (L.domain : Set L.Q)) ∧
      (∀ σ ∈ Ioo ((s + t) / 2) b, ∀ x : L.domain,
        HasDerivAt (fun σ' => V (σ', x.val))
          (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
            metricScalarAt (L.limit σ) x * V (σ, x.val))) σ) ∧
      (∀ z ∈ Ioo ((s + t) / 2) b ×ˢ (L.domain : Set L.Q), 0 ≤ V z) ∧
      ∀ w (hwQ : w ∈ Φ.Q) (hwT : w < T), w - xInf.time < b →
        ((P none).flow.kernelProbability ⟨w, D.times_none (Φ.good w hwQ).1⟩
            ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
            (fun p : D.spaceOpens => X.map w (Φ.good w hwQ).1 ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q))) := by
  have hT := (Φ.good T hTQ).1
  have hbt : b ≤ t := by linarith [(D.sub_time_mem_Ioo hT).2]
  -- a tail
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Φ.strictMono_d.tendsto_atTop.eventually
    (hG.and (D.eventually_mem_times_some hT (Φ.good T hTQ).2.1)))
  have hρ : StrictMono fun j => Φ.d (j + N) :=
    Φ.strictMono_d.comp fun i j hij => Nat.add_lt_add_right hij N
  -- the lifts of `x` along the tail, and the stage densities of their kernels
  obtain ⟨z, hz⟩ := D.exists_tendsto_embedding (Φ.good T hTQ) hρ
    (fun j => (hN (j + N) (Nat.le_add_left N j)).2) x
  obtain ⟨u, hu, hPDE, hu0, hmass, hid⟩ :=
    hstage N (fun j => (hN (j + N) (Nat.le_add_left N j)).1) z
  -- the slab limit (IC-77) on the restricted local flow limit
  obtain ⟨φ, V, hφ, hVs, -, hVu, -, hVp, hV0⟩ :=
    (L.restrict (fun j => Φ.d (j + N)) hρ).exists_density_smooth_limit_of_subset_of_total_mass
      (fun k => hS (Φ.d (k + N))) hslab hreg le_rfl hab hbt u zero_le_one hu hPDE hu0 hmass
  refine ⟨V, hVs, hVp, hV0, fun w hwQ hwT hwb => ?_⟩
  -- the identity at `w ∈ Q` (S3)
  have hw := (Φ.good w hwQ).1
  have hab' : w - (xInf.time : ℝ) ∈ Ioo ((s + t) / 2) b := ⟨(D.sub_time_mem_Ioo hw).1, hwb⟩
  have hφN : StrictMono fun j => φ j + N := fun i j hij => Nat.add_lt_add_right (hφ hij) N
  obtain ⟨N', hN'⟩ := eventually_atTop.1 ((Φ.strictMono_d.comp hφN).tendsto_atTop.eventually
    (D.eventually_mem_times_some hw (Φ.good w hwQ).2.1))
  have hψ : StrictMono fun j => φ (j + N') + N :=
    hφN.comp fun i j hij => Nat.add_lt_add_right hij N'
  have hc : ∀ j, w ∈ C.times (some (D.idx (Φ.d (φ (j + N') + N)))) :=
    fun j => hN' (j + N') (Nat.le_add_left _ _)
  have hT₂ : ∀ j, T ∈ C.times (some (D.idx (Φ.d (φ (j + N') + N)))) :=
    fun j => (hN (φ (j + N') + N) (Nat.le_add_left N _)).2
  have hz' : Tendsto (fun j => C.embedding (some (D.idx (Φ.d (φ (j + N') + N)))) ⟨T, hT₂ j⟩
      (z (φ (j + N')))) atTop (𝓝 (C.embedding none ⟨T, (Φ.good T hTQ).2.2.1⟩ x)) :=
    hz.comp (hφ.comp fun i j hij => Nat.add_lt_add_right hij N').tendsto_atTop
  have htend : Tendsto (fun j => w - τ (L.sub (Φ.d (φ (j + N') + N)))) atTop
      (𝓝 (w - xInf.time)) :=
    tendsto_const_nhds.sub (D.tendsto_base_time.comp (Φ.strictMono_d.comp hψ).tendsto_atTop)
  rw [X.map_eq w hwQ]
  exact Φ.comap_map_eq_withDensity_of_eventually hwQ u hψ.tendsto_atTop hab' hVs.continuousOn
    (fun K hK hKc => (hVu K hK hKc).seq_tendstoUniformlyOn (fun j => j + N')
      (tendsto_add_atTop_nat N'))
    ((htend.eventually (Ioo_mem_nhds hab'.1 hab'.2)).mono fun j hj =>
      ((L.restrict (fun j => Φ.d (j + N)) hρ).contMDiffOn_pullbackFun u hu
        (φ (j + N'))).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun q => ⟨hj, q.2⟩) hc
    (fun j => (P (some (D.idx (Φ.d (φ (j + N') + N))))).flow.kernelProbability
      ⟨w, D.times_some _ hw⟩ ⟨T, D.times_some _ hT⟩ hwT.le (z (φ (j + N'))))
    (Eventually.of_forall fun j => hid (φ (j + N')) w hw hwT) _
    (ENNReal.tendsto_nhds_zero.2 fun _ε hε =>
      (D.eventually_wassersteinOnePrimal_kernel_le (Φ.good w hwQ) (Φ.good T hTQ) hwT
        (ρ := fun j => Φ.d (φ (j + N') + N)) (Φ.strictMono_d.comp hψ) hT₂
        (fun j => z (φ (j + N'))) x hz' hε).mono fun j hj => hj (hc j))

end General

/-! ### Chart realizations -/

section Chart

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs} {Φ : LimitMap D}
  {Cs : ℝ}

/-- **One slab of the kernel density for chart realizations** (Claim 9.23.4(a) for the kernel
`ν^∞_{x;·}` on a slab `((s + t)/2, b)`, `b < T - t(x_∞)`, of the chart time; the core of S3K):
`exists_kernel_slab_density_of_stage` with IC-45's `hS`, `hslab`, `hreg` for chart flows
(`ChartFlowLimit.isSolutionOn_toSolutionOn`, `.Icc_window_subset_carrier`,
`.Ioo_window_subset_regular`), the eventual condition that the stage base times lie within `r²/3`
of `t(x_∞)` and below `T - b` (`Realization.tendsto_base_time`), and, along such a tail, the
stage densities of the kernels of `z_j`: the kernels are conjugate heat flows of the stage flows
over `Jm m = (t(x_∞) - 2r²/3, T)` (`∅` off the relevant stages, so that `Jm m` is
order-connected without any assumption on the pair's times), indexed by the pair index with
`exists_pi_comp_eq_of_injective`; their chart densities are CP-M-b's `chartFlowDensityOf`, with
IC-45's hypotheses from `chartFlowDensityOf_spec` and the stage identity from
`IsChartRealization.comap_slice_eq_withDensity_chartFlowDensityOf` (as in R-AIR13's
`s3_chartFlowDensityOf`). -/
theorem KernelExtension.exists_kernel_slab_density [NeZero n] {α : ℝ}
    (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    {T : ℝ} (hTQ : T ∈ Φ.Q) (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩)
    {b : ℝ} (hab : (-(rc ^ 2) + rc ^ 2 / 3) / 2 < b) (hbT : b < T - xInf.time) :
    ∃ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ V
        (Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) b ×ˢ (L.domain : Set L.Q)) ∧
      (∀ σ ∈ Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) b, ∀ x : L.domain,
        HasDerivAt (fun σ' => V (σ', x.val))
          (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x -
            metricScalarAt (L.limit σ) x * V (σ, x.val))) σ) ∧
      (∀ z ∈ Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2) b ×ˢ (L.domain : Set L.Q), 0 ≤ V z) ∧
      ∀ w (hwQ : w ∈ Φ.Q) (hwT : w < T), w - xInf.time < b →
        ((P none).flow.kernelProbability ⟨w, D.times_none (Φ.good w hwQ).1⟩
            ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
            (fun p : D.spaceOpens => X.map w (Φ.good w hwQ).1 ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (V (w - xInf.time, (p.1 : L.Q))) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  have hT := (Φ.good T hTQ).1
  have hTw := D.sub_time_mem_Ioo hT
  have hr2 := pow_pos hrc 2
  have hbt : b ≤ rc ^ 2 / 3 := by linarith [hTw.2]
  refine X.exists_kernel_slab_density_of_stage (ChartFlowLimit.isSolutionOn_toSolutionOn hb L)
    (ChartFlowLimit.Icc_window_subset_carrier rc) (ChartFlowLimit.Ioo_window_subset_regular rc)
    hTQ x hab hbT (D.tendsto_base_time.eventually (Ioo_mem_nhds
      (show (xInf.time : ℝ) - rc ^ 2 / 3 < xInf.time by linarith)
      (show (xInf.time : ℝ) < min (T - b) (xInf.time + rc ^ 2 / 3) from
        lt_min (by linarith) (by linarith)))) fun N hN z => ?_
  -- the intervals of the stage kernel flows
  have hJex : ∃ Jm : ℕ → Set ℝ, ∀ m w, w ∈ Jm m ↔
      w ∈ Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) T ∧
        Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) T ⊆ (P (some m)).times :=
    ⟨fun m => {w | w ∈ Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) T ∧
      Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) T ⊆ (P (some m)).times}, fun _ _ => Iff.rfl⟩
  obtain ⟨Jm, hJm⟩ := hJex
  have hJ : ∀ m, Jm m ⊆ (P (some m)).times :=
    fun m w hw => ((hJm m w).1 hw).2 ((hJm m w).1 hw).1
  have hJc : ∀ m, (Jm m).OrdConnected := fun m => ⟨fun w₁ h₁ w₂ h₂ w' hw' =>
    (hJm m w').2 ⟨⟨((hJm m w₁).1 h₁).1.1.trans_le hw'.1, hw'.2.trans_lt ((hJm m w₂).1 h₂).1.2⟩,
      ((hJm m w₁).1 h₁).2⟩⟩
  have hJT : ∀ m, Jm m ⊆ (P (some m)).times ∩ Iic T :=
    fun m w hw => ⟨hJ m hw, ((hJm m w).1 hw).1.2.le⟩
  have hwin : ∀ j, Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) T ⊆
      (P (some (φ₀ (L.sub (Φ.d (j + N)))))).times := fun j =>
    (Ioo_subset_Ioo (by linarith [(hN j).2.trans_le (min_le_right _ _)])
      (by linarith [(hN j).1, hTw.2])).trans
      (Ioo_subset_times_of_window (fun k => ((xs (φ₀ k)).time : ℝ)) hwk _)
  have hwin' : ∀ j, Ioo ((xInf.time : ℝ) - 2 * rc ^ 2 / 3) T ⊆
      (P (some (D.idx (Φ.d (j + N))))).times := fun j => by
    rw [h.idx_eq]
    exact hwin j
  -- the pair-indexed family of conjugate heat flows: the kernels of `z_j`
  have hμex : ∃ μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow, ∀ j,
      μ (D.idx (Φ.d (j + N))) = (conjugateHeatKernel (P (some (D.idx (Φ.d (j + N))))).flow
        ⟨T, D.times_some _ hT⟩ (z j)).crossRestrict (hJ _) (hJT _) :=
    exists_pi_comp_eq_of_injective
      (F := fun m => ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow)
      (D.strictMono_idx.comp
        (Φ.strictMono_d.comp fun i j hij => Nat.add_lt_add_right hij N)).injective
      _ fun m => (P (some m)).conjugate.restrict _ (hJ m)
  obtain ⟨μ, hμ⟩ := hμex
  -- IC-45's hypotheses for their chart densities on the slab, along the tail
  have hJi : ∀ j, Ioo ((-(rc ^ 2) + rc ^ 2 / 3) / 2 + ((xs (φ₀ (L.sub (Φ.d (j + N))))).time : ℝ))
      (b + ((xs (φ₀ (L.sub (Φ.d (j + N))))).time : ℝ)) ⊆ Jm (φ₀ (L.sub (Φ.d (j + N)))) :=
    fun j σ hσ => (hJm _ σ).2 ⟨⟨by linarith [hσ.1, (hN j).1],
      by linarith [hσ.2, (hN j).2.trans_le (min_le_left _ _)]⟩, hwin j⟩
  have key := fun j => chartFlowDensityOf_spec hrc ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hwk
    hJ hJc μ le_rfl hbt (L.sub (Φ.d (j + N))) (hJi j)
  refine ⟨chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hJ hJc μ,
    fun j => (key j).1, fun j => (key j).2.1, fun j => (key j).2.2.1, fun j => (key j).2.2.2,
    fun j w hw hwT => ?_⟩
  -- the stage identity (CP-M-b) for the kernels of `z_j`
  have hwσ := D.sub_time_mem_Ioo hw
  have hwJ : w ∈ Jm (D.idx (Φ.d (j + N))) := (hJm _ w).2 ⟨⟨by linarith [hwσ.1], hwT⟩, hwin' j⟩
  have key₂ := h.comap_slice_eq_withDensity_chartFlowDensityOf hJ hJc μ (Φ.d (j + N)) w hw hwJ
    ⟨(w + T) / 2, (hJm _ _).2 ⟨⟨by linarith [hwσ.1], by linarith⟩, hwin' j⟩,
      (D.window_openTimes _ ⟨by linarith [hw.1], by linarith [hT.2]⟩).1, by linarith⟩
  rw [hμ j] at key₂
  exact key₂

/-- **Claim 9.23.4(a) for conjugate heat kernels at every time, for chart realizations** (S3K,
strong form). For `T ∈ Q` and `x ∈ X^∞_T`, the kernel `ν^∞_{x;·}` has on `M'` a nonnegative
density `v` solving the conjugate heat equation of `g'|M'` on every `[c, d] ⊆ (lo, T)`, with
`φ_{∞,w}^* ν^∞_{x;w} = v_w dg'_w` and `∫_{M'} v_w dg'_w ≤ 1` at every `w ∈ (lo, T)`: the slab
densities (`exists_kernel_slab_density`) glued by `exists_kernel_density_of_slab`. -/
theorem KernelExtension.exists_kernel_density_forall [NeZero n] {α : ℝ}
    (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    {T : ℝ} (hTQ : T ∈ Φ.Q) (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
      (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
        ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
            ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
            (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (v w p)) ∧
      (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
      ∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v :=
  X.exists_kernel_density_of_slab hTQ x fun _b hab hbT =>
    X.exists_kernel_slab_density h hb hwk hTQ x hab hbT

/-- **S3K: Claim 9.23.4(a) at the times of `Q` for conjugate heat kernels** (the scout's probe,
S-L6C `L6cProbe.lean` l.345, for chart realizations). For `T ∈ Q` and any `x ∈ X^∞_T`, the kernel
`ν^∞_{x;·}` has on `M'` a nonnegative density `v` solving the conjugate heat equation of `g'|M'`
on `(lo, T)`, with `φ_{∞,w}^* ν^∞_{x;w} = v_w dg'_w` at every `w ∈ Q`, `w < T`. The probe's
`[∀ i, SigmaCompactSpace (M i)]` holds for the base balls, its `[NeZero (finrank ℝ E)]` is
`[NeZero n]`, and the realization hypothesis of the probe's docstring is `IsChartRealization`
with `hb`, `hwk` (L6b's headline shape). From `exists_kernel_density_forall`, which also gives
the identity and the mass bound at every time of `(lo, T)`. -/
theorem KernelExtension.exists_kernel_density [NeZero n] {α : ℝ} (X : KernelExtension Φ Cs)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    {T : ℝ} (hTQ : T ∈ Φ.Q) (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
      (∀ w (hwQ : w ∈ Φ.Q) (hwT : w < T),
        ((P none).flow.kernelProbability ⟨w, D.times_none (Φ.good w hwQ).1⟩
            ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
            (fun p : D.spaceOpens => X.map w (Φ.good w hwQ).1 ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (v w p)) ∧
      ∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v :=
  (X.exists_kernel_density_forall h hb hwk hTQ x).imp fun _v hv =>
    ⟨hv.1, fun w hwQ hwT => hv.2.1 w (Φ.good w hwQ).1 hwT, hv.2.2.2⟩

end Chart

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
