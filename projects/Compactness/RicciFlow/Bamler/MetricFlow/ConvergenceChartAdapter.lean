/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConverges
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationSmooth
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitMovingStage
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.LocalDiffeomorphPortHGI
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition

/-!
# The atlas member of Theorem 9.21 built from the chart `φ_∞` of Lemma 9.23 (lane item A0d)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21 (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5430) in the owner's
atlas form (`ConvergenceChart`, frozen interface F0), for the objects of the proof of Lemma 9.23
(`Lem_smooth_conv_local`, l.5465): a realization `D` of a local flow limit `L` (the maps `φ_i`
of the proof), a limit map `Φ` along the diagonal subsequence `Φ.d`, and an extension
`X : KernelExtension Φ Cs` whose chart `φ_∞ = X.toRegularChart hheat hconj` is a regular chart of
`X^∞` (carrier `ULift M'`, times the window `(lo, hi)`).

This file is the adapter planned by scout S-L9 (the project notes, probe section A0,
l.321–386): it proves the two fields of `ConvergenceChart` that do not need lane L7 —
the embedding field and Theorem 9.21(a), metric line — for the stage charts `D.chart ∘ Φ.d` and
the stage maps `q ↦ D.toCarrier (Φ.d k) q.down.1`, along `ns = D.idx ∘ Φ.d`, and assembles the
atlas member from them together with the hereditary fields (c) and (f). Field (c) is Air's
CP-c4 (`KernelExtension.convergesIff_toRegularChart_comp`); field (f) (the lead's L6c (f)) stays a
hypothesis.

## Main definitions and results

- `KernelExtension.stageMap`: the stage maps (the probe's `a0ToCarrier`);
  `KernelExtension.stageMap_eq`: they are Air's lambda, by `rfl`.
- `KernelExtension.isLocalDiffeomorph_stageMap`, `KernelExtension.eventually_embedding_stageMap`
  (the probe's `a0_eventually_embedding`): the embedding field; its three clauses hold for every
  stage index.
- `KernelExtension.metricTendsto_toRegularChart` (the probe's `a0_metric_tendsto`): **Theorem
  9.21(a), metric line**, for `φ_∞` and the stage charts, from `D.IsSmooth` and the convergence of
  the local flow limit.
- `KernelExtension.toConvergenceChart`, `KernelExtension.exists_convergenceChart` (the probe's
  `a0_adapter`): the atlas member, given the hereditary (c) and (f);
  `KernelExtension.exists_convergenceChart_of_conjugateTendsto`: the same with (c) discharged by
  Air's CP-c4, so that only (f) remains.

## The metric line

All three metrics are local pull-backs along `ι = Subtype.val ∘ ULift.down : ULift M' → L.domain`:
the stage metric pulled back along `stageMap k = D.toCarrier (Φ.d k) ∘ ι` is `ι^* g'^k_w` with
`g'^k_w = L.pullback (Φ.d k) (w - τ_k)` (the metric identity of `D.IsSmooth`), and the chart metric
of `φ_∞` is `ι^* g'_w`, `g'_w = L.limit (w - t(x_∞))`. By the naturality of the derivative norms
under local diffeomorphisms (`metricDerivNorm_localPullMetric`) it suffices to show, on a compact
subset of `L.domain`, `g'^k_w → g'_w` in `C^m` measured in the moving reference `g'_w`, uniformly in
`w ∈ [a, b] ⊆ (lo, hi)`. At each `w₀` this holds jointly as `(w, k) → (w₀, ∞)`: both metrics are
close to `g'_{w₀}` in the reference `L.metric` (the moving-stage lemma
`LocalFlowLimit.eventually_metricDerivNormSupOn_pullback_lt` and the continuity of `L.limit` in
time), hence in the reference `g'_{w₀}` (fixed reference change), hence close to each other in
the reference `g'_w` (DifferentialGeometry's moving-reference lemma
`metric_deriv_norm_reference_change_le`). Compactness of `[a, b]` gives the uniform statement.

## Labels

Everything here is **P** (infrastructure): the adapter proves F0's field shapes for the Lemma 9.23
objects from existing results (`D.IsSmooth`, `LocalFlowLimit.tendsto` through the moving-stage
lemma, and Air's CP-c4), and assembles the structure. No claim of the paper is proved or
corrected here; the label C of Theorem 9.21(c) for `φ_∞` stays with CP-c4, and the label of the
atlas form with the atlas theorem. There is no new K.

## Deviations from the probe

- Renames: `a0ToCarrier` → `KernelExtension.stageMap`, `a0_eventually_embedding` →
  `KernelExtension.eventually_embedding_stageMap`, `a0_metric_tendsto` →
  `KernelExtension.metricTendsto_toRegularChart`, `a0_adapter` →
  `KernelExtension.exists_convergenceChart`. The statements are otherwise the probe's.
- Model space: the probe's `EuclideanSpace ℝ (Fin n)` with `𝓡 n` is what the library forces:
  `Realization` is over a general `E`, but `KernelExtension.toRegularChart` only exists for
  `E = EuclideanSpace ℝ (Fin n)` (regular charts are modelled on `ℝⁿ`). The private uniform
  estimate on the realization is stated for a general `E`.
- Additions: `stageMap_eq`, `isLocalDiffeomorph_stageMap`, the data-level
  `toConvergenceChart` (so that consumers read `K.toCarrier = stageMap` by `rfl`), and
  `exists_convergenceChart_of_conjugateTendsto`.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### The uniform metric estimate on the realization -/

section Estimate

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **The pulled-back metrics of a realization converge to the limit metric in the moving
reference, uniformly on compact time windows** (the input of Theorem 9.21(a), metric line, for the
chart `φ_∞`): for a compact `K ⊆ L.domain`, a compact window `[a, b] ⊆ (lo, hi)`, an order `m` and
`ε > 0`, eventually in `k`, at every `w ∈ [a, b]`, every point of `K` and every order `q ≤ m`, the
`q`-th derivative norm of `L.pullback k (w - τ (L.sub k)) - g'_w`, measured in `g'_w`, is at most
`ε`. Proved at each `w₀` jointly in `(w, k) → (w₀, ∞)` by the moving-stage lemma, the continuity of
the limit flow in time and DifferentialGeometry's moving-reference lemma with base `g'_{w₀}`, then
made uniform by the compactness of `[a, b]` (scout S-L9's route for `a0_metric_tendsto`: `L.tendsto`
through the moving-stage lemma, then reference change). Infrastructure (P): an analytic lemma on
the realization, from existing convergence results. -/
private theorem eventually_metricDerivNorm_pullback_le (D : Realization P C J H L τ xInf xs)
    {K : Set L.domain} (hK : IsCompact K) {a b : ℝ} (hab : Icc a b ⊆ Ioo D.lo D.hi) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ w ∈ Icc a b, ∀ x ∈ K, ∀ q ≤ m,
      metricDerivNorm q (L.pullback k (w - τ (L.sub k))) (D.limitMetric w) (D.limitMetric w) x ≤
        ε := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨δ, hδ, hδ1, hδdim, hδε⟩ := exists_metric_reference_change_delta (E := E) m hε
  set gRef := L.metric.restrictOpen L.domain
  set T₀ : ℝ := (xInf.time : ℝ)
  have key : ∀ w₀ ∈ Icc a b, {z : ℝ × ℕ | ∀ x ∈ K, ∀ q ≤ m,
      metricDerivNorm q (L.pullback z.2 (z.1 - τ (L.sub z.2))) (D.limitMetric z.1)
        (D.limitMetric z.1) x ≤ ε} ∈ 𝓝 w₀ ×ˢ atTop := by
    intro w₀ hw₀
    have hσ₀ : w₀ - T₀ ∈ Ioo ((s + t) / 2) t := D.sub_time_mem_Ioo (hab hw₀)
    set g₀ := L.limit (w₀ - T₀)
    obtain ⟨D₀, hD₀, hbound⟩ := exists_metric_deriv_norm_reference_bound hK' gRef g₀ m
    set δ' : ℝ := δ / ((D₀ + 1) * (m + 1)) with hδ'def
    have hD₀1 : 0 < D₀ + 1 := by linarith
    have hδ' : 0 < δ' := div_pos hδ (mul_pos hD₀1 (by positivity))
    -- reference change at the fixed base `g₀`
    have hconv : ∀ G : SmoothRiemannianMetric 𝓘(ℝ, E) L.domain,
        metricDerivNormSupOn K' m G g₀ gRef < δ' →
          ∀ z ∈ interior K', ∀ q ≤ m, metricDerivNorm q G g₀ g₀ z ≤ δ := by
      intro G hG z hz q hq
      have hz' : z ∈ K' := interior_subset hz
      have hsum : ∑ j ∈ Finset.range (m + 1), metricDerivNorm j G g₀ gRef z ≤ (m + 1) * δ' :=
        calc ∑ j ∈ Finset.range (m + 1), metricDerivNorm j G g₀ gRef z
            ≤ ∑ _j ∈ Finset.range (m + 1), δ' := Finset.sum_le_sum fun j hj =>
              (derivNorm_le_sup hK' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) G g₀ gRef
                hz').trans hG.le
          _ = (m + 1) * δ' := by simp
      have e : (D₀ + 1) * ((m + 1) * δ') = δ := by
        rw [← mul_assoc, hδ'def]
        exact mul_div_cancel₀ δ (mul_ne_zero hD₀1.ne' (by positivity))
      calc metricDerivNorm q G g₀ g₀ z
          ≤ D₀ * ∑ j ∈ Finset.range (m + 1), metricDerivNorm j G g₀ gRef z :=
            hbound G g₀ q hq z hz'
        _ ≤ D₀ * ((m + 1) * δ') := mul_le_mul_of_nonneg_left hsum hD₀
        _ ≤ (D₀ + 1) * ((m + 1) * δ') :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hδ'.le)
        _ = δ := e
    -- the stage metrics, close to `g₀` in the reference `L.metric`
    have hT : Tendsto (fun z : ℝ × ℕ => (z.1 - τ (L.sub z.2), z.2)) (𝓝 w₀ ×ˢ atTop)
        (𝓝 (w₀ - T₀) ×ˢ atTop) :=
      (tendsto_fst.sub (D.tendsto_base_time.comp tendsto_snd)).prodMk tendsto_snd
    have hA := hT.eventually (L.eventually_metricDerivNormSupOn_pullback_lt hσ₀ hK' m hδ')
    -- the limit metrics, close to `g₀` in the reference `L.metric`
    set c : ℝ := ((s + t) / 2 + (w₀ - T₀)) / 2 with hc
    have hac : (s + t) / 2 < c := by linarith [hσ₀.1]
    have hcσ : c < w₀ - T₀ := by linarith [hσ₀.1]
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := L.exists_limit_dist_lt hac (hcσ.trans hσ₀.2) hK' m hδ'
    set ρ : ℝ := min δ₁ (min (w₀ - T₀ - c) (t - (w₀ - T₀)))
    have hρ0 : 0 < ρ := lt_min hδ₁ (lt_min (by linarith) (by linarith [hσ₀.2]))
    have hInf : ∀ᶠ w in 𝓝 w₀, metricDerivNormSupOn K' m (L.limit (w - T₀)) g₀ gRef < δ' := by
      filter_upwards [Metric.ball_mem_nhds w₀ hρ0] with w hw
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have hρ₁ : ρ ≤ δ₁ := min_le_left _ _
      have hρ₂ : ρ ≤ w₀ - T₀ - c := (min_le_right _ _).trans (min_le_left _ _)
      have hρ₃ : ρ ≤ t - (w₀ - T₀) := (min_le_right _ _).trans (min_le_right _ _)
      refine hδ₁' _ ⟨by linarith, by linarith⟩ _ ⟨hcσ.le, hσ₀.2.le⟩ ?_
      rw [abs_lt]
      constructor <;> linarith
    have hI : ∀ᶠ z : ℝ × ℕ in 𝓝 w₀ ×ˢ atTop,
        metricDerivNormSupOn K' m (L.limit (z.1 - T₀)) g₀ gRef < δ' :=
      tendsto_fst.eventually hInf
    filter_upwards [hA, hI] with z hzA hzI x hx q hq
    exact metric_deriv_norm_reference_change_le isOpen_interior _ (D.limitMetric z.1) g₀ m
      hδ.le hδ1.le hδdim hδε (fun y hy q hq => hconv _ hzA y hy q hq)
      (fun y hy q hq => hconv _ hzI y hy q hq) x (hKK' hx) q hq
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (isCompact_Icc.mem_nhdsSet_prod_of_forall key)
  filter_upwards [hV] with k hk w hw x hx q hq
  exact hUV (Set.mk_mem_prod (subset_of_mem_nhdsSet hU hw) hk) x hx q hq

end Estimate

/-! ### The adapter -/

section Adapter

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

attribute [local instance] uliftChartedSpace isManifold_ulift

/-- **The metric of an open subset, read on `ULift`, is a local pull-back**: for an open `U` of a
manifold modelled on `ℝⁿ`, the pull-back of a metric `G` along `Subtype.val ∘ ULift.down` is
`uliftMetric (G|_U)` (`localPullMetric_comp`, `inner_mfderiv_subtype_val`,
`inner_mfderiv_ulift_down`). With `U = M'` it writes the metric of the chart `φ_∞` as a local
pull-back of the limit metric (the `restrictOpen` and `ULift` step of scout S-L9's route for
Theorem 9.21(a), metric line). Infrastructure (P): an identity of metrics. -/
private theorem localPullMetric_val_down {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    (G : SmoothRiemannianMetric (𝓡 n) N) (U : TopologicalSpace.Opens N)
    (hι : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Subtype.val ∘ (ULift.down : ULift.{u} U → U))) :
    localPullMetric G (Subtype.val ∘ (ULift.down : ULift.{u} U → U)) hι =
      uliftMetric (G.restrictOpen U) := by
  rw [← localPullMetric_comp G Subtype.val ULift.down (isLocalDiffeomorph_subtype_val U)
    isLocalDiffeomorph_ulift_down hι]
  apply SmoothRiemannianMetric.ext_inner
  intro q a b
  rw [localPullMetric_inner, localPullMetric_inner, inner_mfderiv_subtype_val,
    inner_mfderiv_ulift_down]

namespace KernelExtension

/-- **The stage maps of the atlas member built from `φ_∞`** (the probe's `a0ToCarrier`, scout
S-L9): `q ↦ D.toCarrier (Φ.d k) q.down`, from the carrier `ULift M'` of the chart
`φ_∞ = X.toRegularChart hheat hconj` into the stage chart `D.chart (Φ.d k)`. They are the spatial
parts of the maps `ψ_k` of Theorem 9.21 for this atlas member. A definition: it matches Air's
lambda in CP-c4 (`convergesIff_toRegularChart_comp`) only at default transparency, so close goals
against CP-c4 by `exact`, or by `rw [stageMap_eq]`, not by reducible-transparency `simp`.
Infrastructure (P). -/
def stageMap (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (k : ℕ) : (X.toRegularChart hheat hconj).Carrier → (D.chart (Φ.d k)).Carrier :=
  fun q => D.toCarrier (Φ.d k) (ULift.down (q : ULift.{u} D.spaceOpens)).1

/-- The stage maps are Air's lambda `fun k q => D.toCarrier (Φ.d k) q.down.1` (the maps of
`convergesIff_toRegularChart_comp`, Theorem 9.21(c) for `φ_∞`), by `rfl`, as scout S-L9 planned
for the `hc` binder. Infrastructure (P): a definitional identity. -/
theorem stageMap_eq (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) :
    X.stageMap hheat hconj = fun k q => D.toCarrier (Φ.d k) q.down.1 :=
  rfl

/-- **The stage maps are local diffeomorphisms** (for every `k`), for a smooth realization: the
composite of the local diffeomorphisms `ULift.down`, the open inclusion `M' → L.domain` and
`D.toCarrier (Φ.d k)` (`D.IsSmooth`), scout S-L9's route. Part of the embedding field of the
atlas member of Theorem 9.21. Infrastructure (P): a composite of existing local
diffeomorphisms. -/
theorem isLocalDiffeomorph_stageMap (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (hsm : D.IsSmooth) (k : ℕ) :
    IsLocalDiffeomorph (𝓡 (X.toRegularChart hheat hconj).dim) (𝓡 (D.chart (Φ.d k)).dim) ∞
      (X.stageMap hheat hconj k) :=
  have hι : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (Subtype.val ∘ (ULift.down : ULift.{u} D.spaceOpens → D.spaceOpens)) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val D.spaceOpens)
      isLocalDiffeomorph_ulift_down
  isLocalDiffeomorph_comp (hsm (Φ.d k)).1 hι

/-- **The embedding field of the atlas member built from `φ_∞`** (the probe's
`a0_eventually_embedding`, scout S-L9): eventually (in fact for every `k`), the chart times
`(lo, hi)` of `φ_∞` lie in those of the stage chart (`Realization.window_openTimes`), and the stage
map is injective (`Realization.injective_toCarrier`) and a local diffeomorphism
(`isLocalDiffeomorph_stageMap`). Infrastructure (P): F0's field shape for the Lemma 9.23
objects. -/
theorem eventually_embedding_stageMap (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (hsm : D.IsSmooth) :
    ∀ᶠ k in atTop, (X.toRegularChart hheat hconj).times ⊆ (D.chart (Φ.d k)).times ∧
      Function.Injective (X.stageMap hheat hconj k) ∧
      IsLocalDiffeomorph (𝓡 (X.toRegularChart hheat hconj).dim) (𝓡 (D.chart (Φ.d k)).dim) ∞
        (X.stageMap hheat hconj k) :=
  Eventually.of_forall fun k =>
    ⟨fun w (hw : w ∈ Ioo D.lo D.hi) => (D.window_openTimes (Φ.d k) (Ioo_subset_Icc_self hw)).1,
      fun _ _ hab => ULift.ext (Subtype.ext (D.injective_toCarrier (Φ.d k) hab)),
      X.isLocalDiffeomorph_stageMap hheat hconj hsm k⟩

/-- **Theorem 9.21(a), metric line, for the atlas member built from `φ_∞`** (the probe's
`a0_metric_tendsto`, scout S-L9): along `ns = D.idx ∘ Φ.d`, for every compact `K` of `ULift M'`,
every compact window `[a, b] ⊆ (lo, hi)`, every order `m` and `ε > 0`, for large `k` the stage
metric pulled back along `stageMap k` is `ε`-close in `C^m(K)` to the chart metric of `φ_∞`,
uniformly in `w ∈ [a, b]`. From the metric identity of `D.IsSmooth` and the convergence of the
local flow limit (the private estimate above), transported to `ULift M'` by the naturality of the
derivative norms under local diffeomorphisms. Infrastructure (P): F0's field shape for the
Lemma 9.23 objects. -/
theorem metricTendsto_toRegularChart (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (hsm : D.IsSmooth) :
    MetricTendsto (fun o => P (o.map (D.idx ∘ Φ.d))) (X.toRegularChart hheat hconj)
      (fun k => D.chart (Φ.d k)) (X.stageMap hheat hconj) := by
  intro K hK a b hab m ε hε
  have hι : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (Subtype.val ∘ (ULift.down : ULift.{u} D.spaceOpens → D.spaceOpens)) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val D.spaceOpens)
      isLocalDiffeomorph_ulift_down
  have hKι := hK.image hι.contMDiff.continuous
  filter_upwards [Φ.strictMono_d.tendsto_atTop.eventually
    (eventually_metricDerivNorm_pullback_le D hKι hab m (half_pos hε))] with k hk
  refine ⟨X.isLocalDiffeomorph_stageMap hheat hconj hsm k, fun w hw => ?_⟩
  have h₁ : localPullMetric ((D.chart (Φ.d k)).metric w) (X.stageMap hheat hconj k)
      (X.isLocalDiffeomorph_stageMap hheat hconj hsm k) =
      localPullMetric (L.pullback (Φ.d k) (w - τ (L.sub (Φ.d k)))) _ hι := by
    refine (localPullMetric_comp _ (D.toCarrier (Φ.d k)) _ (hsm (Φ.d k)).1 hι
      (X.isLocalDiffeomorph_stageMap hheat hconj hsm k)).symm.trans ?_
    congr 1
    apply SmoothRiemannianMetric.ext_inner
    intro p a' b'
    rw [localPullMetric_inner]
    exact (hsm (Φ.d k)).2 w (hab hw) p a' b'
  have h₂ : (X.toRegularChart hheat hconj).metric w = localPullMetric (D.limitMetric w) _ hι :=
    (localPullMetric_val_down _ _ hι).symm
  rw [h₁, h₂]
  refine (metricDerivNormSupOn_le_of_forall K m _ _ _ (ε / 2) (half_pos hε).le
    fun q hq x hx => ?_).trans_lt (half_lt_self hε)
  exact (metricDerivNorm_localPullMetric (L.pullback (Φ.d k) (w - τ (L.sub (Φ.d k))))
    (D.limitMetric w) (D.limitMetric w) _ hι q x).trans_le (hk w hw _ ⟨x, hx, rfl⟩ q hq)

/-- **The atlas member built from `φ_∞`**, as data (the probe's `a0_adapter` assembly, scout
S-L9): limit chart `φ_∞ = X.toRegularChart hheat hconj`, stage charts `D.chart ∘ Φ.d`, stage maps
`stageMap`, along `ns = D.idx ∘ Φ.d`; the embedding field and Theorem 9.21(a), metric line, are
proved here, and the hereditary Theorem 9.21(c) and (f) are the hypotheses `hc` and `hf`.
Infrastructure (P). -/
def toConvergenceChart (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (hsm : D.IsSmooth)
    (hc : ∀ κ : ℕ → ℕ, StrictMono κ →
      ConvergesIff (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ)) J
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)))
    (hf : ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k))) :
    ConvergenceChart (fun o => P (o.map (D.idx ∘ Φ.d))) (C.reindex (Option.map (D.idx ∘ Φ.d))) J
    where
  lim := X.toRegularChart hheat hconj
  chart k := D.chart (Φ.d k)
  toCarrier := X.stageMap hheat hconj
  eventually_embedding := X.eventually_embedding_stageMap hheat hconj hsm
  metric_tendsto := X.metricTendsto_toRegularChart hheat hconj hsm
  converges_iff := hc
  conjugate_tendsto := hf

/-- **The A0 assembly** (the probe's `a0_adapter`, scout S-L9): given the hereditary Theorem
9.21(c) (`hc`) and (f) (`hf`) for `φ_∞`, the stage charts `D.chart ∘ Φ.d` and the maps `stageMap`,
there is an atlas member of the data reindexed along `ns = D.idx ∘ Φ.d` with limit chart `φ_∞`
and stage charts `D.chart ∘ Φ.d` (`toConvergenceChart`). Infrastructure (P). -/
theorem exists_convergenceChart (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (hsm : D.IsSmooth)
    (hc : ∀ κ : ℕ → ℕ, StrictMono κ →
      ConvergesIff (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ)) J
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)))
    (hf : ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k))) :
    ∃ K : ConvergenceChart (fun o => P (o.map (D.idx ∘ Φ.d)))
        (C.reindex (Option.map (D.idx ∘ Φ.d))) J,
      K.lim = X.toRegularChart hheat hconj ∧ ∀ k, K.chart k = D.chart (Φ.d k) :=
  ⟨X.toConvergenceChart hheat hconj hsm hc hf, rfl, fun _ => rfl⟩

/-- **The A0 assembly with Theorem 9.21(c) discharged**: `exists_convergenceChart` with `hc`
given by Air's CP-c4 (`convergesIff_toRegularChart_comp`), so that only the hereditary Theorem
9.21(f) for `φ_∞` (the lead's L6c (f)) remains a hypothesis; the corollary scout S-L9 planned.
Infrastructure (P): an assembly. -/
theorem exists_convergenceChart_of_conjugateTendsto (X : KernelExtension Φ Cs)
    (hheat : X.HeatField) (hconj : X.ConjugateField) (hsm : D.IsSmooth)
    (hf : ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k))) :
    ∃ K : ConvergenceChart (fun o => P (o.map (D.idx ∘ Φ.d)))
        (C.reindex (Option.map (D.idx ∘ Φ.d))) J,
      K.lim = X.toRegularChart hheat hconj ∧ ∀ k, K.chart k = D.chart (Φ.d k) :=
  X.exists_convergenceChart hheat hconj hsm (X.convergesIff_toRegularChart_comp hheat hconj) hf

end KernelExtension

end Adapter

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
