/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairControlledIsometry
import RicciFlow.Bamler.MetricFlow.ClosedSliceRestriction
import RicciFlow.Bamler.MetricFlow.ClosedSliceContinuity
import RicciFlow.Bamler.MetricFlow.PairSingletonSlice
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.Bamler.Compactness.Stability
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# The metric flow pair of a conjugate heat flow, restricted to its supports

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023. Definition 5.1(3)
requires `supp μ_t = 𝒳_t` at every time of a metric flow pair. Metric measure spaces are
identified when their supports are isometric (Section 2.4), and `𝕄_r(V, b)` consists of
"isometry classes of metric measure spaces of full support" (Definition 2.17). Lemma 7.3 applies
this convention to `(M, d_{g_{t_max}}, v dg_{t_max})`, whose density may vanish on an open set.

For a conjugate heat flow `(μ_t)` on an arbitrary metric flow `𝒳` over `I`, this file restricts
every slice `𝒳_t` to the closed set `supp μ_t`, with the inherited distance and the original
backward rows. The result is a metric flow pair over `I` in the sense of Definition 5.1, defined at
every time of `I` (`MetricFlowPair.ofConjugateHeatFlowSupport`).

At a time `s` with a later time `t` the support of `μ_s` is the intrinsic support, which carries
every row from time `t` (`ConjugateHeatFlow.support_eq_sliceSupport`). At a greatest time the
intrinsic support is the whole slice (`sliceSupport_eq_univ_of_greatest`). The existing
`restrictClosedSlices` assumes `sliceSupport t ⊆ S t` and therefore cannot shrink a terminal
slice. The restriction used here is the engine `restrictCarriedSlices` of
`ClosedSliceRestriction`, which assumes only what its construction uses: every strictly backward
row from a point of `S t` is carried by `S s`. `restrictClosedSlices` is defined as its special
case (`restrictClosedSlices_eq_restrictCarriedSlices`). Its inclusion and kernel lemmas are in
`ClosedSliceRestriction`, its variance, concentration and continuity lemmas in
`ClosedSliceContinuity`.

Main declarations:
- `MetricFlow.ConjugateHeatFlow.restrictSupport`, `ConjugateHeatFlow.onSupport`: the flow on the
  supports and the conjugate heat flow of the restricted probabilities;
- `MetricFlowPair.ofConjugateHeatFlowSupport`: the resulting metric flow pair, with its slices,
  kernels, probabilities and variances identified with the original ones;
- `MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_iff`: the conditions of journal
  Definition 7.1 for this pair, in terms of the original flow, as an equivalence;
- `MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest`:
  the pair of a conjugate heat kernel based at a greatest time satisfies Definition 7.1 with
  `V = 0`; its terminal slice is a single point
  (`hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest`), so its class
  lies in `F_I^{J,*}` (Definition 5.2);
- `MetricFlowPairSpace.ofPair_ofConjugateHeatFlowSupport`: if `μ` already has full support, the
  support pair has the same class as `MetricFlowPair.ofConjugateHeatFlow`;
- `MetricFlow.conjugateHeatKernelOfGreatest_probability_eq_conjugateHeatKernel`: the conjugate
  heat kernel at a greatest time agrees with the existing `MetricFlow.conjugateHeatKernel`;
- `MetricFlowPairSpace.ofPair_mem_compactnessClass_iff`: the class of an `H`-concentrated pair
  lies in `𝔽_I^J(H, V, b, r)` exactly when the pair itself satisfies Definition 7.1.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)

namespace ConjugateHeatFlow

variable {F} (μ : F.ConjugateHeatFlow)

/-- Every strictly backward row is carried by the support of the distinguished probability. -/
theorem ae_mem_support_of_lt (s t : I) (hst : s < t) (x : F.Slice t) :
    ∀ᵐ y ∂F.kernel s t hst.le x, y ∈ (μ.probability s : Measure (F.Slice s)).support := by
  rw [ConjugateHeatFlow.support_eq_sliceSupport F μ s t hst]
  filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
  exact hy

/-- **The metric flow on the supports.** Every slice `𝒳_t` is restricted to `supp μ_t`, with the
inherited distance and the original backward rows. -/
noncomputable def restrictSupport : MetricFlow.{u} I :=
  F.restrictCarriedSlices (fun t => (μ.probability t : Measure (F.Slice t)).support)
    (fun _ => Measure.isClosed_support) (fun s t hst x => μ.ae_mem_support_of_lt s t hst x.val)

/-- The slices of `restrictSupport` are the supports (definitionally). -/
theorem restrictSupport_slice (t : I) :
    μ.restrictSupport.Slice t = ↥(μ.probability t : Measure (F.Slice t)).support :=
  rfl

/-- The inclusion of a support slice preserves distances. -/
theorem restrictSupport_isometry (t : I) :
    Isometry (fun x : μ.restrictSupport.Slice t => (x.val : F.Slice t)) :=
  F.restrictCarriedSlices_isometry _ _ _ t

/-- The inclusion of a support slice is a measurable embedding. -/
theorem restrictSupport_measurableEmbedding (t : I) :
    MeasurableEmbedding (Subtype.val : μ.restrictSupport.Slice t → F.Slice t) :=
  F.restrictCarriedSlices_measurableEmbedding
    (fun t => (μ.probability t : Measure (F.Slice t)).support) (fun _ => Measure.isClosed_support)
    (fun s t hst x => μ.ae_mem_support_of_lt s t hst x.val) t

/-- The inclusion recovers the original backward rows. -/
theorem restrictSupport_map_kernel (s t : I) (hst : s ≤ t) (x : μ.restrictSupport.Slice t) :
    (μ.restrictSupport.kernel s t hst x).map Subtype.val = F.kernel s t hst x.val :=
  F.restrictCarriedSlices_map_kernel _ _ _ s t hst x

/-- The inclusion commutes with backward evolution of measures. -/
theorem restrictSupport_map_comp (s t : I) (hst : s ≤ t)
    (ν : Measure (μ.restrictSupport.Slice t)) :
    (μ.restrictSupport.kernel s t hst ∘ₘ ν).map Subtype.val =
      F.kernel s t hst ∘ₘ ν.map Subtype.val :=
  F.restrictCarriedSlices_map_comp _ _ _ s t hst ν

/-- Support restriction preserves the extended variance of every pair of backward rows. -/
theorem restrictSupport_metricVariance (s t : I) (hst : s ≤ t)
    (x y : μ.restrictSupport.Slice t) :
    metricVariance (μ.restrictSupport.kernel s t hst x) (μ.restrictSupport.kernel s t hst y) =
      metricVariance (F.kernel s t hst x.val) (F.kernel s t hst y.val) :=
  F.restrictCarriedSlices_metricVariance _ _ _ s t hst x y

/-- The inclusion pushes the restricted probability back to the original one. -/
theorem map_onSupport_probability (t : I) :
    (((μ.probability t).onSupport :
        Measure ↥(μ.probability t : Measure (F.Slice t)).support)).map Subtype.val =
      (μ.probability t : Measure (F.Slice t)) := by
  change ((μ.probability t : Measure (F.Slice t)).comap Subtype.val).map Subtype.val = _
  rw [map_comap_subtype_coe Measure.isClosed_support.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (μ.probability t : Measure (F.Slice t)).support_mem_ae

/-- **The distinguished probabilities on their supports** form a conjugate heat flow on the flow
of the supports. -/
noncomputable def onSupport : μ.restrictSupport.ConjugateHeatFlow where
  probability t := (μ.probability t).onSupport
  reproduction s t hst :=
    (μ.restrictSupport_measurableEmbedding s).map_injective
      ((μ.map_onSupport_probability s).trans ((μ.reproduction s t hst).trans
        ((congrArg (F.kernel s t hst ∘ₘ ·) (μ.map_onSupport_probability t)).symm.trans
          (μ.restrictSupport_map_comp s t hst _).symm)))

/-- The restricted probabilities are the canonical support probabilities. -/
theorem onSupport_probability (t : I) :
    μ.onSupport.probability t = (μ.probability t).onSupport :=
  rfl

/-- The restricted probabilities have full support (journal Definition 5.1(3)). -/
theorem onSupport_support (t : I) :
    (μ.onSupport.probability t : Measure (μ.restrictSupport.Slice t)).support = univ :=
  Measure.support_eq_univ (μ := ((μ.probability t).onSupport :
    Measure (μ.probability t : Measure (F.Slice t)).support))

/-- In an `H`-concentrated flow, a variance bound `B` at the time `sup I ∈ I` gives
`Var(μ_t) ≤ B + H (sup I - t)` at every earlier time. -/
theorem variance_le_of_sSup_mem {H : ℝ≥0} (hF : F.IsHConcentrated H) (hT : sSup I ∈ I)
    {B : ℝ} (hB : 0 ≤ B) (hvar : μ.variance ⟨sSup I, hT⟩ ≤ ENNReal.ofReal B)
    (t : I) (ht : (t : ℝ) < sSup I) :
    μ.variance t ≤ ENNReal.ofReal (B + (H : ℝ) * (sSup I - t)) := by
  calc
    μ.variance t ≤ μ.variance ⟨sSup I, hT⟩ + ENNReal.ofReal ((H : ℝ) * (sSup I - t)) :=
      F.variance_le hF μ μ t ⟨sSup I, hT⟩ ht.le
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal ((H : ℝ) * (sSup I - t)) := add_le_add hvar le_rfl
    _ = _ := (ENNReal.ofReal_add hB (mul_nonneg H.property (sub_nonneg.mpr ht.le))).symm

end ConjugateHeatFlow

variable {F} in
/-- `H`-concentration passes to the flow on the supports of a conjugate heat flow with the same
`H`. -/
theorem IsHConcentrated.restrictSupport (μ : F.ConjugateHeatFlow) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) : μ.restrictSupport.IsHConcentrated H :=
  hF.restrictCarriedSlices _ _ _

/-- **The conjugate heat kernel based at a point of a greatest time**, `ν_{x₀;s}`, as a conjugate
heat flow on the entire flow: the conjugate heat flow with terminal probability `δ_{x₀}`
(journal Proposition 3.14). -/
noncomputable def conjugateHeatKernelOfGreatest {T : ℝ} (hT : IsGreatest I T)
    (x₀ : F.Slice ⟨T, hT.1⟩) : F.ConjugateHeatFlow :=
  F.conjugateHeatFlowOfTerminal ⟨T, hT.1⟩ (fun s => hT.2 s.2) (diracProba x₀)

/-- The conjugate heat kernel is the row of the base point: `ν_{x₀;s} = ν_{x₀,T;s}`. -/
theorem conjugateHeatKernelOfGreatest_probability {T : ℝ} (hT : IsGreatest I T)
    (x₀ : F.Slice ⟨T, hT.1⟩) (s : I) :
    ((F.conjugateHeatKernelOfGreatest hT x₀).probability s : Measure (F.Slice s)) =
      F.kernel s ⟨T, hT.1⟩ (hT.2 s.2) x₀ := by
  change F.kernel s ⟨T, hT.1⟩ (hT.2 s.2) ∘ₘ Measure.dirac x₀ = _
  exact Measure.dirac_bind (Kernel.measurable _) x₀

/-- **Agreement with the existing conjugate heat kernel.** At every time, the conjugate heat kernel
based at a greatest time `T` has the probability of `conjugateHeatKernel`, which lives on the
restriction of the flow to `I ∩ Iic T` (equal to `I`, but not definitionally). -/
theorem conjugateHeatKernelOfGreatest_probability_eq_conjugateHeatKernel {T : ℝ}
    (hT : IsGreatest I T) (x₀ : F.Slice ⟨T, hT.1⟩) (s : I) :
    (F.conjugateHeatKernelOfGreatest hT x₀).probability s =
      (F.conjugateHeatKernel ⟨T, hT.1⟩ x₀).probability ⟨s, s.2, hT.2 s.2⟩ :=
  Subtype.ext (F.conjugateHeatKernelOfGreatest_probability hT x₀ s)

/-- At the greatest time the conjugate heat kernel is the point mass `δ_{x₀}`. -/
theorem conjugateHeatKernelOfGreatest_probability_self {T : ℝ} (hT : IsGreatest I T)
    (x₀ : F.Slice ⟨T, hT.1⟩) :
    ((F.conjugateHeatKernelOfGreatest hT x₀).probability ⟨T, hT.1⟩ :
      Measure (F.Slice ⟨T, hT.1⟩)) = Measure.dirac x₀ := by
  rw [conjugateHeatKernelOfGreatest_probability, F.kernel_refl, Kernel.id_apply]

end Bamler.MetricFlow

namespace Bamler.Compactness

/-- A point mass has zero variance and satisfies every mass bound with `b ≤ 1` at scale
`r ≥ 0`. -/
theorem hasVarianceMassBounds_diracProba {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x₀ : X) {r : ℝ} (hr : 0 ≤ r) {b : ℝ → ℝ}
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) (V : ℝ≥0) :
    Compactness.HasVarianceMassBounds (diracProba x₀) r V b := by
  refine ⟨?_, fun δ hδ => ?_⟩
  · change metricVariance (Measure.dirac x₀) (Measure.dirac x₀) ≤ _
    rw [metricVariance_dirac_dirac, edist_self]
    simp
  · change Measure.dirac x₀ {x | Measure.dirac x₀ (Metric.closedBall x (δ * r)) <
      ENNReal.ofReal (b δ)} ≤ _
    have hx : x₀ ∉ {x | Measure.dirac x₀ (Metric.closedBall x (δ * r)) <
        ENNReal.ofReal (b δ)} := by
      intro h
      have h' : Measure.dirac x₀ (Metric.closedBall x₀ (δ * r)) < ENNReal.ofReal (b δ) := h
      rw [Measure.dirac_apply_of_mem (Metric.mem_closedBall_self
        (mul_nonneg hδ.1.le hr))] at h'
      exact absurd h' (not_lt.mpr (ENNReal.ofReal_le_one.mpr (hb δ hδ)))
    rw [Measure.dirac_apply, indicator_of_notMem hx]
    exact bot_le

end Bamler.Compactness

namespace Bamler.MetricFlowPair

open MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I} (μ : F.ConjugateHeatFlow)

/-- **The metric flow pair of a conjugate heat flow on its supports** (journal Definition 5.1, with
the support convention of Section 2.4). The slices are the supports `supp μ_t ⊆ 𝒳_t` with the
inherited distances, the kernels are the original backward rows, and the distinguished
probabilities are the restrictions of `μ_t`. It is defined at every time of `I`. It is reducible,
so that its time domain is reducibly `I` and the slice instances of the original flow apply. -/
@[reducible] noncomputable def ofConjugateHeatFlowSupport : MetricFlowPair.{u} I where
  times := I
  subset := Subset.rfl
  null_compl := by simp
  flow := μ.restrictSupport
  conjugate := μ.onSupport
  fullSupport := μ.onSupport_support

/-- The pair is defined at every time of `I`. -/
theorem ofConjugateHeatFlowSupport_times : (ofConjugateHeatFlowSupport μ).times = I :=
  rfl

/-- The pair is fully defined over every subset of `I`. -/
theorem isFullyDefinedOn_ofConjugateHeatFlowSupport {J : Set ℝ} (hJ : J ⊆ I) :
    (ofConjugateHeatFlowSupport μ).IsFullyDefinedOn J :=
  hJ

/-- The slices of the pair are the supports (definitionally). -/
theorem ofConjugateHeatFlowSupport_slice (t : I) :
    (ofConjugateHeatFlowSupport μ).flow.Slice t =
      ↥(μ.probability t : Measure (F.Slice t)).support :=
  rfl

/-- The kernels of the pair are the original backward rows. -/
theorem ofConjugateHeatFlowSupport_map_kernel (s t : I) (hst : s ≤ t)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice t) :
    ((ofConjugateHeatFlowSupport μ).flow.kernel s t hst x).map Subtype.val =
      F.kernel s t hst x.val :=
  μ.restrictSupport_map_kernel s t hst x

/-- The distinguished probabilities of the pair are the original probabilities. -/
theorem ofConjugateHeatFlowSupport_map_probability (t : I) :
    ((ofConjugateHeatFlowSupport μ).conjugate.probability t :
        Measure ((ofConjugateHeatFlowSupport μ).flow.Slice t)).map Subtype.val =
      (μ.probability t : Measure (F.Slice t)) :=
  μ.map_onSupport_probability t

/-- At a time where `μ_t` has full support, the slice of the pair is isometric to the original
slice through the inclusion. -/
noncomputable def ofConjugateHeatFlowSupportSliceIsometry (t : I)
    (h : (μ.probability t : Measure (F.Slice t)).support = univ) :
    (ofConjugateHeatFlowSupport μ).flow.Slice t ≃ᵢ F.Slice t where
  toFun := Subtype.val
  invFun x := ⟨x, by
    change x ∈ (μ.probability t : Measure (F.Slice t)).support
    rw [h]
    exact mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_subtype_coe

/-- The variance of the pair is the original variance. -/
theorem ofConjugateHeatFlowSupport_variance (t : I) :
    (ofConjugateHeatFlowSupport μ).conjugate.variance t = μ.variance t := by
  unfold ConjugateHeatFlow.variance
  exact (metricVariance_map_isometry (X := (ofConjugateHeatFlowSupport μ).flow.Slice t)
    (Y := F.Slice t) _ _ (f := Subtype.val) isometry_subtype_coe).symm.trans
    (congrArg₂ metricVariance (ofConjugateHeatFlowSupport_map_probability μ t)
      (ofConjugateHeatFlowSupport_map_probability μ t))

/-- The left-limit variance of the pair is the original one. -/
theorem ofConjugateHeatFlowSupport_leftVarianceLimsup (T : ℝ) :
    (ofConjugateHeatFlowSupport μ).conjugate.leftVarianceLimsup T = μ.leftVarianceLimsup T := by
  unfold ConjugateHeatFlow.leftVarianceLimsup
  exact congrArg (fun u => Filter.limsup u (comap (Subtype.val : I → ℝ) (𝓝[<] T)))
    (funext (ofConjugateHeatFlowSupport_variance μ))

/-- The variance and mass bounds of the pair are those of the original probabilities. -/
theorem hasVarianceMassBounds_ofConjugateHeatFlowSupport_iff (t : I) (r : ℝ) (V : ℝ≥0)
    (b : ℝ → ℝ) :
    Compactness.HasVarianceMassBounds ((ofConjugateHeatFlowSupport μ).conjugate.probability t)
        r V b ↔
      Compactness.HasVarianceMassBounds (μ.probability t) r V b :=
  Compactness.hasVarianceMassBounds_onSupport (μ.probability t) r V b

/-- If `μ_t` is a point mass, the slice of the pair at `t` is a single point. -/
theorem hasSingletonSlice_ofConjugateHeatFlowSupport (t : I) (x : F.Slice t)
    (hx : (μ.probability t : Measure (F.Slice t)) = Measure.dirac x) :
    (ofConjugateHeatFlowSupport μ).HasSingletonSlice t := by
  have hsub : (μ.probability t : Measure (F.Slice t)).support ⊆ {x} := by
    rw [hx]
    exact Measure.support_subset_of_isClosed isClosed_singleton
      ((mem_ae_dirac_iff (measurableSet_singleton x)).mpr rfl)
  refine ⟨t.2, ⟨fun a b => Subtype.ext ?_⟩⟩
  exact (hsub a.2).trans (hsub b.2).symm

/-- **Journal Definition 7.1 for the pair of a conjugate heat flow on its supports.** If the flow
is `H`-concentrated, the terminal probability obeys the variance and mass bounds when
`sup I ∈ J`, and `Var(μ_t) ≤ V r² + H (sup I - t)` at earlier times otherwise, then the pair
satisfies the representative conditions of Definition 7.1. -/
theorem compactnessBounds_ofConjugateHeatFlowSupport {J : Set ℝ} (hJ : J ⊆ I) {H V : ℝ≥0}
    {b : ℝ → ℝ} {r : ℝ} (hF : F.IsHConcentrated H)
    (hterm : ∀ hT : sSup I ∈ J,
      Compactness.HasVarianceMassBounds (μ.probability ⟨sSup I, hJ hT⟩) r V b)
    (hleft : sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
      μ.variance t ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) :
    (ofConjugateHeatFlowSupport μ).CompactnessBounds J H V b r where
  fully := hJ
  concentrated := hF.restrictSupport μ
  terminal hT :=
    (hasVarianceMassBounds_ofConjugateHeatFlowSupport_iff μ ⟨sSup I, hJ hT⟩ r V b).mpr
      (hterm hT)
  left_limit hT := by
    rw [ofConjugateHeatFlowSupport_leftVarianceLimsup]
    exact μ.leftVarianceLimsup_le_of_variance_bound (hleft hT)

/-- **The conditions of journal Definition 7.1 for the support pair, as an equivalence.** For an
order-connected `I` bounded above and an `H`-concentrated flow, the pair satisfies Definition 7.1
exactly when the terminal probability obeys the variance and mass bounds if `sup I ∈ J`, and
`Var(μ_t) ≤ V r² + H (sup I - t)` at earlier times if `sup I ∉ J`. In particular the second
condition cannot be dropped. -/
theorem compactnessBounds_ofConjugateHeatFlowSupport_iff (hI : I.OrdConnected)
    (hbdd : BddAbove I) {J : Set ℝ} (hJ : J ⊆ I) {H V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hF : F.IsHConcentrated H) :
    (ofConjugateHeatFlowSupport μ).CompactnessBounds J H V b r ↔
      (∀ hT : sSup I ∈ J,
        Compactness.HasVarianceMassBounds (μ.probability ⟨sSup I, hJ hT⟩) r V b) ∧
      (sSup I ∉ J → ∀ t : I, (t : ℝ) < sSup I →
        μ.variance t ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) := by
  refine ⟨fun h => ⟨fun hT => ?_, fun _ t ht => ?_⟩, fun h =>
    compactnessBounds_ofConjugateHeatFlowSupport μ hJ hF h.1 h.2⟩
  · exact (hasVarianceMassBounds_ofConjugateHeatFlowSupport_iff μ _ r V b).mp (h.terminal hT)
  · rw [← ofConjugateHeatFlowSupport_variance]
    exact h.variance_le_of_lt hI hbdd t ht

/-- **Journal Definition 7.1 for the support pair, with the literal clause (2b).** If the flow is
`H`-concentrated, the terminal probability obeys the variance and mass bounds when `sup I ∈ J`, and
the left-limit variance of `μ` at `sup I` is at most `V r²` otherwise, then the support pair
satisfies the conditions of Definition 7.1. -/
theorem compactnessBounds_ofConjugateHeatFlowSupport_of_leftVarianceLimsup {J : Set ℝ}
    (hJ : J ⊆ I) {H V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} (hF : F.IsHConcentrated H)
    (hterm : ∀ hT : sSup I ∈ J,
      Compactness.HasVarianceMassBounds (μ.probability ⟨sSup I, hJ hT⟩) r V b)
    (hlim : sSup I ∉ J → μ.leftVarianceLimsup (sSup I) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (ofConjugateHeatFlowSupport μ).CompactnessBounds J H V b r where
  fully := hJ
  concentrated := hF.restrictSupport μ
  terminal hT :=
    (hasVarianceMassBounds_ofConjugateHeatFlowSupport_iff μ ⟨sSup I, hJ hT⟩ r V b).mpr
      (hterm hT)
  left_limit hT := (ofConjugateHeatFlowSupport_leftVarianceLimsup μ (sSup I)).trans_le (hlim hT)

/-- **The conditions of journal Definition 7.1 for the support pair, with the literal clause
(2b), as an equivalence.** For an `H`-concentrated flow, the support pair satisfies Definition 7.1
exactly when the terminal bounds hold if `sup I ∈ J`, and the left-limit variance of `μ` at
`sup I` is at most `V r²` if `sup I ∉ J`. -/
theorem compactnessBounds_ofConjugateHeatFlowSupport_iff_leftVarianceLimsup {J : Set ℝ}
    (hJ : J ⊆ I) {H V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ} (hF : F.IsHConcentrated H) :
    (ofConjugateHeatFlowSupport μ).CompactnessBounds J H V b r ↔
      (∀ hT : sSup I ∈ J,
        Compactness.HasVarianceMassBounds (μ.probability ⟨sSup I, hJ hT⟩) r V b) ∧
      (sSup I ∉ J → μ.leftVarianceLimsup (sSup I) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :=
  ⟨fun h => ⟨fun hT =>
      (hasVarianceMassBounds_ofConjugateHeatFlowSupport_iff μ _ r V b).mp (h.terminal hT),
    fun hT => (ofConjugateHeatFlowSupport_leftVarianceLimsup μ (sSup I)).symm.trans_le
      (h.left_limit hT)⟩,
    fun h => compactnessBounds_ofConjugateHeatFlowSupport_of_leftVarianceLimsup μ hJ hF h.1 h.2⟩

/-- **The conjugate heat kernel pair satisfies journal Definition 7.1 with `V = 0`.** For an
`H`-concentrated flow with a greatest time `T` and a point `x₀` of the terminal slice, the support
pair of `ν_{x₀;·}` satisfies Definition 7.1 with `V = 0` for every `J ⊆ I`, every scale `r ≥ 0`
and every `b ≤ 1` on `(0, 1]`. Its terminal slice is a single point
(`hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest`), so its class lies
in `F_I^{J,*}(H)` (Definition 5.2). -/
theorem compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    {T : ℝ} (hT : IsGreatest I T) (x₀ : F.Slice ⟨T, hT.1⟩) {J : Set ℝ} (hJ : J ⊆ I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    (ofConjugateHeatFlowSupport (F.conjugateHeatKernelOfGreatest hT x₀)).CompactnessBounds
      J H 0 b r := by
  have hsup : sSup I = T := hT.csSup_eq
  have hTI : sSup I ∈ I := hsup ▸ hT.1
  have hterm : (F.conjugateHeatKernelOfGreatest hT x₀).probability ⟨T, hT.1⟩ = diracProba x₀ :=
    F.conjugateHeatFlowOfTerminal_terminal ⟨T, hT.1⟩ (fun s => hT.2 s.2) (diracProba x₀)
  have hvar : (F.conjugateHeatKernelOfGreatest hT x₀).variance ⟨sSup I, hTI⟩ ≤
      ENNReal.ofReal 0 := by
    have hpt : (⟨sSup I, hTI⟩ : I) = ⟨T, hT.1⟩ := Subtype.ext hsup
    unfold ConjugateHeatFlow.variance
    rw [hpt, conjugateHeatKernelOfGreatest_probability_self, metricVariance_dirac_dirac,
      edist_self]
    simp
  refine compactnessBounds_ofConjugateHeatFlowSupport _ hJ hF (fun hTJ => ?_) (fun _ t ht => ?_)
  · have hpt : (⟨sSup I, hJ hTJ⟩ : I) = ⟨T, hT.1⟩ := Subtype.ext hsup
    rw [hpt, hterm]
    exact Compactness.hasVarianceMassBounds_diracProba x₀ hr hb 0
  · simpa using
      (F.conjugateHeatKernelOfGreatest hT x₀).variance_le_of_sSup_mem hF hTI le_rfl hvar t ht

/-- The terminal slice of the conjugate heat kernel pair is a single point. -/
theorem hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    {T : ℝ} (hT : IsGreatest I T) (x₀ : F.Slice ⟨T, hT.1⟩) :
    (ofConjugateHeatFlowSupport (F.conjugateHeatKernelOfGreatest hT x₀)).HasSingletonSlice T :=
  hasSingletonSlice_ofConjugateHeatFlowSupport _ ⟨T, hT.1⟩ x₀
    (F.conjugateHeatKernelOfGreatest_probability_self hT x₀)

/-- **The support pair and the plain pair agree when `μ` has full support.** The inclusions of the
support slices are isometric equivalences onto the original slices, and they assemble into an
almost-always isometry defined at every time of `I`. -/
noncomputable def ofConjugateHeatFlowSupportAEIsometry
    (hfull : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) :
    AEIsometry (ofConjugateHeatFlowSupport μ) (ofConjugateHeatFlow F μ hfull) where
  times := I
  subset_left := Subset.rfl
  subset_right := Subset.rfl
  null_left := by
    change volume (I \ I) = 0
    simp
  null_right := by
    change volume (I \ I) = 0
    simp
  iso :=
    { slice := fun t => ofConjugateHeatFlowSupportSliceIsometry μ ⟨t, t.2⟩ (hfull ⟨t, t.2⟩)
      map_kernel := fun s t hst x =>
        ofConjugateHeatFlowSupport_map_kernel μ ⟨s, s.2⟩ ⟨t, t.2⟩ hst x }
  map_probability t := ofConjugateHeatFlowSupport_map_probability μ ⟨t, t.2⟩

/-- When `μ` has full support, the support pair is equivalent to the plain pair while retaining
every time of `I`. -/
theorem isAEIsometricOn_ofConjugateHeatFlowSupport
    (hfull : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) :
    (ofConjugateHeatFlowSupport μ).IsAEIsometricOn (ofConjugateHeatFlow F μ hfull) I :=
  ⟨ofConjugateHeatFlowSupportAEIsometry μ hfull, Subset.rfl⟩

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPairSpace

/-- **When `μ` has full support, the support pair has the class of the plain pair**
`MetricFlowPair.ofConjugateHeatFlow`, in `𝔽_I^J` for every `J ⊆ I`. -/
theorem ofPair_ofConjugateHeatFlowSupport {I J : Set ℝ} {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow)
    (hfull : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) (hJ : J ⊆ I) :
    ofPair (MetricFlowPair.ofConjugateHeatFlowSupport μ) hJ =
      ofPair (MetricFlowPair.ofConjugateHeatFlow F μ hfull) hJ :=
  (ofPair_eq_iff _ _ _ _).mpr
    ((MetricFlowPair.isAEIsometricOn_ofConjugateHeatFlowSupport μ hfull).mono hJ)

/-- **Membership of the class of an `H`-concentrated pair in `𝔽_I^J(H, V, b, r)`** (journal
Definition 7.1). For an order-connected `I` bounded above, the class of an `H`-concentrated pair
fully defined on `J` lies in the class of Definition 7.1 exactly when the pair itself satisfies
its conditions: the conditions transfer along equivalences to `H`-concentrated pairs
(`MetricFlowPair.CompactnessBounds.of_concentrated_aeIsometry`). -/
theorem ofPair_mem_compactnessClass_iff {I J : Set ℝ} (hI : I.OrdConnected) (hbdd : BddAbove I)
    (P : MetricFlowPair.{u} I) (hP : P.IsFullyDefinedOn J) {H V : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hconc : P.flow.IsHConcentrated H) :
    ofPair P hP ∈ compactnessClass I J H V b r ↔ P.CompactnessBounds J H V b r := by
  refine ⟨fun ⟨Q, hQ, hQP⟩ => ?_, fun h => ⟨P, h, rfl⟩⟩
  obtain ⟨e, he⟩ := (ofPair_eq_iff Q P hQ.fully hP).mp hQP
  exact hQ.of_concentrated_aeIsometry hI hbdd e he hconc

end Bamler.MetricFlowPairSpace
