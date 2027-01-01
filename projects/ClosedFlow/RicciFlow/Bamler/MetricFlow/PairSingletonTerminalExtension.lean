/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminal
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry
import RicciFlow.Bamler.MetricFlow.ConjugateVarianceBoundary
import RicciFlow.Bamler.MetricFlow.IndexedConstructor
import RicciFlow.MeasureTheory.Measure.SupportMap

/-!
# Singleton terminal slices: variance limit and one-point extension

Journal Remark 5.9 (p. 1192), stated after Lemma 5.8, contains two claims, treated here as
separate contracts.

1. *Variance limit.* The printed claim is that for every class in `F^*_I` the restriction to
   `I \ {t_max}` satisfies `lim_{t ↗ t_max} Var(μ_t) = 0` (5.2). This holds for
   `H`-concentrated flows (`tendsto_variance_restrict_of_hasSingletonSlice`), with the exact
   bound `Var(μ_t) ≤ H (t_max - t)`. **It is false for general metric flow pairs**:
   `not_forall_tendsto_variance_restrict` exhibits an actual pair over `(-∞, 0]` with a
   singleton slice at `0` whose restriction has constant positive variance. Concentration is
   not part of journal Definitions 3.2, 5.1 or 5.2, so the printed implication needs the extra
   hypothesis.
2. *Converse one-point extension.* Every metric flow pair whose actual times precede a time `a`
   extends to a pair with a singleton slice at `a` (`exists_singletonExtension`), whose
   restriction to the old ambient time set is almost-always isometric to the original pair,
   preserving the distinguished probabilities. Condition (5.2) is **not needed** for this. It
   enters only for concentration: the extension is `H`-concentrated exactly when the original
   flow is and `Var(μ_t) ≤ H (a - t)` for all `t`, which follows from (5.2) when `a` is an
   actual left limit time (`exists_concentrated_singletonExtension`).

The extension is built by the existing injectively indexed flow constructor
`exists_of_indexed_restrictedGaussianLaw`. Lemma 5.8 then gives the conflation statement of the
remark (`fDistance_singletonExtension`).
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

noncomputable section

namespace Bamler.MetricFlowPair

open MetricFlow

variable {I : Set ℝ}

section VarianceLimit

/-- The distinguished probabilities before a singleton slice obey the concentration bound
`Var(μ_t) ≤ H (t₀ - t)` of the singleton point. -/
theorem variance_le_of_hasSingletonSlice (P : MetricFlowPair.{u} I) {H : ℝ≥0}
    (hH : P.flow.IsHConcentrated H) {t₀ : ℝ} (hP : P.HasSingletonSlice t₀) (t : P.times)
    (ht : (t : ℝ) ≤ t₀) :
    P.conjugate.variance t ≤ ENNReal.ofReal ((H : ℝ) * (t₀ - t)) := by
  have := hP.snd
  obtain ⟨x⟩ := P.nonempty_slice ⟨t₀, hP.fst⟩
  have hμ := P.conjugate.probability_eq_kernel_of_subsingleton ⟨t₀, hP.fst⟩ x t ht
  unfold ConjugateHeatFlow.variance
  rw [hμ]
  simpa using hH t ⟨t₀, hP.fst⟩ ht x x

/-- **Journal Remark 5.9, variance limit, with the needed concentration hypothesis.** For an
`H`-concentrated pair with a singleton slice at `t₀`, the restriction to `I \ {t₀}` satisfies
`lim_{t ↗ t₀} Var(μ_t) = 0` along its actual times. The limit is vacuous when `t₀` is not an
actual left limit time. -/
theorem tendsto_variance_restrict_of_hasSingletonSlice (P : MetricFlowPair.{u} I) {H : ℝ≥0}
    (hH : P.flow.IsHConcentrated H) {t₀ : ℝ} (hP : P.HasSingletonSlice t₀) :
    Tendsto (fun t : (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)).times =>
        (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)).conjugate.variance t)
      (comap Subtype.val (𝓝[<] t₀)) (𝓝 0) := by
  set l := comap (Subtype.val : (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)).times → ℝ)
    (𝓝[<] t₀)
  have htime : Tendsto (fun t : (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)).times => (t : ℝ))
      l (𝓝 t₀) := (tendsto_comap.mono_right nhdsWithin_le_nhds)
  have hb : Tendsto (fun t : (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)).times =>
      ENNReal.ofReal ((H : ℝ) * (t₀ - t))) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    simpa using ((tendsto_const_nhds (x := t₀)).sub htime).const_mul (H : ℝ)
  have hle : ∀ᶠ t in l, (P.restrict (sdiff_subset : I \ {t₀} ⊆ I)).conjugate.variance t ≤
      ENNReal.ofReal ((H : ℝ) * (t₀ - t)) := by
    filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with t ht
    exact P.variance_le_of_hasSingletonSlice hH hP ⟨t, t.2.2⟩ (le_of_lt ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) hle

end VarianceLimit

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair.SingletonExtension

open MetricFlow

variable {I₀ : Set ℝ} (Q : MetricFlowPair.{u} I₀) (a : ℝ)

/-- The time of an index: `a` for the new terminal slice, the original time otherwise. -/
def time : Option Q.times → ℝ
  | none => a
  | some t => t

/-- Distinct indices have distinct times when every original time precedes `a`. -/
theorem time_injective (hlt : ∀ t ∈ Q.times, t < a) : Function.Injective (time Q a)
  | none, none, _ => rfl
  | none, some t, h => absurd h (ne_of_gt (hlt t t.2))
  | some s, none, h => absurd h (ne_of_lt (hlt s s.2))
  | some _, some _, h => congrArg some (Subtype.ext h)

/-- The new time set is the old one with `a` added. -/
theorem range_time : range (time Q a) = insert a Q.times := by
  ext t
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | none => exact Or.inl rfl
    | some s => exact Or.inr s.2
  · rintro (rfl | ht)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨t, ht⟩, rfl⟩

/-- The slices: a point at the new time, the original slices otherwise. -/
def Slice : Option Q.times → Type u
  | none => PUnit
  | some t => Q.flow.Slice t

/-- The slice metrics. -/
instance instMetricSpace : ∀ k, MetricSpace (Slice Q k)
  | none => inferInstanceAs (MetricSpace PUnit)
  | some t => inferInstanceAs (MetricSpace (Q.flow.Slice t))

/-- The slices are complete. -/
instance instCompleteSpace : ∀ k, CompleteSpace (Slice Q k)
  | none => inferInstanceAs (CompleteSpace PUnit)
  | some t => inferInstanceAs (CompleteSpace (Q.flow.Slice t))

/-- The slices are separable. -/
instance instSeparableSpace : ∀ k, SeparableSpace (Slice Q k)
  | none => inferInstanceAs (SeparableSpace PUnit)
  | some t => inferInstanceAs (SeparableSpace (Q.flow.Slice t))

/-- The slice measurable structures. -/
instance instMeasurableSpace : ∀ k, MeasurableSpace (Slice Q k)
  | none => inferInstanceAs (MeasurableSpace PUnit)
  | some t => inferInstanceAs (MeasurableSpace (Q.flow.Slice t))

/-- The slice measurable structures are Borel. -/
instance instBorelSpace : ∀ k, BorelSpace (Slice Q k)
  | none => inferInstanceAs (BorelSpace PUnit)
  | some t => inferInstanceAs (BorelSpace (Q.flow.Slice t))

/-- The new slice is a single point. -/
instance instSubsingletonNone : Subsingleton (Slice Q none) :=
  inferInstanceAs (Subsingleton PUnit)

variable {Q a}

/-- The kernels: the original kernels between original times, and the original distinguished
probability `μ_s` from the new point to every original time `s`. -/
def kernel (hlt : ∀ t ∈ Q.times, t < a) :
    ∀ s t, time Q a s ≤ time Q a t → Kernel (Slice Q t) (Slice Q s)
  | none, none, _ => Kernel.id
  | none, some t, h => False.elim (not_le_of_gt (hlt t t.2) h)
  | some s, none, _ => Kernel.const _ (Q.conjugate.probability s : Measure (Q.flow.Slice s))
  | some s, some t, h => Q.flow.kernel s t h

/-- Every row is a probability measure. -/
instance instIsMarkovKernel (hlt : ∀ t ∈ Q.times, t < a) :
    ∀ s t h, IsMarkovKernel (kernel hlt s t h)
  | none, none, _ => inferInstanceAs (IsMarkovKernel Kernel.id)
  | none, some t, h => False.elim (not_le_of_gt (hlt t t.2) h)
  | some s, none, _ => inferInstanceAs (IsMarkovKernel (Kernel.const _
      (Q.conjugate.probability s : Measure (Q.flow.Slice s))))
  | some s, some t, h => Q.flow.markov s t h

/-- Equal-time kernels are identities. -/
theorem kernel_refl (hlt : ∀ t ∈ Q.times, t < a) : ∀ t, kernel hlt t t le_rfl = Kernel.id
  | none => rfl
  | some t => Q.flow.kernel_refl t

/-- The kernels reproduce; through the new point this is the reproduction law of `μ`. -/
theorem kernel_comp (hlt : ∀ t ∈ Q.times, t < a) :
    ∀ r s t (hrs : time Q a r ≤ time Q a s) (hst : time Q a s ≤ time Q a t),
      kernel hlt r s hrs ∘ₖ kernel hlt s t hst = kernel hlt r t (hrs.trans hst)
  | none, none, none, _, _ => Kernel.id_comp _
  | none, none, some T, _, hst => False.elim (not_le_of_gt (hlt T T.2) hst)
  | none, some S, _, hrs, _ => False.elim (not_le_of_gt (hlt S S.2) hrs)
  | some _, none, none, _, _ => Kernel.comp_id _
  | some _, none, some T, _, hst => False.elim (not_le_of_gt (hlt T T.2) hst)
  | some R, some S, none, hrs, _ => by
    ext1 x
    change (Kernel.const _ (Q.conjugate.probability S : Measure (Q.flow.Slice S)) x).bind
      (Q.flow.kernel R S hrs) = (Q.conjugate.probability R : Measure (Q.flow.Slice R))
    rw [Kernel.const_apply]
    exact (Q.conjugate.reproduction R S hrs).symm
  | some R, some S, some T, hrs, hst => Q.flow.kernel_comp R S T hrs hst

/-- The restricted Gaussian law; into the new point every heat flow is constant. -/
theorem kernel_restrictedGaussianLaw (hlt : ∀ t ∈ Q.times, t < a) :
    ∀ s t (hst : time Q a s < time Q a t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : Slice Q s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : Slice Q t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time Q a t - time Q a s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel hlt s t hst.le x) = gaussianProfile (g x)
  | none, none, hst => False.elim (lt_irrefl a hst)
  | none, some T, hst => False.elim (lt_asymm hst (hlt T T.2))
  | some S, none, _ => fun _ _ f hf => by
    let v : Ioo (0 : ℝ) 1 := ⟨∫ y, gaussianProfile (f y) ∂(Q.conjugate.probability S :
      Measure (Q.flow.Slice S)), integral_gaussianProfile_mem_Ioo _ hf.continuous.measurable⟩
    refine ⟨fun _ => gaussianQuantile v, (LipschitzWith.const _).weaken zero_le, fun x => ?_⟩
    change (∫ y, gaussianProfile (f y) ∂Kernel.const _ (Q.conjugate.probability S :
      Measure (Q.flow.Slice S)) x) = _
    rw [Kernel.const_apply, gaussianProfile_gaussianQuantile]
  | some S, some T, hst => Q.flow.restrictedGaussianLaw S T hst

end Bamler.MetricFlowPair.SingletonExtension

namespace Bamler.MetricFlowPair

open MetricFlow SingletonExtension

variable {I I₀ : Set ℝ}

/-- A point mass on a single-point space has full support. -/
private theorem support_dirac_of_subsingleton {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Subsingleton X] (x : X) : (Measure.dirac x).support = univ := by
  refine eq_univ_of_forall fun y => ?_
  rw [Subsingleton.elim y x, Measure.mem_support_iff_forall]
  intro U hU
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
  exact zero_lt_one

/-- **Journal Remark 5.9, converse (one-point extension), without condition (5.2).** A metric
flow pair `Q` over `I₀` whose actual times all precede `a` extends to a pair `P` over any `I`
with `I₀ ⊆ I ⊆ I₀ ∪ {a}` and `a ∈ I`: the actual times of `P` are those of `Q` and `a`, the
slice at `a` is a single point, and the restriction of `P` to `I₀` is almost-always isometric
to `Q` on the times of `Q`, preserving every kernel and distinguished probability. `P` is
`H`-concentrated exactly when `Q` is and `Var(μ_t) ≤ H (a - t)` for every actual time `t`. -/
theorem exists_singletonExtension (Q : MetricFlowPair.{u} I₀) (a : ℝ)
    (hlt : ∀ t ∈ Q.times, t < a) (hI₀ : I₀ ⊆ I) (hI : I ⊆ insert a I₀) (ha : a ∈ I) :
    ∃ P : MetricFlowPair.{u} I, P.times = insert a Q.times ∧ P.HasSingletonSlice a ∧
      (∃ φ : AEIsometry Q (P.restrict hI₀), φ.times = Q.times) ∧
      (∀ (t : ℝ) (ht : t ∈ Q.times) (htP : t ∈ P.times),
        P.conjugate.variance ⟨t, htP⟩ = Q.conjugate.variance ⟨t, ht⟩) ∧
      ∀ H : ℝ≥0, P.flow.IsHConcentrated H ↔ Q.flow.IsHConcentrated H ∧
        ∀ t : Q.times, Q.conjugate.variance t ≤ ENNReal.ofReal ((H : ℝ) * (a - t)) := by
  obtain ⟨G, i, hmap, hconc⟩ := exists_of_indexed_restrictedGaussianLaw (time Q a)
    (time_injective Q a hlt) (Slice Q) (kernel hlt) (kernel_refl hlt) (kernel_comp hlt)
    (kernel_restrictedGaussianLaw hlt)
  let T : range (time Q a) := ⟨a, none, rfl⟩
  have hT : ∀ s : range (time Q a), s ≤ T := by
    rintro ⟨_, k, rfl⟩
    cases k with
    | none => exact le_rfl
    | some t => exact (hlt t t.2).le
  have hsubT : Subsingleton (G.Slice T) := (i none).symm.injective.subsingleton
  let μ : G.ConjugateHeatFlow := conjugateHeatFlowOfTerminal G T hT
    (Measure.dirac (i none PUnit.unit)).toProbabilityMeasure
  have hμ (t : Q.times) : (μ.probability ⟨t, some t, rfl⟩ : Measure (G.Slice ⟨t, some t, rfl⟩)) =
      (Q.conjugate.probability t : Measure (Q.flow.Slice t)).map (i (some t)) := by
    change G.kernel _ T _ ∘ₘ Measure.dirac (i none PUnit.unit) = _
    exact (Measure.dirac_bind (Kernel.measurable _) _).trans
      (hmap (some t) none (hlt t t.2).le PUnit.unit).symm
  have hμT : μ.probability T = (Measure.dirac (i none PUnit.unit)).toProbabilityMeasure :=
    conjugateHeatFlowOfTerminal_terminal G T hT _
  let P : MetricFlowPair.{u} I :=
    { times := range (time Q a)
      subset := by
        rintro _ ⟨k, rfl⟩
        cases k with
        | none => exact ha
        | some t => exact hI₀ (Q.subset t.2)
      null_compl := by
        refine measure_mono_null (fun t ht => ?_) Q.null_compl
        have hta : t ≠ a := fun h => ht.2 ⟨none, h.symm⟩
        exact ⟨(hI ht.1).resolve_left hta, fun hQ => ht.2 ⟨some ⟨t, hQ⟩, rfl⟩⟩
      flow := G
      conjugate := μ
      fullSupport := by
        rintro ⟨_, k, rfl⟩
        cases k with
        | none =>
          change (μ.probability T : Measure (G.Slice T)).support = univ
          rw [hμT]
          exact support_dirac_of_subsingleton _
        | some t =>
          change (μ.probability ⟨t, some t, rfl⟩ : Measure (G.Slice ⟨t, some t, rfl⟩)).support =
            univ
          rw [hμ]
          refine eq_univ_of_forall fun y => ?_
          obtain ⟨x, rfl⟩ := (i (some t)).surjective y
          have hx : x ∈ (Q.conjugate.probability t : Measure (Q.flow.Slice t)).support := by
            rw [Q.fullSupport]
            exact mem_univ x
          exact Measure.mem_support_map_of_continuous _ (i (some t)).continuous hx }
  let φ : AEIsometry Q (P.restrict hI₀) :=
    { times := Q.times
      subset_left := subset_rfl
      subset_right := fun t ht => ⟨Q.subset ht, some ⟨t, ht⟩, rfl⟩
      null_left := by simp
      null_right := by
        refine measure_mono_null (fun t ht => ?_) (measure_singleton a)
        obtain ⟨_, k, hk⟩ := ht.1
        cases k with
        | none => exact hk.symm
        | some s => exact absurd (hk ▸ s.2) ht.2
      iso :=
        { slice := fun t => i (some ⟨t, t.2⟩)
          map_kernel := fun s t hst x => hmap (some ⟨s, s.2⟩) (some ⟨t, t.2⟩) hst x }
      map_probability := fun t => (hμ ⟨t, t.2⟩).symm }
  have hvar (t : ℝ) (ht : t ∈ Q.times) (htP : t ∈ P.times) :
      P.conjugate.variance ⟨t, htP⟩ = Q.conjugate.variance ⟨t, ht⟩ := by
    have hμ' : (μ.probability ⟨t, some ⟨t, ht⟩, rfl⟩ : Measure (G.Slice ⟨t, some ⟨t, ht⟩, rfl⟩)) =
        ((Q.conjugate.probability ⟨t, ht⟩).toMeasure : Measure (Slice Q (some ⟨t, ht⟩))).map
          (i (some ⟨t, ht⟩)) := hμ ⟨t, ht⟩
    change metricVariance (μ.probability ⟨t, some ⟨t, ht⟩, rfl⟩ :
      Measure (G.Slice ⟨t, some ⟨t, ht⟩, rfl⟩)) (μ.probability ⟨t, some ⟨t, ht⟩, rfl⟩ :
        Measure (G.Slice ⟨t, some ⟨t, ht⟩, rfl⟩)) =
      metricVariance
        ((Q.conjugate.probability ⟨t, ht⟩).toMeasure : Measure (Slice Q (some ⟨t, ht⟩)))
        ((Q.conjugate.probability ⟨t, ht⟩).toMeasure : Measure (Slice Q (some ⟨t, ht⟩)))
    rw [hμ']
    have hSF : SFinite (Q.conjugate.probability ⟨t, ht⟩ : Measure (Q.flow.Slice ⟨t, ht⟩)) :=
      inferInstance
    exact @metricVariance_map_isometry _ _ _ _ (instBorelSpace Q (some ⟨t, ht⟩)) _ _ _ _ _ _ hSF _
      (i (some ⟨t, ht⟩)).isometry
  refine ⟨P, range_time Q a, ⟨⟨none, rfl⟩, hsubT⟩, ⟨φ, rfl⟩, hvar, fun H => ?_⟩
  rw [hconc H]
  constructor
  · intro h
    refine ⟨fun s t hst x y => h (some s) (some t) hst x y, fun t => ?_⟩
    have h' := h (some t) none (hlt t t.2).le PUnit.unit PUnit.unit
    change metricVariance (Kernel.const PUnit.{u + 1} (Q.conjugate.probability t :
        Measure (Q.flow.Slice t)) PUnit.unit) (Kernel.const PUnit.{u + 1}
        (Q.conjugate.probability t : Measure (Q.flow.Slice t)) PUnit.unit) ≤
          edist PUnit.unit.{u + 1} PUnit.unit ^ 2 + ENNReal.ofReal ((H : ℝ) * (a - t)) at h'
    rw [Kernel.const_apply, edist_self, zero_pow two_ne_zero, zero_add] at h'
    exact h'
  · rintro ⟨hQ, hv⟩ s t hst x y
    cases s with
    | none =>
      cases t with
      | none =>
        change metricVariance (Measure.dirac x) (Measure.dirac y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (a - a))
        simp
      | some T => exact False.elim (not_le_of_gt (hlt T T.2) hst)
    | some S =>
      cases t with
      | none =>
        change metricVariance (Kernel.const _ (Q.conjugate.probability S :
            Measure (Q.flow.Slice S)) x) (Kernel.const _ (Q.conjugate.probability S :
            Measure (Q.flow.Slice S)) y) ≤ edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (a - S))
        rw [Kernel.const_apply, Kernel.const_apply]
        exact (hv S).trans le_add_self
      | some T => exact hQ S T hst x y

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair

open MetricFlow

variable {I I₀ : Set ℝ}

/-- Remark 5.9 converse with condition (5.2): if `Q` is `H`-concentrated, `a` is an actual left
limit time of `Q`, and `lim_{t ↗ a} Var(μ_t) = 0`, then the one-point extension is also
`H`-concentrated. -/
theorem exists_concentrated_singletonExtension (Q : MetricFlowPair.{u} I₀) (a : ℝ)
    (hlt : ∀ t ∈ Q.times, t < a) (hI₀ : I₀ ⊆ I) (hI : I ⊆ insert a I₀) (ha : a ∈ I)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    [NeBot (comap (Subtype.val : Q.times → ℝ) (𝓝[<] a))]
    (hlim : Tendsto (fun t : Q.times => Q.conjugate.variance t)
      (comap Subtype.val (𝓝[<] a)) (𝓝 0)) :
    ∃ P : MetricFlowPair.{u} I, P.times = insert a Q.times ∧ P.HasSingletonSlice a ∧
      (∃ φ : AEIsometry Q (P.restrict hI₀), φ.times = Q.times) ∧ P.flow.IsHConcentrated H := by
  obtain ⟨P, hP, hs, hφ, -, hc⟩ := exists_singletonExtension Q a hlt hI₀ hI ha
  refine ⟨P, hP, hs, hφ, (hc H).mpr ⟨hH, fun t => ?_⟩⟩
  have hls : Q.conjugate.leftVarianceLimsup a ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero]
    exact hlim.limsup_eq.le
  simpa using Q.conjugate.variance_le_of_left_limsup hH le_rfl hls t (hlt t t.2)

/-- **Remark 5.9, conflation.** If `P₁, P₂` over `I` have singleton slices at `a` and their
restrictions to `I \ {a}` are almost-always isometric to `Q₁, Q₂` (as for the one-point
extensions), then `d_F^{a}(P₁, P₂) = d_F(P₁, P₂) = d_F(Q₁, Q₂)`. -/
theorem fDistance_of_singletonExtension {a : ℝ} {Q₁ Q₂ : MetricFlowPair.{u} (I \ {a})}
    {P₁ P₂ : MetricFlowPair.{u} I} (h₁ : P₁.HasSingletonSlice a) (h₂ : P₂.HasSingletonSlice a)
    (φ₁ : AEIsometry Q₁ (P₁.restrict (sdiff_subset : I \ {a} ⊆ I)))
    (φ₂ : AEIsometry Q₂ (P₂.restrict (sdiff_subset : I \ {a} ⊆ I))) :
    fDistance P₁ P₂ {a} = fDistance Q₁ Q₂ ∅ ∧ fDistance P₁ P₂ ∅ = fDistance Q₁ Q₂ ∅ := by
  have h : fDistance P₁ P₂ {a} = fDistance Q₁ Q₂ ∅ := by
    rw [fDistance_singleton_eq_restrict P₁ P₂ h₁ h₂,
      ← φ₁.fDistance_eq_left (empty_subset _), ← φ₂.fDistance_eq_right (empty_subset _)]
  exact ⟨h, (fDistance_singleton_of_hasSingletonSlice P₁ P₂ h₁ h₂).symm.trans h⟩

/-- Remark 5.9: any two metric flow pairs over `I \ {a}` whose actual times precede `a ∈ I` have
one-point extensions over `I` with singleton slices at `a`, and the F-distance of the
extensions, retaining `a` or not, is the F-distance of the original pairs. -/
theorem exists_singletonExtensions_fDistance {a : ℝ} (ha : a ∈ I)
    (Q₁ Q₂ : MetricFlowPair.{u} (I \ {a}))
    (hlt₁ : ∀ t ∈ Q₁.times, t < a) (hlt₂ : ∀ t ∈ Q₂.times, t < a) :
    ∃ P₁ P₂ : MetricFlowPair.{u} I, P₁.HasSingletonSlice a ∧ P₂.HasSingletonSlice a ∧
      fDistance P₁ P₂ {a} = fDistance Q₁ Q₂ ∅ ∧ fDistance P₁ P₂ ∅ = fDistance Q₁ Q₂ ∅ := by
  have hI : I ⊆ insert a (I \ {a}) := fun t ht => by
    by_cases h : t = a
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  obtain ⟨P₁, -, h₁, ⟨φ₁, -⟩, -, -⟩ := exists_singletonExtension Q₁ a hlt₁ sdiff_subset hI ha
  obtain ⟨P₂, -, h₂, ⟨φ₂, -⟩, -, -⟩ := exists_singletonExtension Q₂ a hlt₂ sdiff_subset hI ha
  exact ⟨P₁, P₂, h₁, h₂, fDistance_of_singletonExtension h₁ h₂ φ₁ φ₂⟩

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow

/-- Identity at equal times and the constant kernel with value `μ` at distinct times. -/
def mixingKernel (I : Set ℝ) (X : Type u) [MeasurableSpace X] (μ : Measure X) (s t : I) :
    Kernel X X :=
  if s = t then Kernel.id else Kernel.const X μ

/-- Every row of the mixing kernel is a probability measure. -/
instance mixingKernel_isMarkov {I : Set ℝ} (X : Type u) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (s t : I) : IsMarkovKernel (mixingKernel I X μ s t) := by
  unfold mixingKernel
  split <;> infer_instance

/-- A complete separable slice with instantaneous full mixing to a probability `μ` at every
strictly earlier time. The Gaussian law holds because every strict-past heat flow is
constant. -/
def instantMixing (I : Set ℝ) (X : Type u) [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MetricFlow.{u} I where
  Slice _ := X
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t _ := mixingKernel I X μ s t
  markov _ _ _ := inferInstance
  kernel_refl t := by simp [mixingKernel]
  kernel_comp r s t hrs hst := by
    by_cases hrs' : r = s
    · subst s
      simp [mixingKernel]
    · by_cases hst' : s = t
      · subst t
        simp [mixingKernel]
      · have hrt : r ≠ t := by
          intro heq
          subst t
          exact hrs' (le_antisymm hrs hst)
        simp [mixingKernel, hrs', hst', hrt]
  gaussian_regularization s t hst _ u _ _ _ := by
    left
    refine ⟨∫ y, u y ∂μ, fun x => ?_⟩
    simp [mixingKernel, ne_of_lt hst]

/-- The constant probability `μ` is a conjugate heat flow of the instant mixing flow. -/
def instantMixingConjugate (I : Set ℝ) (X : Type u) [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : (instantMixing I X μ).ConjugateHeatFlow where
  probability _ := ⟨μ, ‹IsProbabilityMeasure μ›⟩
  reproduction s t _ := by
    change μ = mixingKernel I X μ s t ∘ₘ μ
    unfold mixingKernel
    split
    · exact Measure.id_comp.symm
    · rw [Measure.const_comp, measure_univ, one_smul]

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair

open MetricFlow

/-- The two-point space `{0, 1} ⊆ ℝ`. -/
private abbrev TwoPoint : Type := ↥({0, 1} : Set ℝ)

/-- The uniform probability on the two points. -/
private def twoPointMeasure : Measure TwoPoint :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac ⟨0, Or.inl rfl⟩ + Measure.dirac ⟨1, Or.inr rfl⟩)

private instance : IsProbabilityMeasure twoPointMeasure :=
  ⟨by simp [twoPointMeasure, ENNReal.inv_two_add_inv_two]⟩

private instance : CompleteSpace TwoPoint := (Set.toFinite _).isClosed.completeSpace_coe

/-- The two-point probability has positive variance. -/
private theorem metricVariance_twoPointMeasure_ne_zero :
    metricVariance twoPointMeasure twoPointMeasure ≠ 0 := by
  have h01 : edist (⟨0, Or.inl rfl⟩ : TwoPoint) ⟨1, Or.inr rfl⟩ = 1 := by
    simp [edist_dist, Subtype.dist_eq]
  have h10 : edist (⟨1, Or.inr rfl⟩ : TwoPoint) ⟨0, Or.inl rfl⟩ = 1 := by
    rw [edist_comm, h01]
  simp [metricVariance, twoPointMeasure, lintegral_smul_measure, lintegral_add_measure, h01, h10]

/-- The two-point probability has full support. -/
private theorem support_twoPointMeasure : twoPointMeasure.support = univ := by
  refine eq_univ_of_forall fun y => ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hy := mem_of_mem_nhds hU
  simp only [twoPointMeasure, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  refine ENNReal.mul_pos (by simp) ?_
  rcases y.2 with h | h
  · obtain rfl : y = ⟨0, Or.inl rfl⟩ := Subtype.ext h
    simp [Measure.dirac_apply_of_mem hy]
  · obtain rfl : y = ⟨1, Or.inr rfl⟩ := Subtype.ext h
    simp [Measure.dirac_apply_of_mem hy]

/-- **Journal Remark 5.9, variance limit: counterexample without concentration.** There is an
actual metric flow pair over `(-∞, 0]` with a singleton slice at `t_max = 0`, a non-Dirac past
(constant two-point distinguished probabilities of positive variance), not `H`-concentrated for
any `H`, whose restriction to `(-∞, 0)` violates `lim_{t ↗ 0} Var(μ_t) = 0`. Lemma 5.8 applies
to it: against any pair with a singleton slice at `0`, `d_F^{0} = d_F` of the restrictions. -/
theorem exists_hasSingletonSlice_not_tendsto_variance :
    ∃ P : MetricFlowPair.{0} (Iic (0 : ℝ)), P.HasSingletonSlice 0 ∧
      (∀ t : P.times, (t : ℝ) < 0 → P.conjugate.variance t ≠ 0) ∧
      (∀ H : ℝ≥0, ¬ P.flow.IsHConcentrated H) ∧
      ¬ Tendsto (fun t : (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).times =>
          (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).conjugate.variance t)
        (comap Subtype.val (𝓝[<] 0)) (𝓝 0) ∧
      ∀ R : MetricFlowPair.{0} (Iic (0 : ℝ)), R.HasSingletonSlice 0 →
        fDistance P R {0} =
          fDistance (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0))
            (R.restrict sdiff_subset) ∅ := by
  let Q : MetricFlowPair.{0} (Iio (0 : ℝ)) :=
    ofConjugateHeatFlow (instantMixing (Iio 0) TwoPoint twoPointMeasure)
      (instantMixingConjugate (Iio 0) TwoPoint twoPointMeasure)
      (fun _ => support_twoPointMeasure)
  have hlt : ∀ t ∈ Q.times, t < 0 := fun _ ht => ht
  have hI : Iic (0 : ℝ) ⊆ insert 0 (Iio 0) := fun t ht => by
    rcases eq_or_lt_of_le (show t ≤ 0 from ht) with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨P, hP, hs, -, hvarP, -⟩ :=
    exists_singletonExtension Q 0 hlt Iio_subset_Iic_self hI (mem_Iic.mpr le_rfl)
  -- the actual variance of `P` at every negative time is the two-point variance
  have hvar : ∀ t : P.times, (t : ℝ) < 0 →
      P.conjugate.variance t = metricVariance twoPointMeasure twoPointMeasure := by
    intro t ht
    exact hvarP t ht t.2
  have hne : ∀ t : P.times, (t : ℝ) < 0 → P.conjugate.variance t ≠ 0 := fun t ht => by
    rw [hvar t ht]
    exact metricVariance_twoPointMeasure_ne_zero
  have hnot : ¬ Tendsto (fun t : (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).times =>
      (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).conjugate.variance t)
      (comap Subtype.val (𝓝[<] 0)) (𝓝 0) := by
    intro h
    have hbot : NeBot (comap (Subtype.val :
        (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).times → ℝ) (𝓝[<] 0)) := by
      rw [comap_neBot_iff]
      intro s hs'
      obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs'
      have hl0 : l < 0 := hl
      have hmem : l / 2 ∈ (Iic (0 : ℝ) \ {0}) ∩ P.times := by
        refine ⟨⟨show l / 2 ≤ 0 by linarith, show l / 2 ≠ 0 by linarith⟩, ?_⟩
        rw [hP]
        exact Or.inr (show l / 2 < 0 by linarith)
      exact ⟨⟨l / 2, hmem⟩, hls (show l / 2 ∈ Ioo l 0 from ⟨by linarith, by linarith⟩)⟩
    have hconst : (fun t : (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).times =>
        (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).conjugate.variance t) =
          fun _ => metricVariance twoPointMeasure twoPointMeasure := by
      funext t
      exact hvar ⟨t, t.2.2⟩ (lt_of_le_of_ne t.2.1.1 t.2.1.2)
    rw [hconst, tendsto_const_nhds_iff] at h
    exact metricVariance_twoPointMeasure_ne_zero h
  refine ⟨P, hs, hne, fun H hH => hnot (tendsto_variance_restrict_of_hasSingletonSlice P hH hs),
    hnot, fun R hR => fDistance_singleton_eq_restrict P R hs hR⟩

/-- **Journal Remark 5.9: the printed variance-limit implication is false in general.** Not
every metric flow pair representing a class in `F^*_{(-∞, 0]}` has (5.2) on its restriction
to `(-∞, 0)`; the hypothesis of `H`-concentration in
`tendsto_variance_restrict_of_hasSingletonSlice` cannot be dropped. -/
theorem not_forall_tendsto_variance_restrict :
    ¬ ∀ P : MetricFlowPair.{0} (Iic (0 : ℝ)), P.HasSingletonSlice 0 →
      Tendsto (fun t : (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).times =>
          (P.restrict (sdiff_subset : Iic (0 : ℝ) \ {0} ⊆ Iic 0)).conjugate.variance t)
        (comap Subtype.val (𝓝[<] 0)) (𝓝 0) := by
  intro h
  obtain ⟨P, hs, -, -, hnot, -⟩ := exists_hasSingletonSlice_not_tendsto_variance
  exact hnot (h P hs)

end Bamler.MetricFlowPair
