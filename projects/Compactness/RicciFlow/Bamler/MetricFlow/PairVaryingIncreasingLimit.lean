/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairTimewiseLimitFixed
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.ComparisonPairIsometry
import RicciFlow.Bamler.MetricFlow.ComparisonEnlargeAmbientTime
import RicciFlow.Bamler.MetricFlow.ConjugateCofinalExtension
import RicciFlow.Bamler.MetricFlow.IndexedConstructor
import RicciFlow.Bamler.MetricFlow.PairControlledIsometry
import RicciFlow.Bamler.MetricFlow.PairWindowBounds
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding
/-! # Journal Theorem 7.7 over varying intervals: bounded limit interval with common top

Journal Theorem 7.7 (Inventiones 2023, p. 1225; standing assumptions p. 1224; arXiv label
`Thm_compactness_CF_conv_timewise`, l. 4252, standing assumptions l. 4227-4234). The original
pairs `(X^i, μ^i)` are fully defined over intervals `I^i` with `sup I^i ≤ t_max = sup I^∞ < ∞`,
and `I^i → I^∞` by pointwise eventual membership. They represent classes in
`F^{t_max}_{I^i}(H, V, b, r)` if `t_max ∈ I^∞`, and in the printed `F_{I^i}(H)` otherwise.

Source reconciliation (printed `F_{I^i}(H)`). Both editions print `F_{I^i}(H)` in the case
`t_max ∉ I^∞`, while the conclusion class `F_{I^∞}(H, V, b, r)` carries `V`. It is read here as
`F^∅_{I^i}(H, V, b, r) = F_{I^i}(H, V, r)`: `H`-concentration plus Definition 7.1 (2b),
`limsup_{t ↗ sup I^i} Var(μ^i_t) ≤ V r²`, with `b` omitted as Definition 7.1 permits in case
(2b). It is neither concentration alone nor an added terminal bound. The pointed reading
`F^*_{I^i}(H)` is exactly the special case `V = 0`. Both cases of the class split are written
with ONE formula: `(P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r`.

This module proves the case of a BOUNDED limit interval whose top is common to the original
intervals (`exists_timewise_limit_of_varying_intervals_of_bddBelow_of_common_top`). The common
top is automatic when `t_max ∈ I^∞`; when `t_max ∉ I^∞` it asks that `sup I^i = t_max` for
infinitely many `i` (one first passes to those indices; only the inclusion half of the
pointwise eventual membership is used along the way). The construction uses ACTUAL objects
throughout:

* each ORIGINAL pair, restricted to `I^∞ ∩ I^i`, is extended by an actual metric flow with
  one-point slices at the missing limit times, all of which lie below every original time
  (`exists_extend_by_point_past`, `exists_extend_pair_by_point_past`). The extended pairs lie in
  the fixed class over `I^∞` (`compactnessBounds_of_extend`);
* the fixed-interval core `exists_timewise_limit_of_full_bounds` gives ONE subsequence, ONE
  actual limit pair over `I^∞` and ONE correspondence of the extended flows;
* every binary piece of that correspondence is transported to the ORIGINAL flows by the actual
  pair isometries (`exists_transfer_correspondence`), and the transported pieces are star glued
  into ONE correspondence of the original flows and the limit
  (`exists_star_correspondence_of_varying`). The missing measure `|I^∞ \ I^i| → 0` enters
  only as an exceptional set.

No separately chosen local limits are glued. The case `t_max ∉ I^∞` with `sup I^i < t_max`
for all large `i`, and the unbounded past, are NOT treated here: neither reduces to one fixed
ambient interval, since a forward extension would break `H`-concentration (unless `V = 0`)
and an unbounded past has infinite measure.

Windowed foundations for the general route (W-1a), with comparisons only on windows:
`exists_limit_flow_of_eventual_probability_limits_of_local` (main's engine
`exists_limit_flow_of_eventual_probability_limits` with pairwise Cauchy control required only
in a time restriction containing the two times), its wrapper
`exists_limit_flow_of_local_cauchy_at_eventually_embedded_times`,
`AdmissibleComparison.toSubRestriction`, and
`exists_conull_limit_flow_of_windowed_summable_comparisons` (the windowed form of
`exists_conull_limit_flow_of_increasing_summable_comparisons`). Within-correspondence
convergence on windows (W-1b) and the full windowed engine (W-1) are proved in
`RicciFlow.Bamler.MetricFlow.CorrespondenceWindowedLimit`, not here.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v

namespace Bamler.MetricFlow.PointPastExtension
variable {I J : Set ℝ} (F : MetricFlow.{u} I)

private def time : I ⊕ ↥(J \ I) → ℝ
  | .inl t => t
  | .inr t => t

private theorem time_injective : Function.Injective (time (I := I) (J := J)) := by
  intro s t h
  cases s with
  | inl s =>
    cases t with
    | inl t => exact congrArg Sum.inl (Subtype.ext h)
    | inr t =>
      change (s : ℝ) = (t : ℝ) at h
      exact False.elim (t.property.2 (h ▸ s.property))
  | inr s =>
    cases t with
    | inl t =>
      change (s : ℝ) = (t : ℝ) at h
      exact False.elim (s.property.2 (h.symm ▸ t.property))
    | inr t => exact congrArg Sum.inr (Subtype.ext h)

private theorem range_time (hIJ : I ⊆ J) : Set.range (time (I := I) (J := J)) = J := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    cases s with
    | inl s => exact hIJ s.property
    | inr s => exact s.property.1
  · intro ht
    by_cases h : t ∈ I
    · exact ⟨.inl ⟨t, h⟩, rfl⟩
    · exact ⟨.inr ⟨t, ht, h⟩, rfl⟩

private def Slice : I ⊕ ↥(J \ I) → Type u
  | .inl t => F.Slice t
  | .inr _ => PUnit.{u + 1}

private instance : ∀ t, MetricSpace (Slice (J := J) F t)
  | .inl t => inferInstanceAs (MetricSpace (F.Slice t))
  | .inr _ => inferInstanceAs (MetricSpace PUnit.{u + 1})

private instance : ∀ t, CompleteSpace (Slice (J := J) F t)
  | .inl t => inferInstanceAs (CompleteSpace (F.Slice t))
  | .inr _ => inferInstanceAs (CompleteSpace PUnit.{u + 1})

private instance : ∀ t, SeparableSpace (Slice (J := J) F t)
  | .inl t => inferInstanceAs (SeparableSpace (F.Slice t))
  | .inr _ => inferInstanceAs (SeparableSpace PUnit.{u + 1})

private instance : ∀ t, MeasurableSpace (Slice (J := J) F t)
  | .inl t => inferInstanceAs (MeasurableSpace (F.Slice t))
  | .inr _ => inferInstanceAs (MeasurableSpace PUnit.{u + 1})

private instance : ∀ t, BorelSpace (Slice (J := J) F t)
  | .inl t => inferInstanceAs (BorelSpace (F.Slice t))
  | .inr _ => inferInstanceAs (BorelSpace PUnit.{u + 1})

private noncomputable def kernel :
    ∀ s t : I ⊕ ↥(J \ I), time s ≤ time t → Kernel (Slice F t) (Slice F s)
  | .inl s, .inl t, h => F.kernel s t h
  | .inl _, .inr _, _ => Kernel.const _ 0
  | .inr s, .inl _, _ => Kernel.const _ (Measure.dirac (show Slice F (.inr s) from PUnit.unit))
  | .inr _, .inr _, _ => Kernel.id

private theorem old_not_le (hbelow : ∀ s ∈ J \ I, ∀ t ∈ I, s < t) (s : I) (t : ↥(J \ I))
    (h : (s : ℝ) ≤ t) : False :=
  absurd h (not_le.mpr (hbelow t t.property s s.property))

private theorem kernel_markov (hbelow : ∀ s ∈ J \ I, ∀ t ∈ I, s < t) :
    ∀ s t hst, IsMarkovKernel (kernel (J := J) F s t hst)
  | .inl s, .inl t, h => F.markov s t h
  | .inl s, .inr t, h => False.elim (old_not_le hbelow s t h)
  | .inr s, .inl _, _ => inferInstanceAs (IsMarkovKernel (Kernel.const _
      (Measure.dirac (show Slice (J := J) F (.inr s) from PUnit.unit))))
  | .inr _, .inr _, _ => inferInstanceAs (IsMarkovKernel Kernel.id)

private theorem kernel_refl : ∀ t, kernel (J := J) F t t le_rfl = Kernel.id
  | .inl t => F.kernel_refl t
  | .inr _ => rfl

private theorem kernel_comp (hbelow : ∀ s ∈ J \ I, ∀ t ∈ I, s < t) :
    ∀ r s t (hrs : time r ≤ time s) (hst : time s ≤ time t),
      kernel (J := J) F r s hrs ∘ₖ kernel F s t hst = kernel F r t (hrs.trans hst) := by
  intro r s t hrs hst
  cases t with
  | inr T =>
    cases s with
    | inl S => exact False.elim (old_not_le hbelow S T hst)
    | inr S =>
      cases r with
      | inl R => exact False.elim (old_not_le hbelow R S hrs)
      | inr R => exact Kernel.comp_id _
  | inl T =>
    cases s with
    | inl S =>
      cases r with
      | inl R => exact F.kernel_comp R S T hrs hst
      | inr R => exact @Kernel.const_comp' _ _ _ _ _ _ _ (F.kernel S T hst) (F.markov S T hst)
    | inr S =>
      cases r with
      | inl R => exact False.elim (old_not_le hbelow R S hrs)
      | inr R => exact Kernel.id_comp _

private theorem kernel_gaussian (hbelow : ∀ s ∈ J \ I, ∀ t ∈ I, s < t) :
    ∀ s t (hst : time s < time t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : Slice (J := J) F s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : Slice F t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time t - time s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel F s t hst.le x) =
            gaussianProfile (g x) := by
  have := kernel_markov (J := J) F hbelow
  intro s t hst τ hτ f hf
  cases s with
  | inr S =>
    have : Unique (Slice (J := J) F (.inr S)) := inferInstanceAs (Unique PUnit.{u + 1})
    refine ⟨fun _ => f default, (LipschitzWith.const _).weaken zero_le, fun x => ?_⟩
    rw [integral_unique]
    simp
  | inl S =>
    cases t with
    | inr T => exact False.elim (old_not_le hbelow S T hst.le)
    | inl T => exact F.restrictedGaussianLaw S T hst τ hτ f hf

private theorem metricVariance_punit (μ ν : Measure PUnit.{u + 1}) : metricVariance μ ν = 0 := by
  simp [metricVariance]

end Bamler.MetricFlow.PointPastExtension

namespace Bamler.MetricFlow
open PointPastExtension in
/-- **Extension by one-point past slices.** A metric flow on `I` extends to any larger time
set `J` all of whose new times lie strictly below every old time. The new slices are single
points, every old slice and backward kernel is retained by an actual flow isometry, and the
concentration constant is unchanged. -/
theorem exists_extend_by_point_past {I J : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hIJ : I ⊆ J) (hbelow : ∀ s ∈ J \ I, ∀ t ∈ I, s < t) :
    ∃ G : MetricFlow.{u} J, G.IsHConcentrated H ∧ Nonempty (FlowIsometry F (G.restrict hIJ)) ∧
      ∀ t : J, (t : ℝ) ∉ I → Subsingleton (G.Slice t) := by
  have : ∀ s t hst, IsMarkovKernel (PointPastExtension.kernel (J := J) F s t hst) :=
    PointPastExtension.kernel_markov F hbelow
  obtain ⟨G, i, hmap, hcon⟩ :=
    exists_of_indexed_restrictedGaussianLaw (PointPastExtension.time (I := I) (J := J))
      PointPastExtension.time_injective (PointPastExtension.Slice (J := J) F)
      (PointPastExtension.kernel F) (PointPastExtension.kernel_refl F)
      (PointPastExtension.kernel_comp F hbelow) (PointPastExtension.kernel_gaussian F hbelow)
  have hG : G.IsHConcentrated H := by
    apply (hcon H).mpr
    intro s t hst x y
    cases t with
    | inr T =>
      cases s with
      | inl S => exact False.elim (PointPastExtension.old_not_le hbelow S T hst)
      | inr S =>
        change metricVariance ((Kernel.id : Kernel PUnit.{u + 1} PUnit.{u + 1}) x)
          ((Kernel.id : Kernel PUnit.{u + 1} PUnit.{u + 1}) y) ≤ _
        rw [PointPastExtension.metricVariance_punit]
        exact zero_le
    | inl T =>
      cases s with
      | inl S => exact hF S T hst x y
      | inr S =>
        change metricVariance (Kernel.const (F.Slice T)
          (Measure.dirac (PUnit.unit : PUnit.{u + 1})) x) (Kernel.const (F.Slice T)
          (Measure.dirac (PUnit.unit : PUnit.{u + 1})) y) ≤ _
        rw [PointPastExtension.metricVariance_punit]
        exact zero_le
  have hsub : J ⊆ Set.range (PointPastExtension.time (I := I) (J := J)) := by
    rw [PointPastExtension.range_time hIJ]
  let G' := G.restrict hsub
  refine ⟨G', fun s t hst x y => hG _ _ hst x y,
    ⟨⟨fun t => i (.inl t), fun s t hst x => hmap (.inl s) (.inl t) hst x⟩⟩, ?_⟩
  intro t ht
  let q : ↥(J \ I) := ⟨t, t.property, ht⟩
  have : Subsingleton (PointPastExtension.Slice (J := J) F (.inr q)) :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  exact (i (.inr q)).symm.injective.subsingleton
end Bamler.MetricFlow

namespace Bamler.MetricFlow.Correspondence
open MeasureTheory.ProbabilityMeasure
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}

/-- **Limit flow from LOCAL pairwise Cauchy control.** The construction of
`exists_limit_flow_of_eventual_probability_limits` under a weaker hypothesis: for every pair of
times the Cauchy control holds only in the correspondence restricted to SOME ambient subset
containing both times (for instance a compact window of an unbounded limit interval). The
limit probabilities, kernels and slices live in the SAME ambient slices, because time
restriction keeps the ambient slices. The proof is that of the global engine, with its single
pairwise kernel-limit step taken in the restricted correspondence. -/
theorem exists_limit_flow_of_eventual_probability_limits_of_local
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hA : ∀ t : A, ∀ᶠ n in atTop, (t : ℝ) ∈ C.times n)
    (hc : ∀ s t : A, ∃ (B : Set ℝ) (hB : B ⊆ A), (s : ℝ) ∈ B ∧ (t : ℝ) ∈ B ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        (C.restrictTime hB).fDistanceWithin i j (μ i) (μ j) ({(s : ℝ), (t : ℝ)} : Set ℝ) ≤
          ENNReal.ofReal ε)
    (σ : ∀ t : A, ProbabilityMeasure (C.Space t))
    (hσ : ∀ (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
      Tendsto (fun n => wassersteinOnePrimal
      (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
        (C.embedding (n + N) ⟨t, htN n⟩)) (σ t)) atTop (𝓝 0)) :
    ∃ (G : MetricFlow.{v} A) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space t),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ t, (ν.probability t).map (e t) = σ t) ∧
      ∀ (s t : A) (hst : s ≤ t) (N : ℕ)
        (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : G.Slice t)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  let S (t : A) : Type v := (σ t : Measure (C.Space t)).support
  let : ∀ (N : ℕ) (t : A), SeparableSpace ((C.reindex (fun n => n + N)).Space t) :=
    fun _ t => inferInstanceAs (SeparableSpace (C.Space t))
  have hweak (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) :
      Tendsto (fun n => ((μ (n + N)).probability
        ⟨t, C.subset_domain (n + N) (htN n)⟩).map
          (C.embedding (n + N) ⟨t, htN n⟩)) atTop (𝓝 (σ t)) :=
    tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space t) (hσ t N htN)
  have happ (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N))
      (x : S t) : ∃ xn : ∀ n,
      (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩,
      Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) :=
    exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩)
      (fun n => C.embedding (n + N) ⟨t, htN n⟩)
      (fun n => C.measurable_embedding (n + N) ⟨t, htN n⟩)
      (hweak t N htN) x.property
  have hex (s t : A) (hst : s ≤ t) : ∃ (β : Kernel (S t) (S s)) (_ : IsMarkovKernel β),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (β x).toProbabilityMeasure) ∧
      (β ∘ₘ ((σ t).onSupport : Measure _)) = ((σ s).onSupport : Measure _) ∧
      ∀ (N : ℕ) (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : S t)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((β x).toProbabilityMeasure.map Subtype.val)) atTop (𝓝 0) := by
    obtain ⟨B, hB, hsB, htB, hcB⟩ := hc s t
    let : CompleteSpace ((C.restrictTime hB).Space ⟨s, hsB⟩) :=
      inferInstanceAs (CompleteSpace (C.Space s))
    let : SeparableSpace ((C.restrictTime hB).Space ⟨s, hsB⟩) :=
      inferInstanceAs (SeparableSpace (C.Space s))
    let : SeparableSpace ((C.restrictTime hB).Space ⟨t, htB⟩) :=
      inferInstanceAs (SeparableSpace (C.Space t))
    obtain ⟨β, hβ, hβL, hβr, hβl⟩ :=
      (C.restrictTime hB).exists_limit_kernel_between_supports_of_eventual_embeddings μ
        ⟨s, hsB⟩ ⟨t, htB⟩ ((hA s).mono fun _ h => ⟨h, hsB⟩) ((hA t).mono fun _ h => ⟨h, htB⟩)
        hst (by simp : (s : ℝ) ∈ ({(s : ℝ), (t : ℝ)} : Set ℝ))
        (by simp : (t : ℝ) ∈ ({(s : ℝ), (t : ℝ)} : Set ℝ)) hcB (ρ := σ t) (σ := σ s)
        (fun N hN => hσ t N fun n => (hN n).1) (fun N hN => hweak s N fun n => (hN n).1)
    exact ⟨β, hβ, hβL, hβr, fun N hsN htN x xn hxn =>
      hβl N (fun n => ⟨hsN n, hsB⟩) (fun n => ⟨htN n, htB⟩) x xn hxn⟩
  choose κ hκ hκL hrepro hlim using hex
  let : ∀ s t hst, IsMarkovKernel (κ s t hst) := hκ
  have hrow (s t : A) (hst : s ≤ t) (N : ℕ)
      (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
      (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : S t) :
      ∃ xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩,
      Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) ∧
      Tendsto (fun n => ((F (n + N)).kernelProbability
        ⟨s, C.subset_domain (n + N) (hsN n)⟩
        ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
          (C.embedding (n + N) ⟨s, hsN n⟩)) atTop
            (𝓝 ((κ s t hst x).toProbabilityMeasure.map Subtype.val)) := by
    obtain ⟨xn, hxn⟩ := happ t N htN x
    exact ⟨xn, hxn, tendsto_of_wassersteinOnePrimal_tendsto_zero
      (X := C.Space s) (hlim s t hst N hsN htN x xn hxn)⟩
  have hid (t : A) : κ t t le_rfl = Kernel.id := by
    let : IsMarkovKernel (κ t t le_rfl) := hκ t t le_rfl
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hA t)
    have htN (n : ℕ) : (t : ℝ) ∈ C.times (n + N) := hN _ (by omega)
    exact (C.reindex (fun n => n + N)).kernel_eq_id_of_equal_time_limits
      (Y := S t) t htN Subtype.val
      (show MeasurableEmbedding (Subtype.val : S t → C.Space t) from
        MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet)
      (κ t t le_rfl) (hrow t t le_rfl N htN htN)
  have hcomp (r s t : A) (hrs : r ≤ s) (hst : s ≤ t) :
      κ r s hrs ∘ₖ κ s t hst = κ r t (hrs.trans hst) := by
    let : IsMarkovKernel (κ r s hrs) := hκ r s hrs
    let : IsMarkovKernel (κ s t hst) := hκ s t hst
    let : IsMarkovKernel (κ r t (hrs.trans hst)) := hκ r t (hrs.trans hst)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hA r).and ((hA s).and (hA t)))
    have hrN (n : ℕ) : (r : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).1
    have hsN (n : ℕ) : (s : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).2.1
    have htN (n : ℕ) : (t : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).2.2
    apply (C.reindex (fun n => n + N)).kernel_comp_of_varying_limits
      (X := S r) (Y := S s) (U := S t) r s t hrN hsN htN hrs hst
      Subtype.val (show MeasurableEmbedding (Subtype.val : S r → C.Space r) from
        MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet)
      Subtype.val isometry_subtype_coe (κ r s hrs) (κ s t hst) (κ r t (hrs.trans hst))
      (hrow r s hrs N hrN hsN)
    intro x
    obtain ⟨xn, hxn⟩ := happ t N htN x
    exact ⟨xn, hlim s t hst N hsN htN x xn hxn,
      tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space r)
        (hlim r t (hrs.trans hst) N hrN htN x xn hxn)⟩
  have hgauss : RestrictedGaussianLaw (I := A) (Slice := S) κ := by
    intro s t hst τ hτ φ hφ
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hA s).and (hA t))
    have hsN (n : ℕ) : (s : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).1
    have htN (n : ℕ) : (t : ℝ) ∈ C.times (n + N) := (hN _ (by omega)).2
    exact (C.reindex (fun n => n + N)).restrictedGaussianLaw_of_varying_kernel_limits
      (X := S s) (Y := S t) s t
      hsN htN hst Subtype.val isometry_subtype_coe Subtype.val isometry_subtype_coe
      (κ s t hst.le) (hrow s t hst.le N hsN htN) τ hτ φ hφ
  let G : MetricFlow.{v} A := MetricFlow.ofRestrictedGaussianLaw S κ hid hcomp hgauss
  let ν : G.ConjugateHeatFlow := {
    probability := fun t => (σ t).onSupport
    reproduction := fun s t hst => (hrepro s t hst).symm }
  refine ⟨G, ν, fun _ => Subtype.val, fun _ => isometry_subtype_coe, ?_, ?_, ?_⟩
  · intro t
    exact (show ((σ t).onSupport : Measure (σ t : Measure (C.Space t)).support).support =
      univ from Measure.support_eq_univ)
  · intro t
    exact (σ t).onSupport_map_subtype
  · exact hlim

/-- **Limit flow from LOCAL pairwise Cauchy control, without given limit probabilities.** The
statement of `exists_limit_flow_of_cauchy_at_eventually_embedded_times` with its pairwise Cauchy
hypothesis required only in the correspondence restricted to SOME ambient subset containing the
two times. The limit probabilities are produced in the restricted correspondence, whose ambient
slices are the original ones, and the local engine
`exists_limit_flow_of_eventual_probability_limits_of_local` is applied. -/
theorem exists_limit_flow_of_local_cauchy_at_eventually_embedded_times
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hA : ∀ t : A, ∀ᶠ n in atTop, (t : ℝ) ∈ C.times n)
    (hc : ∀ s t : A, ∃ (B : Set ℝ) (hB : B ⊆ A), (s : ℝ) ∈ B ∧ (t : ℝ) ∈ B ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        (C.restrictTime hB).fDistanceWithin i j (μ i) (μ j) ({(s : ℝ), (t : ℝ)} : Set ℝ) ≤
          ENNReal.ofReal ε) :
    ∃ (G : MetricFlow.{v} A) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space t),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ (t : A) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
        Tendsto (fun n => wassersteinOnePrimal
          (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
            (C.embedding (n + N) ⟨t, htN n⟩)) ((ν.probability t).map (e t))) atTop (𝓝 0)) ∧
      ∀ (s t : A) (hst : s ≤ t) (N : ℕ)
        (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : G.Slice t)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  have hex (t : A) : ∃ σ : ProbabilityMeasure (C.Space t),
      ∀ (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
        Tendsto (fun n => wassersteinOnePrimal
          (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
            (C.embedding (n + N) ⟨t, htN n⟩)) σ) atTop (𝓝 0) := by
    obtain ⟨B, hB, htB, -, hcB⟩ := hc t t
    let : CompleteSpace ((C.restrictTime hB).Space ⟨t, htB⟩) :=
      inferInstanceAs (CompleteSpace (C.Space t))
    let : SeparableSpace ((C.restrictTime hB).Space ⟨t, htB⟩) :=
      inferInstanceAs (SeparableSpace (C.Space t))
    obtain ⟨σ, hσ⟩ := (C.restrictTime hB).exists_probability_limit_of_eventually_embedded μ
      ⟨t, htB⟩ ((hA t).mono fun _ h => ⟨h, htB⟩)
      (by simp : (t : ℝ) ∈ ({(t : ℝ), (t : ℝ)} : Set ℝ)) hcB
    exact ⟨σ, fun N htN => (hσ N fun n => ⟨htN n, htB⟩).2⟩
  choose σ hσ using hex
  obtain ⟨G, ν, e, he, hfull, hmap, hlim⟩ :=
    C.exists_limit_flow_of_eventual_probability_limits_of_local μ hA hc σ hσ
  refine ⟨G, ν, e, he, hfull, ?_, hlim⟩
  intro t N htN
  exact (hσ t N htN).congr (fun n => congrArg
    (fun q : ProbabilityMeasure (C.Space t) => wassersteinOnePrimal
      (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
        (C.embedding (n + N) ⟨t, htN n⟩)) q) (hmap t).symm)

/-- Move an actual comparison in one time restriction of a correspondence to a time
restriction of a time restriction over a smaller window. The exceptional set is cut by the
window and every coupling is the original one. -/
def AdmissibleComparison.toSubRestriction {ι : Type*} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
    {B L B' : Set ℝ} (hB : B ⊆ A) (hL : L ⊆ A) (hB'L : B' ⊆ L) (hB'B : B' ⊆ B)
    (hm : NullMeasurableSet B' volume)
    (D : (C.restrictTime hB).AdmissibleComparison i j μ ν J r) :
    ((C.restrictTime hL).restrictTime hB'L).AdmissibleComparison i j μ ν (J ∩ B') r where
  positive := D.positive
  exceptional := D.exceptional ∩ B'
  measurable_exceptional := D.measurable_exceptional.inter hm
  exceptional_subset _ ht := ht.2
  retained t ht := ⟨ht.2, fun h => (D.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : t ∈ B \ D.exceptional := ⟨hB'B ht.1, fun he => ht.2 ⟨he, ht.1⟩⟩
    exact ⟨⟨⟨(D.defined hgood).1.1, hB'L ht.1⟩, ht.1⟩, ⟨⟨(D.defined hgood).2.1, hB'L ht.1⟩, ht.1⟩⟩
  coupling t := D.coupling ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  isCoupling t := D.isCoupling ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, hB'B s.2.1, fun he => s.2.2 ⟨he, s.2.1⟩⟩ ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩ hst

/-- Move an actual comparison in one time restriction of a correspondence to the time
restriction over a smaller window. The exceptional set is cut by the window and every coupling
is the original one. (Input for the windowed within-convergence step W-1b.) -/
def AdmissibleComparison.toNestedRestriction {ι : Type*} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
    {B B' : Set ℝ} (hB : B ⊆ A) (hB' : B' ⊆ A) (hB'B : B' ⊆ B)
    (hm : NullMeasurableSet B' volume)
    (D : (C.restrictTime hB).AdmissibleComparison i j μ ν J r) :
    (C.restrictTime hB').AdmissibleComparison i j μ ν (J ∩ B') r where
  positive := D.positive
  exceptional := D.exceptional ∩ B'
  measurable_exceptional := D.measurable_exceptional.inter hm
  exceptional_subset _ ht := ht.2
  retained t ht := ⟨ht.2, fun h => (D.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : t ∈ B \ D.exceptional := ⟨hB'B ht.1, fun he => ht.2 ⟨he, ht.1⟩⟩
    exact ⟨⟨(D.defined hgood).1.1, ht.1⟩, ⟨(D.defined hgood).2.1, ht.1⟩⟩
  coupling t := D.coupling ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  isCoupling t := D.isCoupling ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, hB'B s.2.1, fun he => s.2.2 ⟨he, s.2.1⟩⟩ ⟨t, hB'B t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩ hst

/-- **Windowed conull limit flow (W-1a).** The statement of
`exists_conull_limit_flow_of_increasing_summable_comparisons` with each adjacent comparison
required only on a window `A ∩ W n` (an increasing family of measurable windows covering the
ambient), instead of on the whole ambient. This allows an ambient of infinite measure, such as
an unbounded past. A conull actual time set containing every retained set, eventual embedding,
and an ACTUAL full-support limit flow in the SAME ambient slices are produced, with
convergence of the distinguished probabilities and of every backward row along every valid
tail. Within-correspondence convergence on windows is not asserted here. -/
theorem exists_conull_limit_flow_of_windowed_summable_comparisons
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hAm : MeasurableSet A)
    (W : ℕ → Set ℝ) (hW : Monotone W) (hWm : ∀ n, MeasurableSet (W n))
    (hcover : A ⊆ ⋃ n, W n) (J : ℕ → Set ℝ) (hJ : Monotone J) {r : ℕ → ℝ}
    (B : ∀ n, (C.restrictTime (inter_subset_left : A ∩ W n ⊆ A)).AdmissibleComparison
      n (n + 1) (μ n) (μ (n + 1)) (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞) (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), (⋃ n, J n) ⊆ L ∧ volume (A \ L) = 0 ∧
      (∀ t ∈ L, ∀ᶠ n in atTop, t ∈ C.times n) ∧
      ∃ (G : MetricFlow.{v} L) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ (t : L) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
        Tendsto (fun n => wassersteinOnePrimal
          (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
            (C.embedding (n + N) ⟨t, htN n⟩)) ((ν.probability t).map (e t))) atTop (𝓝 0)) ∧
      ∀ (s t : L) (hst : s ≤ t) (N : ℕ)
        (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : G.Slice t)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  classical
  let E := limsup (fun n => (B n).exceptional) atTop
  have hsum : (∑' n, volume (B n).exceptional) ≠ ∞ :=
    ne_top_of_le_ne_top hr2 (ENNReal.tsum_le_tsum fun n => (B n).volume_le)
  have hE : volume E = 0 := measure_limsup_atTop_eq_zero hsum
  have hgood : ∀ t ∈ A \ E, ∀ᶠ n in atTop, t ∈ (A ∩ W n) \ (B n).exceptional := by
    intro t ht
    have hn : ∀ᶠ n in atTop, t ∉ (B n).exceptional :=
      not_frequently.mp (fun hf => ht.2 ((mem_limsup_iff_frequently_mem).mpr hf))
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ht.1)
    filter_upwards [hn, eventually_ge_atTop k] with n hn hkn
    exact ⟨⟨ht.1, hW hkn hk⟩, hn⟩
  have hret : (⋃ n, J n) ⊆ A \ E := by
    intro t ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht
    refine ⟨((B k).retained hk).1.1, fun htE => ?_⟩
    have hev : ∀ᶠ n in atTop, t ∉ (B n).exceptional :=
      (eventually_ge_atTop k).mono fun n hn => ((B n).retained (hJ hn hk)).2
    exact (not_frequently.mpr hev) ((mem_limsup_iff_frequently_mem).mp htE)
  have hLA : A \ E ⊆ A := sdiff_subset
  have hnull : volume (A \ (A \ E)) = 0 :=
    measure_mono_null (fun t ht => by by_contra hn; exact ht.2 ⟨ht.1, hn⟩) hE
  have htimes : ∀ t ∈ A \ E, ∀ᶠ n in atTop, t ∈ C.times n := fun t ht =>
    (hgood t ht).mono fun n hn => ((B n).defined hn).1.1
  let D := C.restrictTime hLA
  let : ∀ t : (A \ E : Set ℝ), CompleteSpace (D.Space t) :=
    fun t => inferInstanceAs (CompleteSpace (C.Space ⟨t, hLA t.property⟩))
  let : ∀ t : (A \ E : Set ℝ), SeparableSpace (D.Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space ⟨t, hLA t.property⟩))
  have hED : ∀ t : (A \ E : Set ℝ), ∀ᶠ n in atTop, (t : ℝ) ∈ D.times n := fun t =>
    (htimes t t.property).mono fun _ hn => ⟨hn, t.property⟩
  have hcD : ∀ s t : (A \ E : Set ℝ), ∃ (B' : Set ℝ) (hB' : B' ⊆ A \ E), (s : ℝ) ∈ B' ∧
      (t : ℝ) ∈ B' ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        (D.restrictTime hB').fDistanceWithin i j (μ i) (μ j)
          ({(s : ℝ), (t : ℝ)} : Set ℝ) ≤ ENNReal.ofReal ε := by
    intro s t
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((hgood s s.property).and (hgood t t.property))
    have hB'L : (A \ E) ∩ W M ⊆ A \ E := inter_subset_left
    have hm : NullMeasurableSet ((A \ E) ∩ W M) volume :=
      (hAm.nullMeasurableSet.diff (NullMeasurableSet.of_null hE)).inter
        (hWm M).nullMeasurableSet
    · refine ⟨(A \ E) ∩ W M, hB'L, ⟨s.property, (hM M le_rfl).1.1.2⟩,
        ⟨t.property, (hM M le_rfl).2.1.2⟩, fun ε hε => ?_⟩
      let X := D.restrictTime hB'L
      have hsub (m : ℕ) : (A \ E) ∩ W M ⊆ A ∩ W (M + m) :=
        fun x hx => ⟨hLA hx.1, hW (Nat.le_add_right M m) hx.2⟩
      let B₁ (m : ℕ) : (X.reindex (fun m => M + m)).AdmissibleComparison m (m + 1)
          (μ (M + m)) (μ (M + m + 1)) ∅ (r (M + m)) :=
        AdmissibleComparison.reindex (fun m => M + m)
          ((((B (M + m)).toSubRestriction inter_subset_left hLA hB'L (hsub m) hm).monoRetained
            (empty_subset _)))
      have hr' : (∑' m, ENNReal.ofReal (r (M + m))) ≠ ∞ := by
        refine ne_top_of_le_ne_top hr ?_
        exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective M)
          (fun n => ENNReal.ofReal (r n))
      have hK : ∃ N, ({(s : ℝ), (t : ℝ)} : Set ℝ) ⊆
          ((A \ E) ∩ W M) \ ⋃ k ≥ N, (B₁ k).exceptional := by
        refine ⟨0, fun x hx => ?_⟩
        rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hx :
          x = (s : ℝ) ∨ x = (t : ℝ)) with rfl | rfl
        · refine ⟨⟨s.property, (hM M le_rfl).1.1.2⟩, fun hbad => ?_⟩
          obtain ⟨k, hk⟩ := mem_iUnion.mp hbad
          obtain ⟨-, hsk⟩ := mem_iUnion.mp hk
          exact (hM (M + k) (Nat.le_add_right M k)).1.2 hsk.1
        · refine ⟨⟨t.property, (hM M le_rfl).2.1.2⟩, fun hbad => ?_⟩
          obtain ⟨k, hk⟩ := mem_iUnion.mp hbad
          obtain ⟨-, htk⟩ := mem_iUnion.mp hk
          exact (hM (M + k) (Nat.le_add_right M k)).2.2 htk.1
      obtain ⟨N, hN⟩ := (X.reindex (fun m => M + m)).fDistanceWithin_cauchy_of_good_tail
        (fun m => μ (M + m)) B₁ hr' hK ε hε
      refine ⟨M + N, fun i hi j hj => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, i = M + m := ⟨i - M, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n, j = M + n := ⟨j - M, by omega⟩
      have h := hN m (by omega) n (by omega)
      rwa [fDistanceWithin_reindex] at h
  obtain ⟨G, ν, e, he, hfull, hp, hk⟩ :=
    D.exists_limit_flow_of_local_cauchy_at_eventually_embedded_times μ hED hcD
  refine ⟨A \ E, hLA, hret, hnull, htimes, G, ν, e, he, hfull, ?_, ?_⟩
  · intro t N htN
    exact hp t N (fun n => ⟨htN n, t.property⟩)
  · intro s t hst N hsN htN x xn hxn
    exact hk s t hst N (fun n => ⟨hsN n, s.property⟩)
      (fun n => ⟨htN n, t.property⟩) x xn hxn

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow
open MetricFlow.Correspondence (starIndex)

/-- Original pairs over varying ambient intervals `I n`, with a pair over the limit ambient
`L` in the slot `none`: the index set `ℕ ∪ {∞}` of journal Theorem 7.7. The ambient index
`o.elim L I` is the convention of `MetricFlow.Correspondence.adjoinFlow`. -/
def varyingFamily {I : ℕ → Set ℝ} {L : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (Q : MetricFlowPair.{u} L) : ∀ o : Option ℕ, MetricFlowPair.{u} (o.elim L I)
  | some n => P n
  | none => Q

/-- The original entries of a varying family. -/
@[simp] theorem varyingFamily_some {I : ℕ → Set ℝ} {L : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n)) (Q : MetricFlowPair.{u} L) (n : ℕ) :
    varyingFamily P Q (some n) = P n := rfl

/-- The limit entry of a varying family. -/
@[simp] theorem varyingFamily_none {I : ℕ → Set ℝ} {L : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n)) (Q : MetricFlowPair.{u} L) :
    varyingFamily P Q none = Q := rfl

/-- Replacing the limit of a varying family is the varying family with the new limit; this
is the interface of journal Lemma 6.4 (`ConvergesWithinOnCompacts.isAEIsometricOn_withLimit`)
for uniqueness. -/
theorem withLimit_varyingFamily {I : ℕ → Set ℝ} {L : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n)) (Q Q' : MetricFlowPair.{u} L) :
    withLimit (varyingFamily P Q) Q' = varyingFamily P Q' := by
  funext o
  cases o <;> rfl

/-- **Extension of a pair by one-point past slices.** Let `P` be a pair over `K` whose actual
times `A ∩ P.times` in the target ambient `A` lie above every missing time of `A`, and are
nonempty unless `A` is empty.
Then there is an actual pair `P'` over `A`, fully defined on `A`, with the same concentration
constant, one-point slices at the new times, and for every window `U ⊆ P.times` an actual pair
isometry between the two restrictions to `U`, fully defined on `U`. -/
theorem exists_extend_pair_by_point_past {K A : Set ℝ} (P : MetricFlowPair.{u} K) {H : ℝ≥0}
    (hP : P.flow.IsHConcentrated H) (hbelow : ∀ s ∈ A \ P.times, ∀ t ∈ A ∩ P.times, s < t)
    (hne : A.Nonempty → (A ∩ P.times).Nonempty) :
    ∃ P' : MetricFlowPair.{u} A, P'.times = A ∧ P'.flow.IsHConcentrated H ∧
      (∀ t : P'.times, (t : ℝ) ∉ P.times → Subsingleton (P'.flow.Slice t)) ∧
      ∀ (U : Set ℝ) (hUA : U ⊆ A) (hUK : U ⊆ K), U ⊆ P.times →
        ∃ e : AEIsometry (P'.restrict hUA) (P.restrict hUK), e.IsFullyDefinedOn U := by
  classical
  set O : Set ℝ := A ∩ P.times with hO
  have hOA : O ⊆ A := inter_subset_left
  have hOP : O ⊆ P.times := inter_subset_right
  let F : MetricFlow.{u} O := P.flow.restrict hOP
  have hF : F.IsHConcentrated H := MetricFlow.IsHConcentrated.restrict P.flow hP hOP
  have hbelow' : ∀ s ∈ A \ O, ∀ t ∈ O, s < t := fun s hs t ht =>
    hbelow s ⟨hs.1, fun h => hs.2 ⟨hs.1, h⟩⟩ t ht
  obtain ⟨G, hG, ⟨φ⟩, hnew⟩ := MetricFlow.exists_extend_by_point_past F hF hOA hbelow'
  let μ₀ : F.ConjugateHeatFlow := P.conjugate.restrict P.flow hOP
  let ν₀ : (G.restrict hOA).ConjugateHeatFlow := φ.mapConjugateHeatFlow μ₀
  have hc : ∀ s : A, ∃ t : O, (s : ℝ) ≤ t := by
    intro s
    by_cases hs : (s : ℝ) ∈ P.times
    · exact ⟨⟨s, s.2, hs⟩, le_rfl⟩
    · obtain ⟨t₀, ht₀⟩ := hne ⟨s, s.2⟩
      exact ⟨⟨t₀, ht₀⟩, (hbelow s ⟨s.2, hs⟩ t₀ ht₀).le⟩
  let ν : G.ConjugateHeatFlow := ConjugateHeatFlow.extendCofinal G hOA hc ν₀
  have hνold (t : O) : (ν.probability ⟨t, hOA t.2⟩ : Measure (G.Slice ⟨t, hOA t.2⟩)) =
      (μ₀.probability t : Measure (F.Slice t)).map (φ.slice t) := by
    have h := congrArg (fun α => α.probability t)
      (ConjugateHeatFlow.extendCofinal_restrict G hOA hc ν₀)
    change ν.probability ⟨t, hOA t.2⟩ = ν₀.probability t at h
    rw [h]
    exact φ.mapConjugateHeatFlow_probability μ₀ t
  have hfull : ∀ t, (ν.probability t : Measure (G.Slice t)).support = univ := by
    intro t
    by_cases ht : (t : ℝ) ∈ P.times
    · let s : O := ⟨t, t.2, ht⟩
      change (ν.probability ⟨s, hOA s.2⟩ : Measure (G.Slice ⟨s, hOA s.2⟩)).support = univ
      have hs : (μ₀.probability s : Measure (F.Slice s)).support = univ :=
        P.fullSupport ⟨t, ht⟩
      have h1 := Measure.support_map_of_isClosedEmbedding (μ₀.probability s : Measure (F.Slice s))
        (φ.slice s).isometry.isClosedEmbedding
      rw [hs, Set.image_univ_of_surjective (φ.slice s).surjective] at h1
      rw [hνold s]
      exact h1
    · have := hnew t (fun h => ht h.2)
      apply Set.eq_univ_of_forall
      intro x
      rw [Measure.mem_support_iff_forall]
      intro U hU
      have hUu : U = univ := Set.eq_univ_of_forall fun y =>
        (Subsingleton.elim x y) ▸ mem_of_mem_nhds hU
      rw [hUu, measure_univ]
      exact one_pos
  let P' : MetricFlowPair.{u} A :=
    { times := A
      subset := subset_rfl
      null_compl := by simp
      flow := G
      conjugate := ν
      fullSupport := hfull }
  refine ⟨P', rfl, hG, fun t ht => hnew t (fun h => ht h.2), ?_⟩
  intro U hUA hUK hUP
  have hUO : U ⊆ O := fun t ht => ⟨hUA ht, hUP ht⟩
  let e : AEIsometry (P'.restrict hUA) (P.restrict hUK) :=
    { times := U
      subset_left := fun t ht => ⟨ht, hUA ht⟩
      subset_right := fun t ht => ⟨ht, hUP ht⟩
      null_left := measure_mono_null (fun _ ht => (ht.2 ht.1.1).elim) measure_empty
      null_right := measure_mono_null (fun _ ht => (ht.2 ht.1.1).elim) measure_empty
      iso := φ.symm.restrict hUO
      map_probability := by
        intro t
        let s : O := ⟨t, hUO t.2⟩
        change ((ν.probability ⟨s, hOA s.2⟩ : Measure (G.Slice ⟨s, hOA s.2⟩))).map
            (φ.slice s).symm = (μ₀.probability s : Measure (F.Slice s))
        have h2 : ((μ₀.probability s : Measure (F.Slice s)).map (φ.slice s)).map
            (φ.slice s).symm = (μ₀.probability s : Measure (F.Slice s)) := by
          rw [Measure.map_map (φ.slice s).symm.continuous.measurable
            (φ.slice s).continuous.measurable, IsometryEquiv.symm_comp_self, Measure.map_id]
        rw [hνold s]
        exact h2 }
  exact ⟨e, subset_rfl⟩


/-- Self-variance vanishes on a subsingleton slice. -/
theorem metricVariance_eq_zero_of_subsingleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [Subsingleton X] (μ ν : Measure X) : metricVariance μ ν = 0 := by
  have h : ∀ x y : X, edist x y = 0 := fun x y => by rw [Subsingleton.elim x y, edist_self]
  simp [metricVariance, h]

/-- **The extended pair lies in the fixed class over the limit interval.** Let `P` be fully
defined over the interval `K` and lie in `F^{A ∩ {sSup A}}_K(H, V, b, r)`, with the common top
`sSup K = sSup A`. Then any extension `P'` over `A`, fully defined on `A`, with the same
concentration constant, one-point new slices and actual pair isometries on old windows, lies in
`F^A_A(H, V, b, r)`. -/
theorem compactnessBounds_of_extend {K A : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hK : OrdConnected K) (hKbdd : BddAbove K)
    (P : MetricFlowPair.{u} K)
    (hP : P.CompactnessBounds (A ∩ {sSup A}) H V b r) (hsup : sSup K = sSup A)
    (P' : MetricFlowPair.{u} A) (hP't : P'.times = A) (hP'c : P'.flow.IsHConcentrated H)
    (hnew : ∀ t : P'.times, (t : ℝ) ∉ P.times → Subsingleton (P'.flow.Slice t))
    (hiso : ∀ (U : Set ℝ) (hUA : U ⊆ A) (hUK : U ⊆ K), U ⊆ P.times →
        ∃ e : AEIsometry (P'.restrict hUA) (P.restrict hUK), e.IsFullyDefinedOn U) :
    P'.CompactnessBounds A H V b r where
  fully := hP't.symm.subset
  concentrated := hP'c
  terminal hT := by
    have hJ : sSup A ∈ A ∩ {sSup A} := ⟨hT, rfl⟩
    have hTP : sSup A ∈ P.times := hP.fully hJ
    have hTK : sSup A ∈ K := P.subset hTP
    obtain ⟨e, he⟩ := hiso {sSup A} (singleton_subset_iff.mpr hT)
      (singleton_subset_iff.mpr hTK) (singleton_subset_iff.mpr hTP)
    let t : e.times := ⟨sSup A, he rfl⟩
    have hm := e.map_probability t
    have hm' : (P'.conjugate.probability ⟨sSup A, hP't.symm ▸ hT⟩).map (e.iso.slice t) =
        P.conjugate.probability ⟨sSup A, hTP⟩ := Subtype.ext hm
    have hterm := hP.terminal (hsup ▸ hJ)
    have hpt : (⟨sSup K, hP.fully (hsup ▸ hJ)⟩ : P.times) = ⟨sSup A, hTP⟩ := Subtype.ext hsup
    rw [hpt, ← hm'] at hterm
    exact (Compactness.hasVarianceMassBounds_map_isometry _ (e.iso.slice t).isometry r V b).mp
      hterm
  left_limit _ := by
    apply ConjugateHeatFlow.leftVarianceLimsup_le_of_variance_bound (H := H)
    intro t ht
    by_cases htP : (t : ℝ) ∈ P.times
    · obtain ⟨e, he⟩ := hiso {(t : ℝ)} (singleton_subset_iff.mpr (P'.subset t.2))
        (singleton_subset_iff.mpr (P.subset htP)) (singleton_subset_iff.mpr htP)
      have hv := e.variance_eq ⟨t, he rfl⟩
      rw [restrict_variance, restrict_variance] at hv
      change P'.conjugate.variance t = _ at hv
      rw [hv]
      have h := hP.variance_le_of_lt hK hKbdd ⟨t, htP⟩ (hsup ▸ ht)
      rwa [hsup] at h
    · have := hnew t htP
      unfold ConjugateHeatFlow.variance
      rw [metricVariance_eq_zero_of_subsingleton]
      exact zero_le

/-- An actual correspondence of an ambient-constant sequence with a limit, over a window `W`,
read as a binary correspondence of the restricted pairs over that window. -/
def restrictedBinaryOf {A W : Set ℝ} (P'' : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A)
    (D : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P'' Q o).flow) W) (n : ℕ)
    (h : W ⊆ A) : BinaryCorrespondence.{u, u} ((P'' n).restrict h) (Q.restrict h) where
  Space := D.Space
  metric := D.metric
  times b := D.times (starIndex n b)
  subset_domain b := by
    cases b <;> exact fun t ht => Set.mem_inter (D.subset_ambient _ ht) (D.subset_domain _ ht)
  subset_ambient b := D.subset_ambient _
  embedding b := by cases b <;> exact D.embedding _
  isometry_embedding b := by cases b <;> exact D.isometry_embedding _

/-- The same actual comparison in the restricted binary reading. -/
def restrictedBinaryOfComparison {A W : Set ℝ} (P'' : ℕ → MetricFlowPair.{u} A)
    (Q : MetricFlowPair.{u} A)
    (D : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P'' Q o).flow) W) (n : ℕ)
    (h : W ⊆ A) {J : Set ℝ} {r : ℝ}
    (B : D.AdmissibleComparison (some n) none (P'' n).conjugate Q.conjugate J r) :
    (restrictedBinaryOf P'' Q D n h).AdmissibleComparison false true
      ((P'' n).restrict h).conjugate (Q.restrict h).conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- A binary correspondence of an ORIGINAL pair and a limit, both restricted to a common window,
read as a correspondence of the original flows of the varying family over that window. -/
def liftRestrictedVarying {K : ℕ → Set ℝ} {A W : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (K n))
    (Q : MetricFlowPair.{u} A) (n : ℕ) (h₁ : W ⊆ K n) (h₂ : W ⊆ A)
    (C : BinaryCorrespondence.{u, u} ((P n).restrict h₁) (Q.restrict h₂)) :
    MetricFlow.Correspondence.{u, u} (fun b => (varyingFamily P Q (starIndex n b)).flow) W where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact fun t ht => (C.subset_domain _ ht).2
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

/-- The same actual comparison, read for the original flows. -/
def liftRestrictedVaryingComparison {K : ℕ → Set ℝ} {A W : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (K n)) (Q : MetricFlowPair.{u} A) (n : ℕ) (h₁ : W ⊆ K n)
    (h₂ : W ⊆ A) (C : BinaryCorrespondence.{u, u} ((P n).restrict h₁) (Q.restrict h₂))
    {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true ((P n).restrict h₁).conjugate
      (Q.restrict h₂).conjugate J r) :
    (liftRestrictedVarying P Q n h₁ h₂ C).AdmissibleComparison false true
      (P n).conjugate Q.conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- **Transport to the original flows.** Let `C` be a correspondence of an ambient-constant
sequence `P''` with a limit `Q` over `A`. Let the `n`-th original pair `P n` over `K n` and
`P'' n` have an actual pair isometry on the window `A ∩ W`, fully defined there. Then ONE
correspondence `E` of the ORIGINAL flow of `P n` and of `Q` over `A`, chosen before every
retained set, satisfies for EVERY retained `J ⊆ A ∩ W`: if the within-distance in `C` is
below `ρ`, then the within-distance in `E` is at most any `R ≥ ρ` with
`ρ² + |A \ W| ≤ R²`. The missing measure enters only as an exceptional set. -/
theorem exists_transfer_correspondence {K : ℕ → Set ℝ} {A W : Set ℝ}
    (hA : MeasurableSet A) (hW : MeasurableSet W)
    (P : ∀ n, MetricFlowPair.{u} (K n)) (Q : MetricFlowPair.{u} A)
    (P'' : ℕ → MetricFlowPair.{u} A)
    (C : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P'' Q o).flow) A) (n : ℕ)
    (hWK : A ∩ W ⊆ K n)
    (e : AEIsometry ((P'' n).restrict (inter_subset_left : A ∩ W ⊆ A)) ((P n).restrict hWK))
    (he : e.IsFullyDefinedOn (A ∩ W)) :
    ∃ E : MetricFlow.Correspondence.{u, u}
        (fun b => (varyingFamily P Q (starIndex n b)).flow) A,
      ∀ J : Set ℝ, J ⊆ A ∩ W → ∀ ρ R : ℝ, ρ ≤ R →
        ENNReal.ofReal (ρ ^ 2) + volume (A \ W) ≤ ENNReal.ofReal (R ^ 2) →
        C.fDistanceWithin (some n) none (P'' n).conjugate Q.conjugate J < ENNReal.ofReal ρ →
        E.fDistanceWithin false true (P n).conjugate Q.conjugate J ≤ ENNReal.ofReal R := by
  have hAW : A ∩ W ⊆ A := inter_subset_left
  let C₁ := restrictedBinaryOf P'' Q (C.restrictTime hAW) n hAW
  let C₂ := C₁.transportLeft e
  let C₃ := liftRestrictedVarying P Q n hWK hAW C₂
  refine ⟨C₃.extendAmbient hAW, fun J hJ ρ R hρR hvol hlt => ?_⟩
  obtain ⟨ρ', ⟨B₀⟩, hρ'⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hlt
  have hρ'ρ : ρ' < ρ := by
    by_contra hcon
    exact (not_lt.mpr (ENNReal.ofReal_le_ofReal (not_lt.mp hcon))) hρ'
  have hpos : 0 < ρ' := B₀.positive
  have hJW : J ∩ W ⊆ e.times := fun t ht => he ⟨hJ ht.1 |>.1, ht.2⟩
  let B₁ := B₀.restrictWindow hW
  let B₂ := restrictedBinaryOfComparison P'' Q (C.restrictTime hAW) n hAW B₁
  let B₃ := C₁.transportLeftComparison e hJW B₂
  let B₄ := liftRestrictedVaryingComparison P Q n hWK hAW C₂ B₃
  let B₅ := B₄.extendAmbientWindow hAW (hA.inter hW) subset_rfl
  have hdiff : A \ (A ∩ (A ∩ W)) = A \ W := by
    ext t
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  have hvol' : volume (A \ (A ∩ (A ∩ W))) + volume B₅.exceptional ≤ ENNReal.ofReal (R ^ 2) := by
    rw [hdiff, add_comm]
    refine le_trans (add_le_add (B₅.volume_le.trans ?_) le_rfl) hvol
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hpos.le hρ'ρ.le 2)
  let B₆ := B₅.enlargeAmbientTime inter_subset_left
    (hA.diff (hA.inter (hA.inter hW))).nullMeasurableSet (hρ'ρ.le.trans hρR) hvol'
  have hJ' : J ⊆ (J ∩ W) ∩ (A ∩ W) := fun t ht => ⟨⟨ht, (hJ ht).2⟩, hJ ht⟩
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison (B₆.monoRetained hJ')

/-- **ONE star correspondence of a varying family.** Arbitrary actual correspondences of each
original flow with the limit flow, over a common ambient, are glued into ONE complete
separable correspondence of the whole family. It embeds the entire actual limit domain, and its
within-distances are at most those of the given pieces for EVERY retained set. -/
theorem exists_star_correspondence_of_varying {I : Option ℕ → Set ℝ}
    (V : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (E : ∀ n, MetricFlow.Correspondence.{u, u} (fun b => (V (starIndex n b)).flow) A) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (V o).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.times none = (V none).times ∩ A ∧
      ∀ n (J : Set ℝ), D.fDistanceWithin (some n) none (V (some n)).conjugate
          (V none).conjugate J ≤
        (E n).fDistanceWithin false true (V (some n)).conjugate (V none).conjugate J := by
  classical
  choose E' ht _ hs ha using fun n => (E n).exists_binary_model
  let a n := Classical.choice (ha n)
  let : ∀ n t, SeparableSpace ((E' n).Space t) := hs
  obtain ⟨D, hD, hDs, -, hnone, ⟨e⟩⟩ :=
    MetricFlow.Correspondence.exists_complete_separable_star_gluing
      (F := fun o => (V o).flow) E'
  refine ⟨D, hD, hDs, hnone, fun n J => ?_⟩
  apply MetricFlow.Correspondence.le_fDistanceWithin
  intro r B
  let B' := (B.comapAmbient (a n) (fun b => by rw [ht n b])).mapAmbient (e n)
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison (B'.ofReindex (starIndex n))

/-- For intervals converging by pointwise eventual membership to a limit interval of finite
volume, the missing measure tends to zero. -/
theorem tendsto_volume_sdiff_of_eventually_mem {I : ℕ → Set ℝ} {Iinf : Set ℝ}
    (hI : ∀ n, MeasurableSet (I n)) (hIinf : MeasurableSet Iinf) (hvol : volume Iinf ≠ ∞)
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n) :
    Tendsto (fun n => volume (Iinf \ I n)) atTop (𝓝 0) := by
  let F (N : ℕ) : Set ℝ := ⋃ m ≥ N, Iinf \ I m
  have hF : Antitone F := fun N M hNM => biUnion_subset_biUnion_left fun m hm => hNM.trans hm
  have hFm (N : ℕ) : NullMeasurableSet (F N) volume :=
    (MeasurableSet.biUnion (to_countable _) fun m _ => hIinf.diff (hI m)).nullMeasurableSet
  have hFI : (⋂ N, F N) = ∅ := by
    ext t
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases ht : t ∈ Iinf
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (hmem t ht)
      refine ⟨N, fun hmem' => ?_⟩
      obtain ⟨m, hm, hmt⟩ := mem_iUnion₂.mp hmem'
      exact hmt.2 (hN m hm)
    · refine ⟨0, fun hmem' => ?_⟩
      obtain ⟨m, -, hmt⟩ := mem_iUnion₂.mp hmem'
      exact ht hmt.1
  have hlim := tendsto_measure_iInter_atTop hFm hF
    ⟨0, ne_top_of_le_ne_top hvol (measure_mono (iUnion₂_subset fun _ _ => sdiff_subset))⟩
  rw [hFI, measure_empty] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun N => measure_mono (subset_biUnion_of_mem (u := fun m => Iinf \ I m) (le_refl N))


/-- The actual mean distance of a pair at a real time, and `0` at a time that is not an
actual time; for original pairs over varying intervals it is the actual mean eventually. -/
noncomputable def meanDistanceAt {K : Set ℝ} (P : MetricFlowPair.{u} K) (t : ℝ) : ℝ :=
  open Classical in if h : t ∈ P.times then P.conjugate.meanDistance ⟨t, h⟩ else 0

/-- At an actual time the total mean is the actual mean. -/
theorem meanDistanceAt_of_mem {K : Set ℝ} (P : MetricFlowPair.{u} K) {t : ℝ}
    (h : t ∈ P.times) : P.meanDistanceAt t = P.conjugate.meanDistance ⟨t, h⟩ := by
  simp only [meanDistanceAt, h, ↓reduceDIte]

/-- An actual pair isometry preserves the independent mean distance at every common time. -/
theorem AEIsometry.meanDistance_eq {K L : Set ℝ} {P : MetricFlowPair.{u} K}
    {Q : MetricFlowPair.{u} L} (e : P.AEIsometry Q) (t : e.times) :
    P.conjugate.meanDistance ⟨t, e.subset_left t.2⟩ =
      Q.conjugate.meanDistance ⟨t, e.subset_right t.2⟩ := by
  let f : P.flow.Slice ⟨t, e.subset_left t.2⟩ ≃ᵢ Q.flow.Slice ⟨t, e.subset_right t.2⟩ :=
    e.iso.slice t
  have hm : (P.conjugate.probability ⟨t, e.subset_left t.2⟩ :
      Measure (P.flow.Slice ⟨t, e.subset_left t.2⟩)).map f =
      (Q.conjugate.probability ⟨t, e.subset_right t.2⟩ :
        Measure (Q.flow.Slice ⟨t, e.subset_right t.2⟩)) := e.map_probability t
  unfold ConjugateHeatFlow.meanDistance
  rw [← hm]
  exact (congrArg ENNReal.toReal (metricMeanDistance_map_isometry _ _ f.isometry)).symm

/-- The fixed class with a retained-top bound and the exact past variance bound gives the
printed class `F_{I}(H, V, b, r)` with no retained time (Definition 7.1 (2b)). -/
theorem compactnessBounds_empty_of_variance_le {I : Set ℝ} {Q : MetricFlowPair.{u} I}
    {H V : NNReal} {b : ℝ → ℝ} {r : ℝ} (hQ : Q.flow.IsHConcentrated H)
    (hv : ∀ t, Q.conjugate.variance t ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t))) :
    Q.CompactnessBounds ∅ H V b r where
  fully := empty_subset _
  concentrated := hQ
  terminal hT := absurd hT (notMem_empty _)
  left_limit _ := Q.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H) fun t _ => hv t

/-- A retained set that is empty or a singleton is a compact continuity set of every function. -/
theorem continuousOn_setOf_coe_mem_of_subsingleton {I J : Set ℝ} (D : I → ℝ)
    (hJ : J.Subsingleton) : ContinuousOn D {t : I | (t : ℝ) ∈ J} :=
  Set.Subsingleton.continuousOn (s := {t : I | (t : ℝ) ∈ J})
    (fun _ hs _ ht => Subtype.ext (hJ hs ht)) D

private theorem exists_timewise_limit_of_varying_intervals_aux
    {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r)
    (hbelow : BddBelow Iinf) (htopn : ∀ n, sSup (I n) = sSup Iinf)
    (hne : ∀ n, Iinf.Nonempty → (Iinf ∩ I n).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ Q : MetricFlowPair.{u} Iinf, Q.times = Iinf ∧
      Q.CompactnessBounds Iinf H V b r ∧ Q.CompactnessBounds ∅ H V b r ∧
    ∃ D : Iinf → ℝ, (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
    ∃ C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
      C.times none = Iinf ∧
      ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
        ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J := by
  classical
  have htimes (n : ℕ) : (P n).times = I n := subset_antisymm (P n).subset (hfull n)
  have hTle (s : ℝ) (hs : s ∈ Iinf) : s ≤ sSup Iinf := le_csSup hbdd hs
  -- every missing limit time lies below every retained original time
  have hbelow' (n : ℕ) : ∀ s ∈ Iinf \ (P n).times, ∀ t ∈ Iinf ∩ (P n).times, s < t := by
    intro s hs t ht
    by_contra hst'
    have hst := not_lt.mp hst'
    rw [htimes] at hs ht
    rcases (hTle s hs.1).lt_or_eq with hsT | hsT
    · obtain ⟨v, hv, hsv⟩ := exists_lt_of_lt_csSup ⟨t, ht.2⟩ (htopn n ▸ hsT)
      exact hs.2 ((hI n).out ht.2 hv ⟨hst, hsv.le⟩)
    · have hTP : sSup Iinf ∈ (P n).times := (hP n).fully ⟨hsT ▸ hs.1, rfl⟩
      exact hs.2 (hsT ▸ (htimes n ▸ hTP))
  have hne' (n : ℕ) : Iinf.Nonempty → (Iinf ∩ (P n).times).Nonempty := fun h => by
    rw [htimes]
    exact hne n h
  choose P' hP't hP'c hP'new hP'iso using fun n =>
    exists_extend_pair_by_point_past (P n) (hP n).concentrated (hbelow' n) (hne' n)
  have hP'b (n : ℕ) : (P' n).CompactnessBounds Iinf H V b r :=
    compactnessBounds_of_extend (hI n) ⟨sSup Iinf, hsup n⟩ (P n) (hP n) (htopn n) (P' n)
      (hP't n) (hP'c n) (hP'new n) (hP'iso n)
  have hvol : volume Iinf ≠ ∞ :=
    (isBounded_iff_bddBelow_bddAbove.mpr ⟨hbelow, hbdd⟩).measure_lt_top.ne
  obtain ⟨φ, hφ, D, hlim, -, -, -, -, -, -, -, -, -, Q, hQ, hQb, hQv, hQm, -,
      C, -, -, -, -, hconv⟩ :=
    exists_timewise_limit_of_full_bounds hIinf hbdd hvol countable_empty (empty_subset _) hr hb
      P' hP'b
  -- transport every binary piece to the original flows
  have hEx (n : ℕ) : ∃ E : MetricFlow.Correspondence.{u, u}
      (fun c => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q (starIndex n c)).flow) Iinf,
      ∀ J : Set ℝ, J ⊆ Iinf ∩ I (φ n) → ∀ ρ R : ℝ, ρ ≤ R →
        ENNReal.ofReal (ρ ^ 2) + volume (Iinf \ I (φ n)) ≤ ENNReal.ofReal (R ^ 2) →
        C.fDistanceWithin (some n) none (P' (φ n)).conjugate Q.conjugate J <
          ENNReal.ofReal ρ →
        E.fDistanceWithin false true (P (φ n)).conjugate Q.conjugate J ≤ ENNReal.ofReal R := by
    obtain ⟨e, he⟩ := hP'iso (φ n) (Iinf ∩ I (φ n)) inter_subset_left inter_subset_right
      (fun t ht => hfull _ ht.2)
    exact exists_transfer_correspondence (K := I ∘ φ) hIinf.measurableSet
      (hI (φ n)).measurableSet (fun n => P (φ n)) Q (P' ∘ φ) C n inter_subset_right e he
  choose E hE using hEx
  obtain ⟨Cf, hCfc, hCfs, hCfnone, hCfle⟩ :=
    exists_star_correspondence_of_varying (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) E
  have hmean (t : Iinf) : Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t)) := by
    refine (hlim t).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hmem t t.2)] with n hn
    have htP : (t : ℝ) ∈ (P (φ n)).times := hfull _ hn
    obtain ⟨e, he⟩ := hP'iso (φ n) {(t : ℝ)} (singleton_subset_iff.mpr t.2)
      (singleton_subset_iff.mpr hn) (singleton_subset_iff.mpr htP)
    rw [meanDistanceAt_of_mem _ htP]
    exact e.meanDistance_eq ⟨t, he rfl⟩
  refine ⟨φ, hφ, Q, hQ, hQb, compactnessBounds_empty_of_variance_le hQb.concentrated hQv,
    D, hQm, hmean, Cf, hCfc, hCfs,
    by rw [hCfnone]; exact (congrArg (· ∩ Iinf) hQ).trans (inter_self _),
    fun J hJ hJI hDJ => ?_⟩
  rw [convergesWithin_iff]
  refine ⟨by simp, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨a, -, ha', haε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha : 0 < a := ENNReal.ofReal_pos.mp ha'
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have h1 := ((convergesWithin_iff _ _ _).mp (hconv J hJ hJI hDJ)).2.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (half_pos ha))
  have h2 := hφt.eventually (eventually_subset_of_isCompact hI hmem hJ hJI)
  have h3 := hφt.eventually ((tendsto_volume_sdiff_of_eventually_mem
    (fun m => (hI m).measurableSet) hIinf.measurableSet hvol hmem).eventually
      (eventually_le_nhds (ENNReal.ofReal_pos.mpr (show 0 < 3 * a ^ 2 / 4 by positivity))))
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
  have hvol' : ENNReal.ofReal ((a / 2) ^ 2) + volume (Iinf \ I (φ n)) ≤ ENNReal.ofReal (a ^ 2) := by
    calc _ ≤ ENNReal.ofReal ((a / 2) ^ 2) + ENNReal.ofReal (3 * a ^ 2 / 4) := add_le_add le_rfl hn3
      _ = ENNReal.ofReal (a ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  calc _ ≤ (E n).fDistanceWithin false true (P (φ n)).conjugate Q.conjugate J := hCfle n J
    _ ≤ ENNReal.ofReal a := hE n J (fun t ht => ⟨hJI ht, hn2 ht⟩) (a / 2) a (by linarith) hvol' hn1
    _ ≤ ε := haε.le

/-- **Journal Theorem 7.7 over varying intervals: bounded limit interval with common top.**
Let `Iinf` be a BOUNDED interval with top `T = sSup Iinf` and let the intervals `I n ⊆ Iic T`
converge to `Iinf` by pointwise eventual membership. Let the ORIGINAL pairs `P n` be fully
defined over `I n` and lie in `F^{Iinf ∩ {T}}_{I n}(H, V, b, r)` (the class split of the source:
`F^{T}_{I^i}` when `T ∈ I^∞`, and the printed `F_{I^i}(H)`, reconciled as `F^∅_{I^i}(H, V, r)`,
otherwise). Assume a common top: `T ∈ Iinf`, or `sSup (I n) = T` for infinitely many `n`.
Then after passing to ONE subsequence there are an actual limit pair `Q` over `Iinf`, fully
defined there, in the fixed class and in the printed class `F_{Iinf}(H, V, b, r)`, whose mean
`D` is the pointwise limit of the original means, and ONE complete separable correspondence of
the ORIGINAL flows and `Q`. In it the convergence is normal and time-wise at EVERY limit time,
and holds on compact time-intervals. It is uniform over EVERY compact `J ⊆ Iinf` on which `D` is
continuous, both in the whole-domain and in the compact-interval sense.

The source condition "`X^∞_J` continuous" implies continuity of `D` on `J`, so this test-set
condition is weaker than the printed one. The general contract (unbounded past, and
`sSup (I n) < T` for all large `n` when `T ∉ Iinf`) is NOT covered here. -/
theorem exists_timewise_limit_of_varying_intervals_of_bddBelow_of_common_top
    {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t, t ∈ Iinf ↔ ∀ᶠ n in atTop, t ∈ I n)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r)
    (hbelow : BddBelow Iinf)
    (htop : sSup Iinf ∈ Iinf ∨ ∃ᶠ n in atTop, sSup (I n) = sSup Iinf) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ Q : MetricFlowPair.{u} Iinf, Q.times = Iinf ∧
      Q.CompactnessBounds Iinf H V b r ∧ Q.CompactnessBounds ∅ H V b r ∧
    ∃ D : Iinf → ℝ, (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
    ∃ C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
      C.times none = Iinf ∧
      ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
      (∀ t ∈ Iinf,
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {t}) ∧
      (∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
      ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
      (∀ t ∈ Iinf,
        ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {t}) ∧
      ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
        ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J := by
  have hmem' : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n := fun t ht => (hmem t).mp ht
  -- frequently a common top and, unless the limit interval is empty, a common limit time
  have hfreq : ∃ᶠ n in atTop, sSup (I n) = sSup Iinf ∧ (Iinf.Nonempty → (Iinf ∩ I n).Nonempty) := by
    have htop' : ∃ᶠ n in atTop, sSup (I n) = sSup Iinf := by
      rcases htop with hTI | h
      · refine Frequently.of_forall fun n => ?_
        have hTn : sSup Iinf ∈ I n := (P n).subset ((hP n).fully ⟨hTI, rfl⟩)
        exact le_antisymm (csSup_le ⟨_, hTn⟩ fun _ hs => hsup n hs)
          (le_csSup ⟨sSup Iinf, fun _ hs => hsup n hs⟩ hTn)
      · exact h
    have hev : ∀ᶠ n in atTop, Iinf.Nonempty → (Iinf ∩ I n).Nonempty := by
      rcases Iinf.eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
      · exact Eventually.of_forall fun _ h => absurd he h.ne_empty
      · filter_upwards [hmem' t₀ ht₀] with n hn
        exact fun _ => ⟨t₀, ht₀, hn⟩
    exact htop'.and_eventually hev
  obtain ⟨ψ₀, hψ₀, hψ₀P⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, hmean, C, hCc, hCs, hCn, hconv⟩ :=
    exists_timewise_limit_of_varying_intervals_aux (I := I ∘ ψ₀) (fun n => hI _) hIinf hbdd
      (fun n => hsup _) (fun t ht => hψ₀.tendsto_atTop.eventually (hmem' t ht)) hr hb
      (fun n => P (ψ₀ n)) (fun n => hfull _) (fun n => hP _) hbelow (fun n => (hψ₀P n).1)
      (fun n => (hψ₀P n).2)
  let ψ : ℕ → ℕ := ψ₀ ∘ φ
  have hψ : StrictMono ψ := hψ₀.comp hφ
  have hincl : ∀ a c : ℝ, Icc a c ⊆ Iinf → ∀ᶠ n in atTop, Icc a c ⊆ I (ψ n) := fun a c h =>
    hψ.tendsto_atTop.eventually (eventually_subset_of_isCompact hI hmem' isCompact_Icc h)
  have hconv' : ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
      ConvergesWithin (varyingFamily (I := I ∘ ψ) (fun n => P (ψ n)) Q) C J := hconv
  refine ⟨ψ, hψ, Q, hQ, hQb, hQe, D, hQm, hmean, C, hCc, hCs, hCn, ?_, fun t ht => ?_,
    fun J hJ hJI hDJ => (hconv' J hJ hJI hDJ).convergesWithinOnCompacts hincl, ?_,
    fun t ht => ?_, hconv'⟩
  · exact (hconv' ∅ isCompact_empty (empty_subset _)
      (continuousOn_setOf_coe_mem_of_subsingleton D subsingleton_empty)).convergesWithinOnCompacts
        hincl
  · exact (hconv' {t} isCompact_singleton (singleton_subset_iff.mpr ht)
      (continuousOn_setOf_coe_mem_of_subsingleton D
        subsingleton_singleton)).convergesWithinOnCompacts hincl
  · exact hconv' ∅ isCompact_empty (empty_subset _)
      (continuousOn_setOf_coe_mem_of_subsingleton D subsingleton_empty)
  · exact hconv' {t} isCompact_singleton (singleton_subset_iff.mpr ht)
      (continuousOn_setOf_coe_mem_of_subsingleton D subsingleton_singleton)

end Bamler.MetricFlowPair
