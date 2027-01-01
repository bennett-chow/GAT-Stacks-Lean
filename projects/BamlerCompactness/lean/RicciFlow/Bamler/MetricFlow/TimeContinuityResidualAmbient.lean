/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuityAmbientIntegral
import RicciFlow.Bamler.MetricFlow.EmptyFutureExample
/-! # Theorem 4.9(a)⇔(e) without local nonemptiness
Journal Theorem 4.9, clauses (a) and (e), including the "in particular" clause, under exactly
the printed hypotheses: `H`-concentration and `supp 𝒳_{t₀} = 𝒳_{t₀}`.

The earlier qualified statement also assumed nonempty slices near `t₀`. That hypothesis is
removed here. Every tested conjugate heat flow lives on times with nonempty slices, so the
simultaneous ambient family is built for the restriction to those times. At the remaining
times, where the slice is empty, an arbitrary common embedding is used, and no tested flow
ever reaches it. The model `extinctFlow` has empty slices at all positive times and satisfies
the new theorem, but not the hypothesis of the old one.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- A point at a later time forces a point at every earlier time, since backward
transition rows are probability measures. -/
theorem nonempty_slice_of_le (F : MetricFlow.{u} I) {s t : I} (hst : s ≤ t)
    (h : Nonempty (F.Slice t)) : Nonempty (F.Slice s) := by
  obtain ⟨x⟩ := h
  exact (F.kernelProbability s t hst x).nonempty

/-- The real times at which the flow has at least one point. -/
def nonemptyTimes (F : MetricFlow.{u} I) : Set ℝ :=
  {t | ∃ h : t ∈ I, Nonempty (F.Slice ⟨t, h⟩)}

/-- The nonempty-slice times form a subset of the time domain. -/
theorem nonemptyTimes_subset (F : MetricFlow.{u} I) : F.nonemptyTimes ⊆ I :=
  fun _ ht => ht.1

/-- Every conjugate heat flow on a restriction lives on nonempty-slice times. -/
theorem subset_nonemptyTimes_of_conjugateHeatFlow (F : MetricFlow.{u} I) {J : Set ℝ}
    (hJI : J ⊆ I) (μ : (F.restrict hJI).ConjugateHeatFlow) : J ⊆ F.nonemptyTimes :=
  fun t ht => ⟨hJI ht, (μ.probability ⟨t, ht⟩).nonempty⟩

/-- Full intrinsic support survives every restriction of the time domain. -/
theorem sliceSupport_restrict_eq_univ (F : MetricFlow.{u} I) {K : Set ℝ} (hKI : K ⊆ I)
    (t₀ : K) (h : F.sliceSupport ⟨t₀, hKI t₀.property⟩ = univ) :
    (F.restrict hKI).sliceSupport t₀ = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ F.sliceSupport ⟨t₀, hKI t₀.property⟩ := by rw [h]; trivial
  simp only [sliceSupport, mem_iInter]
  intro T hT y
  rw [F.sliceSupport_eq_kernel_support ⟨t₀, hKI t₀.property⟩ ⟨T, hKI T.property⟩ hT y] at hx
  exact hx

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- A simultaneous ambient family for a restriction containing every nonempty-slice time
is a simultaneous ambient family for the original flow. -/
theorem HasSimultaneousAmbientAt.of_restrict (F : MetricFlow.{u} I) {K : Set ℝ}
    (hKI : K ⊆ I) (t₀ : I) (h₀K : (t₀ : ℝ) ∈ K)
    (hK : ∀ t : I, Nonempty (F.Slice t) → (t : ℝ) ∈ K)
    (h : (F.restrict hKI).HasSimultaneousAmbientAt ⟨t₀, h₀K⟩) :
    F.HasSimultaneousAmbientAt t₀ := by
  classical
  obtain ⟨N', hN'K, h₀N', ⟨ε, hε, hnear'⟩, e', he'⟩ := h
  let N : Set ℝ := N' ∪ (I \ K)
  have hNI : N ⊆ I := union_subset (hN'K.trans hKI) sdiff_subset
  let e : ∀ t : ↥(N \ {(t₀ : ℝ)}),
      Metric.CommonEmbedding (F.Slice t₀) (F.Slice ⟨t, hNI t.property.1⟩) := fun t =>
    if ht : (t : ℝ) ∈ N' then e' ⟨t, ht, t.property.2⟩
    else Classical.choice Metric.CommonEmbedding.nonempty
  have he (t : ↥(N \ {(t₀ : ℝ)})) (ht : (t : ℝ) ∈ N') :
      e t = e' ⟨t, ht, t.property.2⟩ := dite_eq_left ht
  refine ⟨N, hNI, Or.inl h₀N', ⟨ε, hε, ?_⟩, e, ?_⟩
  · intro t ht
    by_cases htK : t ∈ K
    · exact Or.inl (hnear' ⟨htK, ht.2⟩)
    · exact Or.inr ⟨ht.1, htK⟩
  intro J hJI h₀J μ hμfin
  have hJK : J ⊆ K := fun t ht =>
    hK ⟨t, hJI ht⟩ (μ.probability ⟨t, ht⟩).nonempty
  let μ' : ((F.restrict hKI).restrict hJK).ConjugateHeatFlow :=
    ⟨fun t => μ.probability t, fun s t hst => μ.reproduction s t hst⟩
  have hlim := he' J hJK h₀J μ' hμfin
  have hmem (t : ↥((J ∩ N) \ {(t₀ : ℝ)})) : (t : ℝ) ∈ N' := by
    rcases t.property.1.2 with h | h
    · exact h
    · exact absurd (hJK t.property.1.1) h.2
  let φ : ↥((J ∩ N) \ {(t₀ : ℝ)}) → ↥((J ∩ N') \ {(t₀ : ℝ)}) := fun t =>
    ⟨t, ⟨t.property.1.1, hmem t⟩, t.property.2⟩
  have hφ : Tendsto φ (comap (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ)))
      (comap (fun t : ↥((J ∩ N') \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ))) :=
    tendsto_comap_iff.mpr tendsto_comap
  apply (hlim.comp hφ).congr'
  apply Eventually.of_forall
  intro t
  dsimp only [Function.comp_apply]
  rw [he ⟨t, t.property.1.2, t.property.2⟩ (hmem t)]
  rfl

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- At a time with an empty slice no conjugate heat flow is tested, so the simultaneous
ambient condition holds with arbitrary common embeddings. -/
theorem hasSimultaneousAmbientAt_of_not_nonempty (F : MetricFlow.{u} I) (t₀ : I)
    (hne : ¬ Nonempty (F.Slice t₀)) : F.HasSimultaneousAmbientAt t₀ := by
  refine ⟨I, Subset.rfl, t₀.property, ⟨1, one_pos, inter_subset_left⟩,
    fun _ => Classical.choice Metric.CommonEmbedding.nonempty, ?_⟩
  intro J hJI h₀J μ _
  exact absurd (μ.probability ⟨t₀, h₀J⟩).nonempty hne

/-- Journal Theorem 4.9(a)⇒(e) under exactly the printed hypotheses. The earlier
local-nonemptiness hypothesis is not needed. -/
theorem IsTimeContinuousAt.hasSimultaneousAmbientAt_of_fullSupport
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) (hc : F.IsTimeContinuousAt t₀) :
    F.HasSimultaneousAmbientAt t₀ := by
  by_cases hne : Nonempty (F.Slice t₀)
  · let K := F.nonemptyTimes
    have hKI : K ⊆ I := F.nonemptyTimes_subset
    have h₀K : (t₀ : ℝ) ∈ K := ⟨t₀.property, hne⟩
    apply HasSimultaneousAmbientAt.of_restrict F hKI t₀ h₀K (fun t ht => ⟨t.property, ht⟩)
    exact (hc.restrict F hKI ⟨t₀, h₀K⟩).hasSimultaneousAmbientAt (F.restrict hKI)
      (hF.restrict F hKI) ⟨t₀, h₀K⟩
      (F.sliceSupport_restrict_eq_univ hKI ⟨t₀, h₀K⟩ hsupport) one_pos
      (fun t _ => t.property.2)
  · exact F.hasSimultaneousAmbientAt_of_not_nonempty t₀ hne

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Journal Theorem 4.9(a)⇔(e) under exactly the printed hypotheses:
`H`-concentration and full intrinsic support at the reference time. -/
theorem isTimeContinuousAt_iff_hasSimultaneousAmbientAt_of_fullSupport
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) :
    F.IsTimeContinuousAt t₀ ↔ F.HasSimultaneousAmbientAt t₀ :=
  ⟨IsTimeContinuousAt.hasSimultaneousAmbientAt_of_fullSupport F hF t₀ hsupport,
    HasSimultaneousAmbientAt.isTimeContinuousAt F t₀⟩

/-- Journal Theorem 4.9(a)⇒(e) in source form, including the "in particular" clause.
One neighborhood and one ambient family are chosen before every tested conjugate heat
flow. The canonical cross-distances are integrable, their real integrals vanish, and so do
the ambient Wasserstein distances of the pushforwards. -/
theorem IsTimeContinuousAt.exists_integrable_couplings_tendsto_of_fullSupport
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) (hc : F.IsTimeContinuousAt t₀) :
    ∃ (N : Set ℝ) (hNI : N ⊆ I) (_h₀N : (t₀ : ℝ) ∈ N),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ N) ∧
      ∃ e : ∀ t : ↥(N \ {(t₀ : ℝ)}),
          Metric.CommonEmbedding (F.Slice t₀) (F.Slice ⟨t, hNI t.property.1⟩),
        ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀J : (t₀ : ℝ) ∈ J)
          (μ : (F.restrict hJI).ConjugateHeatFlow),
          (∀ t, metricVariance
            (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
          (∀ t : ↥((J ∩ N) \ {(t₀ : ℝ)}),
            Integrable (fun p =>
              dist ((e ⟨t, t.property.1.2, t.property.2⟩).left p.1)
                ((e ⟨t, t.property.1.2, t.property.2⟩).right p.2))
              (μ.couplingBetween (F.restrict hJI) ⟨t₀, h₀J⟩ ⟨t, t.property.1.1⟩)) ∧
          Tendsto (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) =>
            ∫ p, dist ((e ⟨t, t.property.1.2, t.property.2⟩).left p.1)
              ((e ⟨t, t.property.1.2, t.property.2⟩).right p.2)
              ∂μ.couplingBetween (F.restrict hJI) ⟨t₀, h₀J⟩ ⟨t, t.property.1.1⟩)
            (comap (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ)))
            (𝓝 0) ∧
          Tendsto (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) =>
            wassersteinOnePrimal
              ((μ.probability ⟨t₀, h₀J⟩).map
                (e ⟨t, t.property.1.2, t.property.2⟩).left)
              ((μ.probability ⟨t, t.property.1.1⟩).map
                (e ⟨t, t.property.1.2, t.property.2⟩).right))
            (comap (fun t : ↥((J ∩ N) \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ)))
            (𝓝 0) :=
  (hc.hasSimultaneousAmbientAt_of_fullSupport F hF t₀ hsupport).exists_integrable_couplings_tendsto
    F t₀

end Bamler.MetricFlow

namespace Bamler.MetricFlow

/-- Fixture: at time zero, `extinctFlow` violates the local-nonemptiness hypothesis of the
earlier qualified (a)⇒(e) theorem, since every positive time has an empty slice. -/
theorem extinctFlow_not_local_nonempty :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t : Ici (0 : ℝ),
      (t : ℝ) ∈ Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) → Nonempty (extinctFlow.Slice t) := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨⟨_, hy⟩⟩ := h ⟨δ / 2, by change (0 : ℝ) ≤ δ / 2; positivity⟩
    ⟨by change (0 : ℝ) - δ < δ / 2; linarith, by change δ / 2 < (0 : ℝ) + δ; linarith⟩
  change δ / 2 = 0 at hy
  linarith

/-- The model `extinctFlow` is time-continuous, since its slices have at most one point. -/
theorem extinctFlow_isTimeContinuous : extinctFlow.IsTimeContinuous :=
  isTimeContinuous_of_subsingleton _ (fun _ => inferInstance)

/-- Consumer of the unconditional theorem: `extinctFlow` has the simultaneous ambient family
at time zero, where the earlier qualified theorem does not apply. -/
theorem extinctFlow_hasSimultaneousAmbientAt_zero :
    extinctFlow.HasSimultaneousAmbientAt ⟨0, by simp⟩ :=
  (extinctFlow_isTimeContinuous ⟨0, by simp⟩).hasSimultaneousAmbientAt_of_fullSupport
    extinctFlow extinctFlow_concentrated ⟨0, by simp⟩ extinctFlow_sliceSupport

end Bamler.MetricFlow
