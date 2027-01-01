/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSelf
import RicciFlow.Bamler.MetricFlow.PointedPastPair
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling

/-!
# Fixed-time change of basepoint for pointed pasts

Bamler–Chow–Deng–Ma–Zhang, Appendix A, compare conjugate kernels at two basepoints.
On a shared flow, an optimal coupling of the time-slice probabilities controls every
earlier row cost by Bamler's backward Wasserstein contraction (Proposition 3.16).
This gives a single intrinsic comparison retaining all designated actual times.
-/

open MeasureTheory ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal NNReal
universe u

noncomputable section
namespace Bamler.MetricFlowPair
variable {I : Set ℝ}

private def sharedFlowCorrespondence (P : MetricFlowPair.{u} I) (ν : P.flow.ConjugateHeatFlow)
    (hν : ∀ t, (ν.probability t : Measure (P.flow.Slice t)).support = univ) :
    BinaryCorrespondence.{u, u} P { P with conjugate := ν, fullSupport := hν } where
  Space := (BinaryCorrespondence.refl P).Space
  metric := (BinaryCorrespondence.refl P).metric
  times _ := P.times
  subset_domain b := by cases b <;> exact Subset.rfl
  subset_ambient _ := P.subset
  embedding b := by cases b <;> exact (BinaryCorrespondence.refl P).embedding false
  isometry_embedding b := by
    cases b <;> exact (BinaryCorrespondence.refl P).isometry_embedding false

/-- A uniform Wasserstein bound on the probabilities of two pairs carried by the same
metric flow bounds their intrinsic distance on every retained set of actual times. -/
theorem fDistance_le_of_sameFlow (P : MetricFlowPair.{u} I) (ν : P.flow.ConjugateHeatFlow)
    (hν : ∀ t, (ν.probability t : Measure (P.flow.Slice t)).support = univ)
    {J : Set ℝ} (hJ : P.IsFullyDefinedOn J) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t, wassersteinOnePrimal (P.conjugate.probability t) (ν.probability t) ≤
      ENNReal.ofReal a) :
    fDistance P { P with conjugate := ν, fullSupport := hν } J ≤ ENNReal.ofReal a := by
  let C := sharedFlowCorrespondence P ν hν
  choose π hπ hcost using fun t => exists_isCoupling_lintegral_edist_eq
    (P.conjugate.probability t) (ν.probability t)
  have hg : I \ (I \ P.times) ⊆ P.times := fun t ht => by
    by_contra hn
    exact ht.2 ⟨ht.1, hn⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let r : ℝ := a + ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos ha hε
  have hr' : ENNReal.ofReal r = ENNReal.ofReal a + ε := by
    simp only [r, ENNReal.ofReal_add ha ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [← hr']
  apply fDistance_le_of_comparison _ _ _ C
  refine {
    positive := hr
    exceptional := I \ P.times
    measurable_exceptional := NullMeasurableSet.of_null P.null_compl
    exceptional_subset := sdiff_subset
    retained := fun t ht => ⟨P.subset (hJ ht), fun hn => hn.2 (hJ ht)⟩
    defined := fun t ht => ⟨hg ht, hg ht⟩
    coupling := fun t => π ⟨t, hg t.2⟩
    isCoupling := fun t => hπ ⟨t, hg t.2⟩
    volume_le := P.null_compl.trans_le bot_le
    kernel_cost_le := ?_ }
  intro s t hst
  let s' : P.times := ⟨s, hg s.2⟩
  let t' : P.times := ⟨t, hg t.2⟩
  refine (lintegral_mono (g := fun z : P.flow.Slice t' × P.flow.Slice t' => edist z.1 z.2)
    fun z => ?_).trans
    ((hcost t').le.trans ((h t').trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right ε.coe_nonneg))))
  let D := BinaryCorrespondence.refl P
  let ι : P.flow.Slice s' → D.Space ⟨s', P.subset s'.2⟩ := D.embedding false s'
  have hι : Isometry ι := D.isometry_embedding false s'
  have hc := wassersteinOnePrimal_map_eq_of_complete_source
    (P.flow.kernelProbability s' t' hst z.1) (P.flow.kernelProbability s' t' hst z.2) hι
  exact hc.le.trans (P.flow.wassersteinOnePrimal_kernel_le_edist s' t' hst z.1 z.2)

/-- Backward conjugate probabilities of two points on the same slice, measured in their
common strict-past support slice, are at Wasserstein distance at most the terminal distance. -/
theorem wassersteinOnePrimal_pointedPast_le_edist (P : MetricFlowPair.{u} I) (t : P.times)
    (p q : P.flow.Slice t) (s : (P.pointedPast t p).times) :
    wassersteinOnePrimal ((P.pointedPast t p).conjugate.probability s)
      ((P.pointedPast t q).conjugate.probability s) ≤ edist p q := by
  let ι : (P.pointedPast t p).flow.Slice s → P.flow.Slice ⟨s, s.2.1⟩ := Subtype.val
  have hι : Isometry ι := P.isometry_pointedPast_slice t p s
  let μ (x : P.flow.Slice t) : ProbabilityMeasure ((P.pointedPast t p).flow.Slice s) :=
    (P.pointedPast t x).conjugate.probability s
  change wassersteinOnePrimal (μ p) (μ q) ≤ edist p q
  have hm (x : P.flow.Slice t) : (μ x).map ι =
      P.flow.kernelProbability ⟨s, s.2.1⟩ t s.2.2.le x :=
    Subtype.ext (P.map_pointedPast_probability t x s)
  rw [← wassersteinOnePrimal_map_eq_of_complete_source (μ p) (μ q) hι, hm, hm]
  exact P.flow.wassersteinOnePrimal_kernel_le_edist _ _ _ p q

/-- Intrinsic distance of pointed pasts of two points on one slice, with every time of
the designated strict-past set retained. -/
theorem fDistance_pointedPast_le_edist (P : MetricFlowPair.{u} I) (t : P.times)
    (p q : P.flow.Slice t) {J : Set ℝ} (hJ : J ⊆ P.times ∩ Iio (t : ℝ)) :
    fDistance (P.pointedPast t p) (P.pointedPast t q) J ≤ edist p q := by
  rw [edist_dist]
  exact fDistance_le_of_sameFlow (P.pointedPast t p) (P.pointedPast t q).conjugate
    (P.pointedPast t q).fullSupport hJ dist_nonneg fun s => by
      simpa only [edist_dist] using P.wassersteinOnePrimal_pointedPast_le_edist t p q s

/-- The same sharp estimate holds on arbitrary, possibly nonmeasurable, ambient subwindows.
Any subset of their actual times may be retained. -/
theorem fDistance_restrict_pointedPast_le_edist (P : MetricFlowPair.{u} I) (t : P.times)
    (p q : P.flow.Slice t) {W J : Set ℝ} (hW : W ⊆ I ∩ Iic (t : ℝ))
    (hJ : J ⊆ W ∩ (P.times ∩ Iio (t : ℝ))) :
    fDistance ((P.pointedPast t p).restrict hW) ((P.pointedPast t q).restrict hW) J ≤
      edist p q := by
  let Q := (P.pointedPast t q).restrict hW
  rw [edist_dist]
  exact fDistance_le_of_sameFlow ((P.pointedPast t p).restrict hW) Q.conjugate Q.fullSupport
    hJ dist_nonneg fun s => by
      rw [← edist_dist]
      exact P.wassersteinOnePrimal_pointedPast_le_edist t p q ⟨s, s.2.2⟩

end Bamler.MetricFlowPair
