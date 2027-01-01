/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleTruncation
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftLimit

/-! # The truncated limit at a pole

Bamler II, arXiv:2003.07708v2, Section 6.8, Definition 6.22 (the pair of the past of a point)
and journal Remark 5.9 (the one-point extension), used in Bamler III, arXiv:2009.03243v2,
`subsec_setup_limit` (l.4471–4480).

`noncollapsedRFLimitPoleTruncationLimit` proves the limit child
`NoncollapsedRFLimitPoleTruncationLimitStatement` (`NoncollapsedRFLimitPoleTruncation.lean`).
The flow `𝒳'` is the one-point extension at `T = t(x₁)` (`exists_singletonExtension`) of the
pointed past pair `MetricFlow.pointedPastPair` of `x₁`; `e` is the inverse of the extension
isometry followed by the support inclusion (the slices of `𝒳` are their supports); `ι` is `e`
before `T` and sends the singleton slice to `x₁`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Bamler
open Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow MeasureTheory.ProbabilityMeasure
open scoped NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

/-- A probability measure on a subsingleton space is the point mass of any of its points. -/
theorem probabilityMeasure_eq_dirac_of_subsingleton {X : Type*} [MeasurableSpace X]
    [Subsingleton X] (μ : ProbabilityMeasure X) (x : X) :
    (μ : Measure X) = Measure.dirac x := by
  ext s hs
  by_cases hx : x ∈ s
  · have hsu : s = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [hsu, measure_univ, measure_univ]
  · have hse : s = ∅ := eq_empty_of_forall_notMem fun y hy => hx (Subsingleton.elim y x ▸ hy)
    rw [hse, measure_empty, measure_empty]

/-- On a flow whose slice at `t` is a singleton `{x}`, every conjugate heat flow is the
backward kernel of `x` before `t`. -/
theorem ConjugateHeatFlow.probability_eq_kernel_of_subsingleton {I : Set ℝ}
    {F : MetricFlow.{0} I} (μ : F.ConjugateHeatFlow) {s t : I} (hst : s ≤ t)
    [Subsingleton (F.Slice t)] (x : F.Slice t) :
    (μ.probability s : Measure (F.Slice s)) = F.kernel s t hst x := by
  rw [μ.reproduction s t hst, probabilityMeasure_eq_dirac_of_subsingleton _ x]
  exact Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _) x

theorem noncollapsedRFLimitPoleTruncationLimit :
    NoncollapsedRFLimitPoleTruncationLimitStatement := by
  intro n _ Y₀ τ₀ Tinf L x₁
  let Q := L.flow.pointedPastPair x₁.time x₁.point
  have hlt : ∀ t ∈ Q.times, t < (x₁.time : ℝ) := fun t ht => ht.2
  obtain ⟨P, hPt, ⟨hTP, hsub⟩, ⟨⟨⟨tm, s1, s2, n1, n2, iso⟩, hmp⟩, htm⟩, -, hconc⟩ :=
    exists_singletonExtension Q (x₁.time : ℝ) hlt subset_rfl (fun t ht => Or.inr ht)
      (L.isGreatest_pastTimes x₁).1
  subst htm
  have hA : L.limit.times ∩ Iic (x₁.time : ℝ) ⊆ P.times := by
    intro t ht
    rw [hPt]
    rcases eq_or_lt_of_le (mem_Iic.1 ht.2) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨ht.1, h⟩
  let Finf : MetricFlow.{0} (L.limit.times ∩ Iic (x₁.time : ℝ)) := P.flow.restrict hA
  let tT : (L.limit.times ∩ Iic (x₁.time : ℝ) : Set ℝ) := ⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩
  have : Subsingleton (Finf.Slice tT) := hsub
  let pinf : Finf.Slice tT := Classical.choice (P.nonempty_slice ⟨x₁.time, hA tT.2⟩)
  let j : FlowIsometry L.flow.supportFlow L.flow :=
    L.flow.supportFlowIsometry L.limit_sliceSupport_eq_univ
  let e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic (x₁.time : ℝ)))
      (L.flow.restrict (inter_subset_left :
        L.limit.times ∩ Iio (x₁.time : ℝ) ⊆ L.limit.times)) :=
    iso.symm.trans (j.restrict inter_subset_left)
  let ι : Finf.SpaceTime → L.flow.SpaceTime := fun w =>
    if hw : (w.time : ℝ) < x₁.time then
      ⟨⟨w.time, w.time.2.1⟩, e.slice ⟨w.time, w.time.2.1, hw⟩ w.point⟩
    else x₁
  have hιe : ∀ (w : Finf.SpaceTime) (hw : (w.time : ℝ) < x₁.time),
      ι w = ⟨⟨w.time, w.time.2.1⟩, e.slice ⟨w.time, w.time.2.1, hw⟩ w.point⟩ :=
    fun w hw => dite_eq_left hw
  have hιn : ∀ (w : Finf.SpaceTime), ¬ (w.time : ℝ) < x₁.time → ι w = x₁ :=
    fun w hw => dite_eq_right hw
  have hιt : ∀ w, ((ι w).time : ℝ) = w.time := by
    intro w
    by_cases hw : (w.time : ℝ) < x₁.time
    · rw [hιe w hw]
    · rw [hιn w hw]
      exact (le_antisymm (mem_Iic.1 w.time.2.2) (not_lt.1 hw)).symm
  -- the kernels of the singleton point are the distinguished probabilities of `P`
  have hνP : ∀ s : (L.limit.times ∩ Iic (x₁.time : ℝ) : Set ℝ),
      ((Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf).probability
        s).toMeasure = (P.conjugate.probability ⟨s, hA s.2⟩).toMeasure := by
    intro s
    exact (conjugateHeatKernelOfGreatest_probability _ _ _ _).trans
      (ConjugateHeatFlow.probability_eq_kernel_of_subsingleton (s := ⟨s, hA s.2⟩)
        (t := ⟨x₁.time, hA tT.2⟩) P.conjugate (mem_Iic.1 s.2.2) pinf).symm
  -- the extension isometry carries them back to the probabilities of the past pair
  have hQP : ∀ sQ : Q.times, (Q.conjugate.probability sQ).toMeasure =
      ((P.conjugate.probability ⟨sQ, hA (pastTimes_Iio_subset_Iic _ sQ.2)⟩).toMeasure).map
        (iso.slice sQ).symm := by
    intro sQ
    have h2 : (((Q.conjugate.probability sQ).toMeasure).map (iso.slice sQ)).map
        (iso.slice sQ).symm = (Q.conjugate.probability sQ).toMeasure := by
      ext B hB
      refine (Measure.map_apply (iso.slice sQ).symm.continuous.measurable hB).trans ?_
      refine (Measure.map_apply (iso.slice sQ).continuous.measurable
        ((iso.slice sQ).symm.continuous.measurable hB)).trans ?_
      exact congrArg (⇑(Q.conjugate.probability sQ).toMeasure)
        (Set.ext fun x => iff_of_eq (congrArg (· ∈ B) ((iso.slice sQ).symm_apply_apply x)))
    rw [← h2]
    exact congrArg (Measure.map (iso.slice sQ).symm) (hmp sQ)
  -- `e` carries them to the backward kernels of `x₁`
  have hkey : ∀ s : (L.limit.times ∩ Iio (x₁.time : ℝ) : Set ℝ),
      ((P.conjugate.probability ⟨s, hA (pastTimes_Iio_subset_Iic _ s.2)⟩).toMeasure).map
        (e.slice s) = L.flow.kernel ⟨s, s.2.1⟩ x₁.time (le_of_lt s.2.2) x₁.point := by
    intro s
    let sQ : Q.times := ⟨s, s.2⟩
    have hval := L.flow.isometry_pointedPastPair_slice x₁.time x₁.point sQ
    ext B hB
    refine (Measure.map_apply (e.slice s).continuous.measurable hB).trans ?_
    refine Eq.trans ?_ (congrArg (fun m => m B)
      (L.flow.map_pointedPastPair_probability x₁.time x₁.point sQ))
    refine Eq.trans ?_ (Measure.map_apply hval.continuous.measurable hB).symm
    refine Eq.trans ?_ (congrArg (fun m => m (Subtype.val ⁻¹' B)) (hQP sQ)).symm
    refine Eq.trans ?_ (Measure.map_apply (iso.slice sQ).symm.continuous.measurable
      (hval.continuous.measurable hB)).symm
    rfl
  -- kernels of `𝒳'` to a base before `T` are carried by `e` to those of `ι`
  have hKP1 : ∀ (u : Finf.SpaceTime) (b' : (L.limit.times ∩ Iic (x₁.time : ℝ) : Set ℝ))
      (hbT : (b' : ℝ) < x₁.time) (h : b' ≤ u.time)
      (h' : (⟨b', b'.2.1⟩ : L.limit.times) ≤ (ι u).time),
      (Finf.kernelProbability b' u.time h u.point).map (e.slice ⟨b', b'.2.1, hbT⟩) =
        L.flow.kernelProbability ⟨b', b'.2.1⟩ (ι u).time h' (ι u).point := by
    rintro u ⟨b, hbm⟩ hbT h h'
    by_cases hu : (u.time : ℝ) < x₁.time
    · have hk := e.map_kernelProbability ⟨b, hbm.1, hbT⟩ ⟨u.time, u.time.2.1, hu⟩ h u.point
      revert h'
      rw [hιe u hu]
      intro h'
      exact hk
    · revert h'
      rw [hιn u hu]
      intro h'
      obtain ⟨⟨ut, hut⟩, up⟩ := u
      have hutT : ut = x₁.time := le_antisymm (mem_Iic.1 hut.2) (not_lt.1 hu)
      subst hutT
      apply Subtype.ext
      have h1 := ConjugateHeatFlow.probability_eq_kernel_of_subsingleton (s := ⟨b, hA hbm⟩)
        (t := ⟨x₁.time, hA hut⟩) P.conjugate h up
      exact (congrArg (Measure.map (e.slice ⟨b, hbm.1, hbT⟩)) h1.symm).trans
        (hkey ⟨b, hbm.1, hbT⟩)
  have hKP2 : ∀ (u v : Finf.SpaceTime) (b : L.limit.times)
      (b' : (L.limit.times ∩ Iic (x₁.time : ℝ) : Set ℝ)) (hbb : (b : ℝ) = b')
      (hbT : (b' : ℝ) < x₁.time) (h₁ : b' ≤ u.time) (h₂ : b' ≤ v.time)
      (h₁' : b ≤ (ι u).time) (h₂' : b ≤ (ι v).time),
      wassersteinOnePrimal (L.flow.kernelProbability b (ι u).time h₁' (ι u).point)
          (L.flow.kernelProbability b (ι v).time h₂' (ι v).point) =
        wassersteinOnePrimal (Finf.kernelProbability b' u.time h₁ u.point)
          (Finf.kernelProbability b' v.time h₂ v.point) := by
    rintro u v ⟨b, hbm⟩ ⟨b'', hb'm⟩ hbb hbT h₁ h₂ h₁' h₂'
    change b = b'' at hbb
    subst hbb
    rw [← hKP1 u ⟨b, hb'm⟩ hbT h₁ h₁', ← hKP1 v ⟨b, hb'm⟩ hbT h₂ h₂']
    exact wassersteinOnePrimal_map_eq _ _ (e.slice ⟨b, hb'm.1, hbT⟩).isometry
  refine ⟨Finf, pinf, e, ι, ?_, hιe, ?_, ?_, hιt, hιn _ (lt_irrefl _), ?_, ?_⟩
  · -- `e` carries `ν_{x'}` to `ν_{x₁}`
    refine ConjugateHeatFlow.ext _ fun s => Subtype.ext ?_
    exact (FlowIsometry.mapConjugateHeatFlow_probability e _ s).trans
      ((congrArg (Measure.map (e.slice s)) (hνP ⟨s, pastTimes_Iio_subset_Iic _ s.2⟩)).trans
        (hkey s))
  · -- `H_n`-concentration
    have hQ : Q.flow.IsHConcentrated (bamlerHn n) :=
      IsHConcentrated.restrict _ L.hConcentrated.supportFlow inter_subset_left
    have hvar : ∀ t : Q.times, Q.conjugate.variance t ≤
        ENNReal.ofReal ((bamlerHn n : ℝ) * ((x₁.time : ℝ) - t)) := by
      intro t
      have h := L.hConcentrated ⟨t, t.2.1⟩ x₁.time (le_of_lt t.2.2) x₁.point x₁.point
      rw [edist_self, zero_pow two_ne_zero, zero_add] at h
      have hm := metricVariance_map_isometry (Q.conjugate.probability t).toMeasure
        (Q.conjugate.probability t).toMeasure
        (L.flow.isometry_pointedPastPair_slice x₁.time x₁.point t)
      have hk := congrArg (fun m => MeasureTheory.metricVariance m m)
        (L.flow.map_pointedPastPair_probability x₁.time x₁.point t)
      exact (hm.symm.trans hk).trans_le h
    exact IsHConcentrated.restrict _ ((hconc _).2 ⟨hQ, hvar⟩) hA
  · -- full support
    intro s
    rw [hνP s]
    exact P.fullSupport ⟨s, hA s.2⟩
  · -- parabolic neighbourhoods
    intro w A Tm Tp hb hb'
    ext y
    simp only [mem_preimage, parabolicNeighborhood, mem_ofPred_eq]
    have hbw : ((⟨((ι w).time : ℝ) - Tm, hb'⟩ : L.limit.times) : ℝ) =
        ((⟨(w.time : ℝ) - Tm, hb⟩ : (L.limit.times ∩ Iic (x₁.time : ℝ) : Set ℝ)) : ℝ) := by
      simp [hιt w]
    by_cases hs : (w.time : ℝ) - Tm < x₁.time
    · constructor
      · rintro ⟨hy', hup, hW'⟩
        have hy : (⟨(w.time : ℝ) - Tm, hb⟩ : (L.limit.times ∩ Iic (x₁.time : ℝ) : Set ℝ)) ≤
            y.time := by
          have h0 : ((ι w).time : ℝ) - Tm ≤ (ι y).time := hy'
          rw [hιt w, hιt y] at h0
          exact h0
        rw [hιt w, hιt y] at hup
        exact ⟨hy, hup, (hKP2 w y ⟨_, hb'⟩ ⟨_, hb⟩ hbw hs (sub_le_self _ Tm.coe_nonneg) hy
          (sub_le_self _ Tm.coe_nonneg) hy').symm.trans_lt hW'⟩
      · rintro ⟨hy, hup, hW'⟩
        have hy' : (⟨((ι w).time : ℝ) - Tm, hb'⟩ : L.limit.times) ≤ (ι y).time := by
          change ((ι w).time : ℝ) - Tm ≤ (ι y).time
          rw [hιt w, hιt y]
          exact hy
        refine ⟨hy', by rw [hιt w, hιt y]; exact hup, ?_⟩
        exact (hKP2 w y ⟨_, hb'⟩ ⟨_, hb⟩ hbw hs (sub_le_self _ Tm.coe_nonneg) hy
          (sub_le_self _ Tm.coe_nonneg) hy').trans_lt hW'
    · have hbT : (w.time : ℝ) - Tm = x₁.time := le_antisymm hb.2 (not_lt.1 hs)
      have hwT : (w.time : ℝ) = x₁.time :=
        le_antisymm (mem_Iic.1 w.time.2.2) (by linarith [Tm.coe_nonneg])
      have hsame : ∀ u : Finf.SpaceTime, (u.time : ℝ) = x₁.time → u = w := by
        intro u hu
        obtain ⟨wt, wp⟩ := w
        obtain ⟨ut, up⟩ := u
        have hwt : wt = tT := Subtype.ext hwT
        have hut : ut = tT := Subtype.ext hu
        subst hwt hut
        rw [Subsingleton.elim wp up]
      have hyT : ∀ (_ : ((w.time : ℝ) - Tm) ≤ y.time), y = w := fun hy =>
        hsame y (le_antisymm (mem_Iic.1 y.time.2.2) (by linarith))
      constructor
      · rintro ⟨hy', hup, hW'⟩
        have hy : ((w.time : ℝ) - Tm) ≤ y.time := by
          have h0 : ((ι w).time : ℝ) - Tm ≤ (ι y).time := hy'
          rw [hιt w, hιt y] at h0
          exact h0
        obtain rfl := hyT hy
        rw [wassersteinOnePrimal_self] at hW'
        exact ⟨hy, by linarith [Tp.coe_nonneg], by rw [wassersteinOnePrimal_self]; exact hW'⟩
      · rintro ⟨hy, hup, hW'⟩
        obtain rfl := hyT hy
        rw [wassersteinOnePrimal_self] at hW'
        exact ⟨sub_le_self _ Tm.coe_nonneg, by linarith [Tp.coe_nonneg],
          by rw [wassersteinOnePrimal_self]; exact hW'⟩
  · -- onto the times before `T`
    rintro ⟨⟨zt, hzt⟩, zp⟩ hz
    refine ⟨⟨⟨zt, hzt, mem_Iic.2 hz.le⟩, (e.slice ⟨zt, hzt, hz⟩).symm zp⟩, ?_⟩
    rw [hιe _ hz]
    exact congrArg (fun p => (⟨⟨zt, hzt⟩, p⟩ : L.flow.SpaceTime))
      ((e.slice ⟨zt, hzt, hz⟩).apply_symm_apply zp)

end RicciFlow.Bamler.Structure
