/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactConullLimit
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.TangentFlow

/-! # Finite-window compactness for arbitrary ancient blowdowns

The full pointed rescalings on a fixed closed window have a genuine terminal
Dirac law. Bamler II compactness therefore applies with variance parameter
zero, uniformly in the scale and the pole. The extraction retains the terminal
time and produces a concentrated measured limit on the whole window up to a
null set, without prescribing a tangent model.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I)
  (ht : Iic (t : ℝ) ⊆ I) (l : ℝ≥0) [NeZero l]

include ht in
/-- The rescaled closed past of an ancient flow contains each full comparison window. -/
theorem closedWindow_subset_rescaled_domain (T : ℝ) :
    Icc (-T) 0 ⊆ parabolicTimes I l (-((l : ℝ)^2 * (t : ℝ))) := by
  intro s hs
  apply ht
  change (s - -((l : ℝ)^2 * (t : ℝ))) / (l : ℝ)^2 ≤ (t : ℝ)
  apply (div_le_iff₀ (sq_scale_pos (c := l))).mpr
  linarith [hs.2, mul_comm ((l : ℝ)^2) (t : ℝ)]

/-- Closed physical time window before imposing the pointed support. -/
abbrev closedBlowdownFlow (T : ℝ) : MetricFlow.{u} (Icc (-T) 0) :=
  (F.parabolicRescale l (-((l : ℝ)^2 * (t : ℝ)))).restrict
    (closedWindow_subset_rescaled_domain t ht l T)

private theorem window_greatest {T : ℝ} (hT : 0 ≤ T) : IsGreatest (Icc (-T) 0) 0 :=
  ⟨⟨neg_nonpos.mpr hT,le_rfl⟩, fun _ h => h.2⟩

/-- The pole at time zero is the image of the original specified point. -/
def closedBlowdownPole (x : F.Slice t) {T : ℝ} (hT : 0 ≤ T) :
    (closedBlowdownFlow F t ht l T).Slice ⟨0,(window_greatest hT).1⟩ := by
  let u : parabolicTimes I l (-((l : ℝ)^2 * (t : ℝ))) :=
    ⟨0,closedWindow_subset_rescaled_domain t ht l T (window_greatest hT).1⟩
  have hpre : parabolicPreTime u = t := by
    apply Subtype.ext
    change (0 - -((l : ℝ)^2 * (t : ℝ))) / (l : ℝ)^2 = (t : ℝ)
    rw [sub_neg_eq_add,zero_add,mul_div_cancel_left₀ _ (sq_scale_pos (c := l)).ne']
  exact (F.parabolicRescaleEquiv l _ u) (hpre.symm ▸ x)

/-- The measured pair includes the actual support of the backward kernel
and its specified terminal point. -/
abbrev closedBlowdownPair (x : F.Slice t) {T : ℝ} (hT : 0 ≤ T) :
    MetricFlowPair.{u} (Icc (-T) 0) :=
  ofConjugateHeatFlowSupport ((closedBlowdownFlow F t ht l T).conjugateHeatKernelOfGreatest
    (window_greatest hT) (closedBlowdownPole F t ht l x hT))

/-- The estimates entering finite-time compactness hold at all length scales
with the same mass modulus and zero variance at the retained endpoint. -/
theorem closedBlowdownPair_bounds {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (x : F.Slice t) {T : ℝ} (hT : 0 ≤ T) :
    (closedBlowdownPair F t ht l x hT).CompactnessBounds (Icc (-T) 0) H 0 (fun _ => 1) 1 := by
  have hr := (F.isHConcentrated_parabolicRescale_iff l (-((l : ℝ)^2 * (t : ℝ))) H).mpr hF
  have h := hr.restrict _ (closedWindow_subset_rescaled_domain t ht l T)
  exact compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    (window_greatest hT) (closedBlowdownPole F t ht l x hT) Subset.rfl h zero_le_one
    (fun _ _ => le_rfl)

omit l [NeZero l] in
/-- A full-support probability of zero variance detects an actual singleton
slice, including the retained vertex of a blowdown. -/
theorem hasSingletonSlice_of_zero_variance {K : Set ℝ} (Q : MetricFlowPair.{u} K) (s : Q.times)
    (hv : Q.conjugate.variance s = 0) : Q.HasSingletonSlice s := by
  let μ := (Q.conjugate.probability s : Measure (Q.flow.Slice s))
  obtain ⟨p,hp⟩ := exists_metricVariance_dirac_le μ
  have hzero : metricVariance (Measure.dirac p) μ = 0 := le_antisymm (hp.trans_eq hv) bot_le
  have he := (metricVariance_dirac_eq_zero_iff μ p).mp hzero
  have hall : μ.support = univ := Q.fullSupport s
  have hs : μ.support ⊆ {p} := by
    rw [he]
    exact Measure.support_subset_of_isClosed isClosed_singleton
      ((mem_ae_dirac_iff (measurableSet_singleton p)).mpr rfl)
  rw [hall] at hs
  exact ⟨s.2,⟨fun x y => (mem_singleton_iff.mp (hs (mem_univ x))).trans
    (mem_singleton_iff.mp (hs (mem_univ y))).symm⟩⟩

omit l [NeZero l] in
/-- Every length-scale sequence in the original ancient source has a measured
limit on a prescribed closed window after extraction. The correspondence
simultaneously retains any prescribed countable set of times, and the same
limit obeys the variance bound from the actual terminal pole. -/
theorem exists_closedBlowdownWindow_limit {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (x : F.Slice t) (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)] {T : ℝ} (hT : 0 < T)
    {S : Set ℝ} (hS : S.Countable) (hSI : S ⊆ Icc (-T) 0) :
    let P := fun n => closedBlowdownPair F t ht (l n) x hT.le
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : MetricFlowPair.{u} (Icc (-T) 0),
      Q.HasSingletonSlice 0 ∧ S ⊆ Q.times ∧ Q.flow.IsHConcentrated H ∧
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ))) ∧
      ∃ C : Correspondence.{u,u} (fun o => (sequenceFamily (P ∘ σ) Q o).flow) (Icc (-T) 0),
        ConvergesWithin (sequenceFamily (P ∘ σ) Q) C ∅ := by
  let P := fun n => closedBlowdownPair F t ht (l n) x hT.le
  let S' := insert 0 S
  have hS' : S'.Countable := hS.insert _
  have hSI' : S' ⊆ Icc (-T) 0 := insert_subset (window_greatest hT.le).1 hSI
  obtain ⟨σ,hσ,D,_,_,_,_,K,_,_,_,hSK,Q,hQt,hQ,hvar,_,C,_,_,_,_,hconv⟩ :=
    exists_conull_subsequence_limit_with_mean_of_full_bounds ordConnected_Icc bddAbove_Icc
      (measure_Icc_lt_top.ne) hS' hSI' zero_lt_one (fun _ _ => zero_lt_one) P
      (fun n => closedBlowdownPair_bounds F t ht (l n) hF x hT.le)
  have hSQ : S' ⊆ Q.times := fun y hy => hQt ▸ hSK (Or.inl hy)
  have hvariance (v : Q.times) : Q.conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ)) := by
    simpa only [(window_greatest hT.le).csSup_eq,NNReal.coe_zero,zero_mul,zero_add,zero_sub] using
      hvar v
  let v₀ : Q.times := ⟨0,hSQ (mem_insert _ _)⟩
  have hzero : Q.conjugate.variance v₀ = 0 := bot_unique (by simpa [v₀] using hvariance v₀)
  refine ⟨σ,hσ,Q,hasSingletonSlice_of_zero_variance Q v₀ hzero,
    fun _ hy => hSQ (mem_insert_of_mem _ hy),hQ,hvariance,C,?_⟩
  · have hh := hconv 0
    refine ⟨hh.1, Eventually.of_forall (fun _ => empty_subset _), ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh.2.2
      (Eventually.of_forall fun _ => bot_le)
    exact Eventually.of_forall fun _ => C.fDistanceWithin_mono_retained (empty_subset _)

end BryantBlueprint.SphericalEnd
