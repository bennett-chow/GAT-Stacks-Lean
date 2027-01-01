/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Covering.Vitali
import RicciFlow.Geometry.Flow.RicciFlow.NativeRadialBarrier

/-! # A finite covering at a fixed threshold -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Small balls carry a definite cost. Their fourfold dilates
cover the bad set, meet the good set and have radius at most r/2. -/
def nativeDropCoverContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (f : E → ℝ) (x : E) (r K : ℝ), 0 < r → 0 < K → ContinuousOn f (closedBall x (2 * r)) →
    (∀ w ∈ ball x (2 * r), 0 ≤ f w) →
    (∫ w in ball x (2 * r), f w ∂ρ) < K * ρ.real (ball x (r / 8)) →
    ∃ (t : E → ℝ) (I : Finset E),
      (∀ y ∈ I, y ∈ closedBall x r ∧ 0 < t y ∧ 4 * t y ≤ r / 2 ∧
        ∃ z ∈ closedBall y (4 * t y), f z ≤ K) ∧
      (∀ w ∈ closedBall x r, 2 * K ≤ f w → ∃ y ∈ I, w ∈ ball y (4 * t y)) ∧
      K * (∑ y ∈ I, ρ.real (ball y (t y))) ≤ ∫ w in ball x (2 * r), f w ∂ρ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem drop_radius (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (f : E → ℝ) (x : E) (r K : ℝ) (hr : 0 < r) (hk : 0 < K)
    (hc : ContinuousOn f (closedBall x (2 * r))) (hn : ∀ w ∈ ball x (2 * r), 0 ≤ f w)
    (hm : (∫ w in ball x (2 * r), f w ∂ρ) < K * ρ.real (ball x (r / 8)))
    (y : E) (hy : y ∈ closedBall x r) (hb : 2 * K ≤ f y) :
    ∃ t : ℝ, 0 < t ∧ 4 * t ≤ r / 2 ∧ (∃ z ∈ closedBall y (4 * t), f z ≤ K) ∧
      ball y t ⊆ ball x (2 * r) ∧ ∀ w ∈ ball y t, K ≤ f w := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hsub : ball y (r / 8) ⊆ ball x (2 * r) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith only [hr, hz, mem_closedBall.mp hy, dist_triangle z y x]
  have hi : IntegrableOn f (ball x (2 * r)) ρ :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ ball y (r / 8), f w ≤ K := by
    by_contra! h
    refine hm.not_ge ?_
    have he : ρ.real (ball x (r / 8)) = ρ.real (ball y (r / 8)) := by
      rw [Measure.addHaar_real_ball_center ρ x, Measure.addHaar_real_ball_center ρ y]
    rw [he, mul_comm K, ← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrableOn_const measure_ball_ne_top)
      (hi.mono_set hsub) measurableSet_ball (fun p hp => (h p hp).le)).trans
      (setIntegral_mono_set hi ((ae_restrict_mem measurableSet_ball).mono hn)
        (ae_of_all _ fun _ hp => hsub hp))
  let A := closedBall x (2 * r) ∩ f ⁻¹' Iic K
  have hA : IsCompact A := (isCompact_closedBall _ _).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
  have hwA : w ∈ A := ⟨ball_subset_closedBall (hsub hw), hw'⟩
  obtain ⟨z, hz, hzmin⟩ := hA.exists_isMinOn ⟨w, hwA⟩
    (show ContinuousOn (fun p => dist p y) A by fun_prop)
  have ht : dist z y < r / 8 := lt_of_le_of_lt (show dist z y ≤ dist w y from hzmin hwA)
    (mem_ball.mp hw)
  have ht' : 0 < dist z y := dist_pos.mpr (by
    intro he
    have h₁ : f z ≤ K := hz.2
    rw [he] at h₁
    linarith)
  have hs := (ball_subset_ball ht.le).trans hsub
  refine ⟨dist z y, ht', by linarith, ⟨z, mem_closedBall.mpr (by linarith), hz.2⟩, hs, ?_⟩
  intro p hp
  by_contra! h
  exact (mem_ball.mp hp).not_ge
    (hzmin (show p ∈ A from ⟨ball_subset_closedBall (hs hp), h.le⟩))

/-- Choose the nearest point of deficit at most K. A disjoint
subfamily pays for all the dilated balls by a single integral. -/
theorem native_drop_cover : nativeDropCoverContract := by
  classical
  intro E _ _ _ _ _ ρ _ f x r K hr hk hc hn hm
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let A := closedBall x r ∩ f ⁻¹' Ici (2 * K)
  have hc' := hc.mono (closedBall_subset_closedBall (show r ≤ 2 * r by linarith))
  have ha : IsCompact A := (isCompact_closedBall _ _).of_isClosed_subset
    (hc'.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  choose! t ht hb hz hs hp using fun y (hy : y ∈ A) =>
    drop_radius ρ f x r K hr hk hc hn hm y hy.1 hy.2
  obtain ⟨J, hj, hdis, hjcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball A id t r
      (fun y hy => by linarith only [hb y hy, hr]) 4 (by norm_num)
  let W := fun y => ball y (4 * t y)
  have hcov : A ⊆ ⋃ y ∈ J, W y := by
    intro y hy
    obtain ⟨z, hzy, h⟩ := hjcov y hy
    exact mem_iUnion₂.mpr ⟨z, hzy, h (mem_ball_self (ht y hy))⟩
  obtain ⟨I, hi, hi', hI⟩ := ha.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcov
  let F := hi'.toFinset
  have hF : (F : Set E) = I := hi'.coe_toFinset
  have hfa : (F : Set E) ⊆ A := hF ▸ hi.trans hj
  refine ⟨t, F, fun y hy => ⟨(hfa hy).1, ht y (hfa hy), hb y (hfa hy), hz y (hfa hy)⟩,
    ?_, ?_⟩
  · intro w hw hbad
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.mp (hI (show w ∈ A from ⟨hw, hbad⟩))
    exact ⟨y, show y ∈ (F : Set E) by rwa [hF], hwy⟩
  have hsub : (⋃ y ∈ F, ball y (t y)) ⊆ ball x (2 * r) := by
    intro w hw
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.mp hw
    exact hs y (hfa hy) hwy
  have hfd : (F : Set E).PairwiseDisjoint (fun y => ball y (t y)) :=
    fun _ hy _ hw hne => hdis (hi (hF ▸ hy)) (hi (hF ▸ hw)) hne
  have hint : IntegrableOn f (ball x (2 * r)) ρ :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine le_trans ?_ (setIntegral_mono_set hint
    ((ae_restrict_mem measurableSet_ball).mono hn) (ae_of_all _ fun _ h => hsub h))
  rw [integral_biUnion_finset F (fun _ _ => measurableSet_ball) hfd
    (fun y hy => hint.mono_set (hs y (hfa hy))), Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [mul_comm K, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const measure_ball_ne_top)
    (hint.mono_set (hs y (hfa hy))) measurableSet_ball (hp y (hfa hy))

end DifferentialGeometry.PDE.RicciFlow
end
