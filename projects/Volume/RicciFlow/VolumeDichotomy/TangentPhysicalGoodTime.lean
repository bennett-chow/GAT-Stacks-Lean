/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentStandardFamily
import RicciFlow.VolumeDichotomy.TangentRebasedPair

/-! One retained tangent time whose actual physical source times are all good.
The clock is b+s/c², with the same scales as the genuine based rescalings.
This permits exceptional-time exclusion without choosing a smooth source
slice in advance or assuming timewise convergence. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Every strictly negative time is an actual source time of a native based
rescaling of a full ancient flow. The terminal pole time remains excluded. -/
theorem standardTangentFamily_source_mem_times
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    {s : ℝ} (hs : s < 0) (n : ℕ) : s ∈ (standardTangentFamily G z Q scale (some n)).times := by
  change (s-(-((scale n : ℝ)^2*0)))/(scale n : ℝ)^2 ∈ Iic (0 : ℝ) ∩ Iio 0
  simp only [mul_zero,neg_zero,sub_zero,mem_inter_iff,mem_Iic,mem_Iio]
  have hdiv : s/(scale n : ℝ)^2 < 0 := div_neg_of_neg_of_pos hs (sq_scale_pos (c := scale n))
  exact ⟨hdiv.le,hdiv⟩

/-- Native tangent convergence admits one negative retained time and a strict
subsequence for which every physical source slice is good. Goodness is only
an a.e. statement in the ORIGINAL physical clock. -/
theorem exists_physical_good_tangent_time
    {h b : ℝ} (hb : b < h) (G : MetricFlow.{u} (Iic (0 : ℝ)))
    (z : G.Slice ⟨0, by simp⟩) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hQtimes : Q.times = Iic 0) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (hQ : G.IsTangentFlowAlong ⟨0, by simp⟩ z Q scale)
    (good : Set ℝ) (hgood : volume (Iio h \ good) = 0) :
    ∃ C : Correspondence.{u, u} (fun o => (standardTangentFamily G z Q scale o).flow) (Iic 0),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ s : ℝ, s ∈ Ioo (-2) (-1) ∧ s < 0 ∧
        (∀ o : Option ℕ, s ∈ (standardTangentFamily G z Q scale (o.map κ)).times) ∧
        (∀ n, b+s/(scale (κ n) : ℝ)^2 ∈ good) ∧
        Tendsto (fun n => b+s/(scale (κ n) : ℝ)^2) atTop (𝓝 b) ∧
        ConvergesWithinOnCompacts
          (fun o : Option ℕ => standardTangentFamily G z Q scale (o.map κ))
          (C.reindex (Option.map κ)) {s} := by
  obtain ⟨C,hCc,hCs,_,hn⟩ := exists_standardTangentFamily_convergence G z Q scale hQ
  obtain ⟨κ,hκ,s,hsi,hs,havoid,hconv⟩ := exists_negative_retained_parabolic_good_time
    (standardTangentFamily G z Q scale) C ordConnected_Iic hn
    (fun _ => Iio h) (fun _ => good) scale (fun n => -((scale n : ℝ)^2*b))
    (fun _ => hgood) (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) ≤ 0)
    (fun _ ht => ht.2.le.trans (by norm_num))
  refine ⟨C,hCc,hCs,κ,hκ,s,hsi,hs,?_,?_,?_,hconv⟩
  · intro o
    cases o with
    | none => change s ∈ Q.times; rw [hQtimes]; exact hs.le
    | some n => exact standardTangentFamily_source_mem_times G z Q scale hs (κ n)
  · intro n
    have hdom : s ∈ parabolicTimes (Iio h) (scale (κ n)) (-((scale (κ n) : ℝ)^2*b)) := by
      change (s-(-((scale (κ n) : ℝ)^2*b)))/(scale (κ n) : ℝ)^2 < h
      rw [normalizedPast_old_time]
      have hd := div_neg_of_neg_of_pos hs (sq_scale_pos (c := scale (κ n)))
      linarith
    simpa only [normalizedPast_old_time] using havoid (κ n) hdom
  · have hp : Tendsto (fun n => (scale (κ n) : ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (hscale.comp hκ.tendsto_atTop)
    have ht := hp.const_div_atTop s
    simpa only [add_zero] using tendsto_const_nhds.add ht

end RicciFlow.VolumeDichotomy
