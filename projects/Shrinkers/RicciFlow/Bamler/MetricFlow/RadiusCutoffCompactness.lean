/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime
/-! # Relative compactness of positive radius cutoffs

A finite center-transport enlargement puts every ambient slice ball in a
P-star neighborhood. Compact positive-radius superlevels then control any
cutoff supported away from radius zero. No smoothness of the cutoff is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ}

/-- Every ambient slice ball fits a finite spatial enlargement of P-star. -/
theorem exists_pos_ball_radius_parabolicNeighborhood (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (x : F.SpaceTime) (m p : ℝ≥0)
    (hb : (x.time : ℝ) - m ∈ I) (t : I)
    (hlo : (x.time : ℝ) - m ≤ t) (hhi : (t : ℝ) ≤ (x.time : ℝ) + p)
    (y : F.Slice t) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ L : ℝ≥0,
      (fun z : F.Slice t => (⟨t, z⟩ : F.SpaceTime)) '' Metric.ball y (L : ℝ) ⊆
        F.parabolicNeighborhood x (A + L) m p hb := by
  let s : I := ⟨(x.time : ℝ) - m, hb⟩
  have hsx : s ≤ x.time := sub_le_self _ m.coe_nonneg
  have hst : s ≤ t := hlo
  obtain ⟨A, hA, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_top_iff_ne_top.mpr
      (F.kernelProbability_wassersteinOnePrimal_ne_top hF s x.time t hsx hst x.point y))
  have hApos : 0 < A := by
    exact ENNReal.coe_pos.mp (zero_le.trans_lt hA)
  have hy : (⟨t, y⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood x A m p hb :=
    ⟨hst, hhi, hA⟩
  refine ⟨A, hApos, ?_⟩
  intro L
  rw [← F.parabolicNeighborhood_zero_time t y L]
  exact F.parabolicNeighborhood_subset_of_mem_of_le ⟨t, y⟩ x L A 0 m 0 p
    (A + L) m p (by simp only [add_comm]; exact le_rfl) (by simp) (by simp)
    (by simp) hb hb hy

/-- Positive cutoffs inherit compact slice closures from radius superlevels. -/
theorem isCompact_closure_positive_cutoff_of_radius_superlevels (F : MetricFlow.{u} I)
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (x : F.SpaceTime)
    (R : F.SpaceTime → ℝ≥0∞)
    (hcompact : ∀ A m θ : ℝ≥0, 0 < θ → ∀ hb : (x.time : ℝ) - m ∈ I,
      ∀ t : ℝ, (x.time : ℝ) - m ≤ t → t < x.time →
        let 𝓢 := F.regularPartSpacetime hI hIn hc
        let V : Set F.regularPart := {q |
          ENNReal.ofReal (θ : ℝ) < R q.val ∧
          q.val ∈ F.parabolicNeighborhood x A m 0 hb ∧ q ∈ 𝓢.slice t}
        IsCompact (closure (((↑) : 𝓢.slice t → F.regularPart) ⁻¹' V)))
    (r : ℝ) (hr : 0 < r) (η : F.SpaceTime → ℝ)
    (hsupport : ∀ z : F.SpaceTime, (z.time : ℝ) < x.time →
      0 < η z → ENNReal.ofReal r ≤ R z) :
    let 𝓢 := F.regularPartSpacetime hI hIn hc
    (∀ A m : ℝ≥0, ∀ hb : (x.time : ℝ) - m ∈ I,
      ∀ t : ℝ, (x.time : ℝ) - m ≤ t → t < x.time →
        IsCompact (closure (((↑) : 𝓢.slice t → F.regularPart) ⁻¹'
          {z | 0 < η z.val ∧ z.val ∈ F.parabolicNeighborhood x A m 0 hb}))) ∧
    ∀ t : I, (t : ℝ) < x.time → ∀ y : F.Slice t, ∀ L : ℝ≥0,
      IsCompact (closure (((↑) : 𝓢.slice (t : ℝ) → F.regularPart) ⁻¹'
        {z | 0 < η z.val ∧ z.val ∈
          (fun w : F.Slice t => (⟨t, w⟩ : F.SpaceTime)) '' Metric.ball y (L : ℝ)})) := by
  let 𝓢 := F.regularPartSpacetime hI hIn hc
  let θ : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hθ : 0 < θ := by change (0 : ℝ) < r / 2; positivity
  have hθr : ENNReal.ofReal (θ : ℝ) < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by change r / 2 < r; linarith)
  have hP (A m : ℝ≥0) (hb : (x.time : ℝ) - m ∈ I)
      (t : ℝ) (hlo : (x.time : ℝ) - m ≤ t) (hhi : t < x.time) :
      IsCompact (closure (((↑) : 𝓢.slice t → F.regularPart) ⁻¹'
        {z | 0 < η z.val ∧ z.val ∈ F.parabolicNeighborhood x A m 0 hb})) := by
    apply (hcompact A m θ hθ hb t hlo hhi).of_isClosed_subset isClosed_closure
    apply closure_mono
    intro z hz
    have ht : ((z.val.val).time : ℝ) = t := z.property
    exact ⟨hθr.trans_le (hsupport z.val.val (ht.trans_lt hhi) hz.1), hz.2, z.property⟩
  refine ⟨hP, ?_⟩
  intro t ht y L
  let m : ℝ≥0 := ⟨(x.time : ℝ) - t, sub_nonneg.mpr ht.le⟩
  have hm : (x.time : ℝ) - m = t := by
    change (x.time : ℝ) - ((x.time : ℝ) - (t : ℝ)) = t
    ring
  have hb : (x.time : ℝ) - m ∈ I := by rw [hm]; exact t.property
  obtain ⟨A, _, hball⟩ := F.exists_pos_ball_radius_parabolicNeighborhood hF x m 0 hb t
    (by rw [hm]) (by simpa only [NNReal.coe_zero, add_zero] using ht.le) y
  apply (hP (A + L) m hb t (by rw [hm]) ht).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro z hz
  exact ⟨hz.1, hball L hz.2⟩

end Bamler.MetricFlow
