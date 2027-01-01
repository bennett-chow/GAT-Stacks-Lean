/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlopeLocality
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Local perturbation estimates for the actual norm-minimal relaxed slopes. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- The pointwise difference between two minimal relaxed slopes is bounded
by any relaxed slope of the difference of their functions. -/
theorem IsMinimalRelaxedSlope.ae_abs_sub_le {f g u v h : Lp ℝ 2 μ}
    (hf : IsMinimalRelaxedSlope μ f g) (hu : IsMinimalRelaxedSlope μ u v)
    (hd : IsRelaxedSlope μ (f - u) h) : ∀ᵐ x ∂μ, |g x - v x| ≤ h x := by
  have hfg : IsRelaxedSlope μ f (h + v) := by
    simpa only [sub_add_cancel] using hd.add hu.1
  have hneg : IsRelaxedSlope μ (u - f) h := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_smul, neg_sub] using hd.smul (-1)
  have huv : IsRelaxedSlope μ u (h + g) := by
    simpa only [sub_add_cancel] using hneg.add hf.1
  filter_upwards [hf.ae_le hfg, hu.ae_le huv, Lp.coeFn_add h v, Lp.coeFn_add h g]
    with x hx hy h1 h2
  simp only [h1, h2, Pi.add_apply] at hx hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A Lipschitz perturbation on a set controls the difference of the actual
minimal relaxed slopes almost everywhere on that same set. The set need not
be open, and the perturbation is extended without increasing its Lipschitz bound. -/
theorem IsMinimalRelaxedSlope.ae_abs_sub_le_of_lipschitzOn
    {f g u v : Lp ℝ 2 μ}
    (hf : IsMinimalRelaxedSlope μ f g) (hu : IsMinimalRelaxedSlope μ u v)
    {F G : X → ℝ} (hF : f =ᵐ[μ] F) (hG : u =ᵐ[μ] G)
    {s : Set X} {K : ℝ≥0} (hLip : LipschitzOnWith K (fun x => F x - G x) s) :
    ∀ᵐ x ∂μ, x ∈ s → |g x - v x| ≤ K := by
  obtain ⟨H, hH, hEq⟩ := hLip.extend_real
  let HC : C(X, ℝ) := ⟨H, hH.continuous⟩
  let h := ContinuousMap.toLp 2 μ ℝ HC
  let c : Lp ℝ 2 μ := (memLp_const (K : ℝ)).toLp (fun _ : X => (K : ℝ))
  have hc : IsRelaxedSlope μ h c := by
    apply subset_closure
    refine ⟨H, K, hH, ?_, ?_⟩
    · exact (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) HC).symm
    · filter_upwards [(memLp_const (K : ℝ)).coeFn_toLp (μ := μ) (p := 2)] with x hx
      change c x = K at hx
      rw [hx]
      exact hH.pointwiseLipschitz_toReal_le x
  let dh : relaxedSlopeDomain μ := ⟨h, ⟨c, hc⟩⟩
  let qh := minimalRelaxedSlope μ dh
  have hqh := isMinimalRelaxedSlope_minimalRelaxedSlope μ dh
  change IsMinimalRelaxedSlope μ h qh at hqh
  have hneg : IsRelaxedSlope μ (-u) v := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_smul] using hu.1.smul (-1)
  have hd : IsRelaxedSlope μ (f - u) (g + v) := by
    simpa only [sub_eq_add_neg] using hf.1.add hneg
  let dd : relaxedSlopeDomain μ := ⟨f - u, ⟨g + v, hd⟩⟩
  let qd := minimalRelaxedSlope μ dd
  have hqd := isMinimalRelaxedSlope_minimalRelaxedSlope μ dd
  change IsMinimalRelaxedSlope μ (f - u) qd at hqd
  filter_upwards [hf.ae_abs_sub_le hu hqd.1, hqd.ae_eq_on_agreement hqh,
    hqh.ae_le hc, hF, hG, Lp.coeFn_sub f u,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) HC,
    (memLp_const (K : ℝ)).coeFn_toLp (μ := μ) (p := 2)]
    with x hb hag hbound hf' hu' hd' hh' hc'
  intro hx
  have heq : (f - u) x = h x := by
    change h x = H x at hh'
    rw [hd', Pi.sub_apply, hf', hu', hh']
    exact hEq hx
  have hqq := hag heq
  change c x = K at hc'
  exact hb.trans (hqq.trans_le (hbound.trans_eq hc'))
end MeasureTheory
