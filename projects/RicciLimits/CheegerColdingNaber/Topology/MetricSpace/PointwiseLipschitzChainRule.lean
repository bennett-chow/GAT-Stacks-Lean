/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The derivative coefficient in the chain rule for upper pointwise slopes. -/
noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology

/-- A derivative at the actual image point bounds the upper slope of a
composition, with the exact derivative coefficient. -/
theorem HasDerivAt.pointwiseLipschitz_comp_le
    {X : Type*} [MetricSpace X] {F : X → ℝ} {A : ℝ≥0}
    (hF : LipschitzWith A F) {ψ : ℝ → ℝ} {d : ℝ} {x : X}
    (hψ : HasDerivAt ψ d (F x)) :
    pointwiseLipschitz (ψ ∘ F) x ≤
      ENNReal.ofReal (|d| * (pointwiseLipschitz F x).toReal) := by
  let a := (pointwiseLipschitz F x).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb (ε : ℝ) (hε : 0 < ε) : pointwiseLipschitz (ψ ∘ F) x ≤
      ENNReal.ofReal ((|d| + ε) * (a + ε)) := by
    have hev := hF.continuous.continuousAt.tendsto.eventually (hψ.isLittleO.def hε)
    obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨s, hs, hFs⟩ := hF.exists_local_bound_of_pointwise_lt x
      (show (pointwiseLipschitz F x).toReal < a + ε by dsimp only [a]; linarith)
    apply pointwiseLipschitz_le_of_local_bound _ _ (by positivity) (lt_min hr hs)
    intro y hy
    have hrem := hloc (show dist y x < r by
      simpa only [dist_comm] using hy.trans_le (min_le_left r s))
    have hlin : dist (ψ (F x)) (ψ (F y)) ≤ (|d| + ε) * dist (F x) (F y) := by
      have ht := norm_add_le (ψ (F y) - ψ (F x) - (F y - F x) * d) ((F y - F x) * d)
      simp only [sub_add_cancel, norm_mul, Real.norm_eq_abs, smul_eq_mul] at ht hrem
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (ψ (F x)), abs_sub_comm (F x)]
      nlinarith
    exact hlin.trans ((mul_le_mul_of_nonneg_left
      (hFs y (hy.trans_le (min_le_right r s))) (by positivity)).trans_eq (by ring))
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ((|d| + ε) * (a + ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (|d| * a))) := by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal ((|d| + ε) * (a + ε))) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id))
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact ge_of_tendsto ht (he.mono fun ε hε => hb ε hε)
