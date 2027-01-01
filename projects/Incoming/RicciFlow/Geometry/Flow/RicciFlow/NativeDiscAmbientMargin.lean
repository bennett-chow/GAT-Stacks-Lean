/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviMargin

/-! # Comparison in the normalized affine hyperplane -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Local affine ambient comparison on normalized lifts.
Strictness is needed only in directions tangent to the chart.
The derivative of the lift may have an arbitrary kernel. -/
def nativeDiscAmbientMarginContract : Prop :=
  ∀ {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype β]
    (Z : E → β → ℂ) (k : β) (P : (β → ℂ) → ℝ) (U : Set E) (x : E),
    IsOpen U → x ∈ U → AnalyticOnNhd ℂ Z U → (∀ z ∈ U, Z z k = 1) →
    (∀ z ∈ U, ContDiffAt ℝ 2 P (Z z)) →
    (∀ w, w k = 0 → w ≠ 0 → 0 < nativeDiscLevi P (Z x) w) →
    ∃ (V : Set E) (r : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < r ∧
      ∀ c ∈ Ioc (0 : ℝ) r, ∀ z ∈ V, ∀ v,
        c * nativeDiscLevi (fun y => Real.log (∑ l, ‖Z y l‖ ^ 2)) z v ≤
          nativeDiscLevi (P ∘ Z) z v

variable {E β : Type*} [NormedAddCommGroup E] [Fintype β]

private lemma ambient_levi_continuous (Z : E → β → ℂ) (P : (β → ℂ) → ℝ)
    (x : E) (w : β → ℂ) (hz : ContinuousAt Z x) (hp : ContDiffAt ℝ 2 P (Z x)) :
    ContinuousAt (fun p : (E × ℝ) × (β → ℂ) => nativeDiscLevi P (Z p.1.1) p.2)
      ((x, (0 : ℝ)), w) := by
  have hc := ((hp.fderiv_right (m := 1) (by decide)).fderiv_right
    (m := 0) (by decide)).continuousAt
  have ht : ContinuousAt (fun p : (E × ℝ) × (β → ℂ) => p.1.1) ((x, (0 : ℝ)), w) :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hv : ContinuousAt (fun p : (E × ℝ) × (β → ℂ) => p.2) ((x, (0 : ℝ)), w) :=
    continuous_snd.continuousAt
  have hi := hv.const_smul Complex.I
  have hk := hc.comp_of_eq (hz.comp_of_eq ht rfl) rfl
  exact (((hk.clm_apply hv).clm_apply hv).add ((hk.clm_apply hi).clm_apply hi)).div_const 2

private lemma ambient_line_bound (k : β) (P Q : (β → ℂ) → ℝ) (y : β → ℂ) (c : ℝ)
    (h : ∀ w ∈ sphere (0 : β → ℂ) 1, w k = 0 →
      c * nativeDiscLevi Q y w < nativeDiscLevi P y w)
    (w : β → ℂ) (hw : w k = 0) : c * nativeDiscLevi Q y w ≤ nativeDiscLevi P y w := by
  by_cases he : w = 0
  · simp [he, nativeDiscLevi]
  let a : ℂ := (‖w‖ : ℂ)⁻¹
  have hn : ‖a‖ = ‖w‖⁻¹ := by simp [a]
  have hs : a • w ∈ sphere (0 : β → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hn, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  have hm := h _ hs (by simp [hw])
  rw [native_disc_scale, native_disc_scale, mul_left_comm] at hm
  exact le_of_mul_le_mul_left hm.le (by rw [hn]; positivity)

/-- Work on the compact sphere in the affine tangent
hyperplane, then apply the possibly singular pullback. -/
theorem native_disc_ambient_margin : nativeDiscAmbientMarginContract := by
  intro E β _ _ _ Z k P U x ho hx hz h₁ hp hpos
  let Q := fun y : β → ℂ => Real.log (∑ i, ‖y i‖ ^ 2)
  have hq (z) (h : z ∈ U) : ContDiffAt ℝ 2 Q (Z z) :=
    (native_disc_log_sum (fun i (y : β → ℂ) => y i) (Z z)
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) i).contDiff.contDiffAt)
      ⟨k, fun ht => one_ne_zero ((h₁ z h).symm.trans ht)⟩).1
  let K := sphere (0 : β → ℂ) 1 ∩ {w | w k = 0}
  have hk : IsCompact K :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply k) continuous_const)
  let A := {p : (E × ℝ) × (β → ℂ) |
    p.1.2 * nativeDiscLevi Q (Z p.1.1) p.2 < nativeDiscLevi P (Z p.1.1) p.2}
  have hsub : {(x, (0 : ℝ))} ×ˢ K ⊆ interior A := by
    rintro ⟨p, w⟩ ⟨(rfl : p = (x, (0 : ℝ))), hw⟩
    have hc := (hz x hx).continuousAt
    have hL := (continuous_snd.comp continuous_fst).continuousAt.mul
      (ambient_levi_continuous Z Q x w hc (hq x hx))
    apply mem_interior_iff_mem_nhds.mpr
    apply hL.eventually_lt (ambient_levi_continuous Z P x w hc (hp x hx))
    simpa using hpos w hw.2 (Metric.ne_of_mem_sphere hw.1 one_ne_zero)
  obtain ⟨V, W, hV, _, hi, hj, ht⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hsub
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hV _ (hi (mem_singleton _))
  refine ⟨ball x r ∩ U, r / 2, isOpen_ball.inter ho, ⟨mem_ball_self hr, hx⟩,
    inter_subset_right, half_pos hr, ?_⟩
  intro c hcr z hz' v
  have hm : (z, c) ∈ ball (x, (0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hz'.1, ?_⟩
    simpa [Real.dist_eq, abs_of_pos hcr.1] using hcr.2.trans_lt (half_lt_self hr)
  have ha := hz z hz'.2
  change c * nativeDiscLevi (Q ∘ Z) z v ≤ _
  rw [(native_disc_pullback Z Q z ha.contDiffAt (hq z hz'.2)).2,
    (native_disc_pullback Z P z ha.contDiffAt (hp z hz'.2)).2]
  apply ambient_line_bound k
  · intro w hw hw'
    change ((z, c), w) ∈ A
    exact interior_subset (ht (show ((z, c), w) ∈ V ×ˢ W from ⟨hs hm, hj ⟨hw, hw'⟩⟩))
  · let π₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) k
    have he : π₀ ∘ Z =ᶠ[𝓝 z] Function.const E (1 : ℂ) :=
      (ho.eventually_mem hz'.2).mono (fun y hy => h₁ y hy)
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp z π₀.differentiableAt ha.differentiableAt, π₀.fderiv, fderiv_const] at hd
    exact DFunLike.congr_fun hd v

end DifferentialGeometry.PDE.RicciFlow
end
