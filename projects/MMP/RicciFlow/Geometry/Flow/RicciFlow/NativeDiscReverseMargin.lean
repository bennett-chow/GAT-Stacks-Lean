/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogAtlas

/-! # The reverse comparison on a normalized affine chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter DifferentialGeometry.ComplexDifferential
open scoped _root_.Topology ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

open _root_.Metric

/-- Bound the prescribed ambient potential by the normalized
logarithm after holomorphic pullback, allowing a kernel. -/
def nativeDiscReverseMarginContract : Prop :=
  ∀ {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype β]
    (Z : E → β → ℂ) (k : β) (P : (β → ℂ) → ℝ) (U : Set E) (x : E),
    IsOpen U → x ∈ U → AnalyticOnNhd ℂ Z U → (∀ z ∈ U, Z z k = 1) →
    (∀ z ∈ U, ContDiffAt ℝ 2 P (Z z)) →
    ∃ (V : Set E) (r : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < r ∧
      ∀ c ∈ Ioc (0 : ℝ) r, ∀ z ∈ V, ∀ v,
        c * nativeDiscLevi (P ∘ Z) z v ≤
          nativeDiscLevi (fun y => Real.log (∑ l, ‖Z y l‖ ^ 2)) z v

open private ambient_levi_continuous ambient_line_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAmbientMargin

private lemma log_strict {β : Type*} [Fintype β] (z w : β → ℂ) (k : β)
    (hz : z k = 1) (hw : w k = 0) (hn : w ≠ 0) :
    0 < nativeDiscLevi (fun y : β → ℂ => Real.log (∑ i, ‖y i‖ ^ 2)) z w := by
  have hp (v : β → ℂ) (h : v ≠ 0) : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have h₁ : 0 < ‖v i‖ := norm_pos_iff.mpr hi
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have h₀ : z ≠ 0 := fun h => one_ne_zero (hz.symm.trans (congrFun h k))
  have hl := (native_disc_normalized_levi z w (hp z h₀)).2 k hz hw
  exact pos_of_mul_pos_right ((mul_pos zero_lt_two (hp w hn)).trans_le hl) (sq_nonneg _)

/-- The Fubini–Study logarithm is strictly positive along the
normalized hyperplane. Compare there before applying the derivative. -/
theorem native_disc_reverse_margin : nativeDiscReverseMarginContract := by
  intro E β _ _ _ Z k P U x ho hx hz h₁ hp
  let Q := fun y : β → ℂ => Real.log (∑ i, ‖y i‖ ^ 2)
  have hq (z) (h : z ∈ U) : ContDiffAt ℝ 2 Q (Z z) :=
    (native_disc_log_sum (fun i (y : β → ℂ) => y i) (Z z)
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) i).contDiff.contDiffAt)
      ⟨k, fun ht => one_ne_zero ((h₁ z h).symm.trans ht)⟩).1
  let K := sphere (0 : β → ℂ) 1 ∩ {w | w k = 0}
  have hk : IsCompact K :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply k) continuous_const)
  let A := {p : (E × ℝ) × (β → ℂ) |
    p.1.2 * nativeDiscLevi P (Z p.1.1) p.2 < nativeDiscLevi Q (Z p.1.1) p.2}
  have hsub : {(x, (0 : ℝ))} ×ˢ K ⊆ interior A := by
    rintro ⟨p, w⟩ ⟨(rfl : p = (x, (0 : ℝ))), hw⟩
    have hc := (hz x hx).continuousAt
    have hL := (continuous_snd.comp continuous_fst).continuousAt.mul
      (ambient_levi_continuous Z P x w hc (hp x hx))
    apply mem_interior_iff_mem_nhds.mpr
    apply hL.eventually_lt (ambient_levi_continuous Z Q x w hc (hq x hx))
    simpa [Q] using log_strict (Z x) w k (h₁ x hx) hw.2
      (Metric.ne_of_mem_sphere hw.1 one_ne_zero)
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
  change c * nativeDiscLevi (P ∘ Z) z v ≤ nativeDiscLevi (Q ∘ Z) z v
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
