/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProof
import DifferentialGeometry.Geometry.Metric.Isometry.FiniteJetBounds

/-! # Child (L) of the jet bound, proved: the pointwise isometry jet bound

The statement is `VtjLocalIsometryJetStatement` (`WeakBckwdsDevVaryingTargetJetBoundProof.lean`).
By continuity the pointwise hypotheses hold with `1/2`, `2` and `(2D)ⁱ` on open neighbourhoods
`U ∋ x`, `V ∋ Φ x` with `Φ(U) ⊆ V`, and `exists_isometry_jet_bound_of_finite_metric_bounds`
(whose constant does not depend on `U`, `V`) applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

namespace VtjJet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nearby forms have nearby diagonals. -/
theorem quad_shift (S T : X →L[ℝ] X →L[ℝ] ℝ) {a : ℝ} (hST : ‖S - T‖ ≤ a) (q : X) :
    |S q q - T q q| ≤ a * ‖q‖ ^ 2 := by
  have h1 := (S - T).le_opNorm₂ q q
  have heq : (S - T) q q = S q q - T q q := by simp
  rw [heq, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h0 : 0 ≤ ‖q‖ * ‖q‖ := by positivity
  calc ‖S - T‖ * ‖q‖ * ‖q‖ = ‖S - T‖ * (‖q‖ * ‖q‖) := by ring
    _ ≤ a * (‖q‖ * ‖q‖) := by gcongr
    _ = a * ‖q‖ ^ 2 := by ring

/-- Near a point, the jets of a smooth map grow by less than `1`. -/
theorem jets_near {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (N : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (N + 1),
      ‖iteratedFDeriv ℝ i f y‖ < ‖iteratedFDeriv ℝ i f x‖ + 1 := by
  refine (eventually_all_finset _).2 fun i _ => ?_
  have hc : ContinuousAt (iteratedFDeriv ℝ i f) x :=
    (hf.iteratedFDeriv_right (m := 0) (i := i)
      (by rw [zero_add]; exact WbdHigherDeriv.nat_le_infty i)).continuousAt
  exact hc.norm.eventually_lt continuousAt_const (lt_add_one _)

/-- Near a point, a smooth field of forms moves by less than `1/4`. -/
theorem form_near {f : X → X →L[ℝ] X →L[ℝ] ℝ} {x : X} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, ‖f y - f x‖ < 1 / 4 := by
  have h := hf.continuousAt.eventually (Metric.ball_mem_nhds (f x) (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [h] with y hy
  rwa [dist_eq_norm] at hy

theorem pow_bound {D : ℝ} (hD : 1 ≤ D) {i : ℕ} (hi : 1 ≤ i) {a : ℝ} (ha : a ≤ D ^ i) :
    a + 1 ≤ (2 * D) ^ i := by
  rw [mul_pow]
  have h1 : (1 : ℝ) ≤ D ^ i := one_le_pow₀ hD
  have h2 : (2 : ℝ) ≤ 2 ^ i := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
  nlinarith

end VtjJet

/-- **Child (L), proved.** -/
theorem vtjLocalIsometryJet : VtjLocalIsometryJetStatement := by
  intro n N D hD
  obtain ⟨M, hM⟩ := MetricIsometry.exists_isometry_jet_bound_of_finite_metric_bounds
    (E0 := EuclideanSpace ℝ (Fin n)) N (2 * D)
  refine ⟨M, ?_⟩
  intro B C Φ x hB hC hΦ hiso hsym hBx hCx hBj hCj r hr1 hrN
  have hinf := WbdHigherDeriv.nat_le_infty
  obtain ⟨sB, hsB, hxsB, hBs⟩ := VttDiff.exists_open (hB.of_le (hinf N))
  obtain ⟨sΦ, hsΦ, hxsΦ, hΦs⟩ := VttDiff.exists_open (hΦ.of_le (hinf (N + 1)))
  obtain ⟨sC, hsC, hxsC, hCs⟩ := VttDiff.exists_open (hC.of_le (hinf N))
  have hCev : ∀ᶠ y in 𝓝 (Φ x), y ∈ sC ∧ ‖C y - C (Φ x)‖ < 1 / 4 ∧
      ∀ i ∈ Finset.range (N + 1),
        ‖iteratedFDeriv ℝ i C y‖ < ‖iteratedFDeriv ℝ i C (Φ x)‖ + 1 :=
    (hsC.eventually_mem hxsC).and ((VtjJet.form_near hC).and (VtjJet.jets_near hC N))
  obtain ⟨V, hVP, hVo, hxV⟩ := eventually_nhds_iff.1 hCev
  have hBev : ∀ᶠ y in 𝓝 x, y ∈ sB ∧ y ∈ sΦ ∧ Φ y ∈ V ∧
      (∀ u v, B y u v = C (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v)) ∧
      ‖B y - B x‖ < 1 / 4 ∧ ∀ i ∈ Finset.range (N + 1),
        ‖iteratedFDeriv ℝ i B y‖ < ‖iteratedFDeriv ℝ i B x‖ + 1 :=
    (hsB.eventually_mem hxsB).and ((hsΦ.eventually_mem hxsΦ).and
      ((hΦ.continuousAt.eventually_mem (hVo.mem_nhds hxV)).and
        (hiso.and ((VtjJet.form_near hB).and (VtjJet.jets_near hB N)))))
  obtain ⟨U, hUP, hUo, hxU⟩ := eventually_nhds_iff.1 hBev
  refine hM B C Φ U V hUo hVo (hBs.mono fun y hy => (hUP y hy).1)
    (hCs.mono fun y hy => (hVP y hy).1) (hΦs.mono fun y hy => (hUP y hy).2.1)
    (fun y hy => (hUP y hy).2.2.1) (fun y hy u v => (hUP y hy).2.2.2.1 u v)
    (fun y _ a b => hsym y a b) ?_ ?_ ?_ ?_ r hr1 hrN x hxU
  · intro y hy q
    have h1 := abs_le.1 (VtjJet.quad_shift (B y) (B x) (hUP y hy).2.2.2.2.1.le q)
    have h2 := hBx q
    have h3 : 0 ≤ ‖q‖ ^ 2 := by positivity
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro y hy q
    have h1 := abs_le.1 (VtjJet.quad_shift (C y) (C (Φ x)) (hVP y hy).2.1.le q)
    have h2 := hCx q
    have h3 : 0 ≤ ‖q‖ ^ 2 := by positivity
    linarith [h1.1, h1.2]
  · intro i hi1 hiN y hy
    have h1 := (hUP y hy).2.2.2.2.2 i (Finset.mem_range.2 (by omega))
    exact h1.le.trans (VtjJet.pow_bound hD hi1 (hBj i hi1 hiN))
  · intro i hi1 hiN y hy
    have h1 := (hVP y hy).2.2 i (Finset.mem_range.2 (by omega))
    exact h1.le.trans (VtjJet.pow_bound hD hi1 (hCj i hi1 hiN))

end RicciFlow.Bamler.Structure
