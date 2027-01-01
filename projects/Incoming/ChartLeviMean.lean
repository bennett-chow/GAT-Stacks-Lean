/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted derivation of the corrected chart average.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIntrinsicLevi
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineLevi
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSubmean
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallMean

/-! # Corrected averages in holomorphic charts

On a chart add a local function P whose Levi form dominates the
background H. The corrected potential has nonnegative Levi form on
each complex line. Averaging the resulting unit circle inequalities
over the displacements in a ball gives its Haar volume inequality.
-/

noncomputable section
open Set Filter MeasureTheory Metric Manifold Bundle
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem levi_unit_circle (W : E → ℝ) (G : ℂ → E) (hg : ContDiff ℂ 2 G)
    (hw : ∀ z ∈ ball (0 : ℂ) 2, ContDiffAt ℝ 2 W (G z) ∧
      ∀ v, 0 ≤ nativeDiscLevi W (G z) v) :
    W (G 0) ≤ Real.circleAverage (W ∘ G) 0 1 := by
  have h : ContDiffOn ℝ 2 (W ∘ G) (ball 0 2) := fun z hz =>
    (native_disc_pullback G W z hg.contDiffAt (hw z hz).1).1.contDiffWithinAt
  rw [show W (G 0) = (W ∘ G) 0 + 0 * (1 : ℝ) ^ 2 by simp]
  refine native_disc_submean (W ∘ G) 2 0 one_lt_two h ?_ 1 ⟨zero_le_one, le_rfl⟩
  intro z hz
  obtain ⟨hs, hp⟩ := hw z (closedBall_subset_ball one_lt_two hz)
  have h' : 0 ≤ nativeDiscLevi (W ∘ G) z 1 := by
    rw [(native_disc_pullback G W z hg.contDiffAt hs).2]
    exact hp _
  simpa only [nativeDiscLevi, smul_eq_mul, mul_one, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
    zero_mul, mul_zero] using h'

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- A local submean for any Haar normalization. Only the values on the
ball and the smooth germ on the doubled ball enter the proof. -/
theorem levi_ball_mean (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (W : E → ℝ) (y : E) (r : ℝ) (hr : 0 < r)
    (hw : ∀ z ∈ ball y (2 * r), ContDiffAt ℝ 2 W z ∧ ∀ v, 0 ≤ nativeDiscLevi W z v) :
    ρ.real (ball y r) * W y ≤ ∫ z in ball y r, W z ∂ρ := by
  classical
  have hsub : closedBall y r ⊆ ball y (2 * r) :=
    closedBall_subset_ball (by linarith only [hr])
  have hcont : ContinuousOn W (closedBall y r) := fun z hz =>
    (hw z (hsub hz)).1.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hcont
  let V := (ball y r).indicator W
  have he : EqOn V W (ball y r) := fun _ hz => indicator_of_mem hz _
  have hm : Measurable V := (hcont.mono ball_subset_closedBall).measurable_piecewise
    (continuousOn_const (c := (0 : ℝ))) measurableSet_ball
  have hb : ∀ z ∈ ball y r, |V z| ≤ B := by
    intro z hz
    rw [he hz, ← Real.norm_eq_abs]
    exact hB z (ball_subset_closedBall hz)
  have hy : V y = W y := he (mem_ball_self hr)
  rw [← hy, ← setIntegral_congr_fun measurableSet_ball he]
  apply native_ball_mean ρ V y r hr hm ⟨B, hb⟩
  intro x hx
  let G := fun a : ℂ => y + a • (x - y)
  have hg : ContDiff ℂ 2 G := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hdist (a : ℂ) : dist (G a) y = ‖a‖ * dist x y := by
    simp only [G, dist_eq_norm, add_sub_cancel_left, norm_smul]
  have hfit (a : ℂ) (ha : a ∈ ball (0 : ℂ) 2) : G a ∈ ball y (2 * r) := by
    rw [mem_ball, hdist]
    rw [mem_ball, dist_zero_right] at ha
    exact (mul_le_mul_of_nonneg_right ha.le dist_nonneg).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.mp hx) zero_lt_two)
  have hu := levi_unit_circle W G hg (fun z hz => hw _ (hfit z hz))
  rw [show G 0 = y by simp [G]] at hu
  rw [hy]
  refine hu.trans_eq (Real.circleAverage_congr_sphere ?_)
  intro a ha
  rw [mem_sphere, dist_zero_right, abs_one] at ha
  have hga : G a ∈ ball y r := by
    rw [mem_ball, hdist, ha, one_mul]
    exact mem_ball.mp hx
  exact (he hga).symm

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
local notation "II" => 𝓘(ℝ, E)

/-- A common upper bound for the transported background in the Levi
pairing supplies the same correction for every smooth test w. -/
theorem chart_levi_mean (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (H : Form E M 2) (c : OpenPartialHomeomorph M E) (D : Set E) (P : E → ℝ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (hd : D ⊆ c.target)
    (hp : ∀ z ∈ D, ContDiffAt ℝ 2 P z ∧
      let d := mfderiv II II c.symm z
      ∀ v, H (c.symm z) ![d v, J (c.symm z) (d v)] ≤ nativeDiscLevi P z v)
    (y : E) (r : ℝ) (hr : 0 < r) (hs : ball y (2 * r) ⊆ D)
    (w : C^∞⟮II, M; ℝ⟯) (hw : IsSemipositive11 (H + manifoldDdc J w w.contMDiff)) :
    ρ.real (ball y r) * (w (c.symm y) + P y) ≤
      ∫ z in ball y r, w (c.symm z) + P z ∂ρ := by
  apply levi_ball_mean ρ (fun z => w (c.symm z) + P z) y r hr
  intro z hz
  obtain ⟨hP, hdom⟩ := hp z (hs hz)
  obtain ⟨hf, hf'⟩ := native_disc_intrinsic_levi w c.symm z (⇑w ∘ c.symm)
    (contMDiffAt_symm_of_mem_maximalAtlas hc (hd (hs hz))) EventuallyEq.rfl
  refine ⟨hf.add hP, ?_⟩
  intro v
  have hsum : nativeDiscLevi (fun x => w (c.symm x) + P x) z v =
      nativeDiscLevi (⇑w ∘ c.symm) z v + nativeDiscLevi P z v := by
    simpa only [one_mul, add_zero, Function.comp_apply] using
      (native_disc_affine_levi _ _ _ 1 0 hf hP).2 v
  rw [hsum, hf', add_comm]
  let u := mfderiv II II c.symm z v
  have hpos := hw.2 (c.symm z) u
  change 0 ≤ H (c.symm z) ![u, J (c.symm z) u] +
    manifoldDdc J w w.contMDiff (c.symm z) ![u, J (c.symm z) u] at hpos
  exact hpos.trans (add_le_add_left (hdom v) _)

end MMPCheck
end
