/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallImage
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.ClosedBallImage
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The scalar test radius at the core of a cap

Morgan and Tian, Definition 9.72, condition (7), and Proposition 16.3.
We use the supremum on an open ball. The point realizing the supremum
on the corresponding closed ball can lie on its boundary.
-/

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace RicciFlow.Poincare.CapRadius

variable {X : Type*} [MetricSpace X]

-- BEGIN READER contact
theorem contact [CompactSpace X] (R : X → ℝ) (hc : Continuous R)
    (x : X) (hp : 0 < R x)
    (hb : ∀ s : ℝ, 0 < s → Metric.closedBall x s ⊆ closure (Metric.ball x s)) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 ≤ (R x)⁻¹ ∧
      IsLUB (R '' Metric.ball x s) ((s ^ 2)⁻¹) := by
  let A (y : X) := max (R y) (R x)
  let F (y : X) := max (dist y x ^ 2) ((A y)⁻¹)
  have hA (y : X) : 0 < A y := hp.trans_le (le_max_right _ _)
  have hF : Continuous F := ((continuous_id.dist continuous_const).pow 2).max
    ((hc.max continuous_const).inv₀ (fun y => (hA y).ne'))
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
    hF.continuousOn
  have hmin (y : X) : F z ≤ F y := hz (mem_univ y)
  have hpos : 0 < F z := (inv_pos.mpr (hA z)).trans_le (le_max_right _ _)
  let s := Real.sqrt (F z)
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s ^ 2 = F z := Real.sq_sqrt hpos.le
  have hle : s ^ 2 ≤ (R x)⁻¹ := by
    rw [hs2]
    simpa [F, A, (inv_pos.mpr hp).le] using hmin x
  refine ⟨s, hs, hle, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Metric.mem_ball.mp hy
    have hlt : dist y x ^ 2 < F z := by
      rw [← hs2]
      exact pow_lt_pow_left₀ hy' dist_nonneg (by decide)
    have hhi := (le_max_iff.mp (hmin y)).resolve_left hlt.not_ge
    have h := (le_inv_comm₀ hpos (hA y)).mp hhi
    rw [hs2]
    exact le_trans (le_max_left _ _) h
  · intro b h
    have hub (y : X) (hy : y ∈ Metric.ball x s) : R y ≤ b := h ⟨y, hy, rfl⟩
    have hzx : z ∈ Metric.closedBall x s := by
      rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hs.le, hs2]
      exact le_max_left _ _
    have hzb : R z ≤ b := closure_minimal hub (isClosed_le hc continuous_const) (hb s hs hzx)
    have hab : A z ≤ b := max_le hzb (hub x (Metric.mem_ball_self hs))
    rw [hs2]
    exact ((inv_le_comm₀ (hA z) hpos).mp (le_max_right _ _)).trans hab
-- END READER contact

-- BEGIN READER compare
theorem compare {R : X → ℝ} {x : X} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : IsLUB (R '' Metric.ball x s) ((s ^ 2)⁻¹))
    (h' : IsLUB (R '' Metric.ball x t) ((t ^ 2)⁻¹)) : s = t := by
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
      (h₁ : IsLUB (R '' Metric.ball x a) ((a ^ 2)⁻¹))
      (h₂ : IsLUB (R '' Metric.ball x b) ((b ^ 2)⁻¹)) : False := by
    have hle : (a ^ 2)⁻¹ ≤ (b ^ 2)⁻¹ :=
      h₁.2 fun _ hy => h₂.1 (image_mono (Metric.ball_subset_ball hab.le) hy)
    exact (pow_lt_pow_left₀ hab ha.le (by decide : (2 : ℕ) ≠ 0)).not_ge
      ((inv_le_inv₀ (pow_pos ha 2) (pow_pos hb 2)).mp hle)
  exact le_antisymm (le_of_not_gt fun ht' => aux ht hs ht' h' h)
    (le_of_not_gt fun hs' => aux hs ht hs' h h')
-- END READER compare

-- BEGIN READER inside
theorem inside {R : X → ℝ} {x : X} {s r C : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hc : 0 < C) (hx : R x = (r ^ 2)⁻¹) (h : IsLUB (R '' Metric.ball x s) ((s ^ 2)⁻¹))
    (hb : ∀ y ∈ Metric.ball x s, R y ≤ C * R x) :
    r / Real.sqrt C ≤ s ∧ s ≤ r := by
  have ha : (s ^ 2)⁻¹ ≤ C * (r ^ 2)⁻¹ := by
    rw [← hx]
    refine h.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hb y hy
  have h₁ : (r ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ :=
    hx ▸ h.1 (mem_image_of_mem R (Metric.mem_ball_self hs))
  have he : r ^ 2 ≤ s ^ 2 * C := by
    rw [← one_div, ← div_eq_mul_inv] at ha
    simpa only [one_mul, mul_comm C] using
      (div_le_div_iff₀ (pow_pos hs 2) (pow_pos hr 2)).mp ha
  constructor
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hc)]
    apply (sq_le_sq₀ hr.le (by positivity : 0 ≤ s * Real.sqrt C)).mp
    rwa [mul_pow, Real.sq_sqrt hc.le]
  · exact (sq_le_sq₀ hs.le hr.le).mp
      ((inv_le_inv₀ (pow_pos hr _) (pow_pos hs _)).mp h₁)
-- END READER inside

-- BEGIN READER transfer
theorem transfer (V : Set X → ℝ) (hv : Monotone V)
    {x : X} {s r C : ℝ} (hr : 0 < r) (hc : 0 < C)
    (h : r / Real.sqrt C ≤ s ∧ s ≤ r)
    (hl : s ^ 3 / C ≤ V (Metric.ball x s)) :
    r ^ 3 / (C ^ 2 * Real.sqrt C) ≤ V (Metric.ball x r) := by
  calc
    _ = (r / Real.sqrt C) ^ 3 / C := by
      rw [div_pow, div_div, pow_succ (Real.sqrt C) 2, Real.sq_sqrt hc.le]
      ring
    _ ≤ s ^ 3 / C := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h.1 _) hc.le
    _ ≤ _ := hl.trans (hv (Metric.ball_subset_ball h.2))
-- END READER transfer

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

-- BEGIN READER approach
theorem approach (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (p : M) {s : ℝ} (hs : 0 < s) :
    Metric.closedBall p s ⊆ closure (Metric.ball p s) := by
  have h := (intrinsicFrame_smooth g hg p).continuous
  have hc := image_closure_subset_closure_image h (s := Metric.ball (0 : E) s)
  rw [closure_ball (0 : E) hs.ne', intrinsicFramedExp_image_ball g hg p,
    Metric.eball_ofReal, intrinsicFramedExp_image_closedBall g hg p hs.le] at hc
  intro y hy
  apply hc
  change riemannianEDist I p y ≤ ENNReal.ofReal s
  rw [← IsRiemannianManifold.out (I := I), edist_comm, edist_dist]
  exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy)
-- END READER approach

-- BEGIN READER core
theorem core [CompactSpace M] (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (R : M → ℝ) (hR : Continuous R) (V : Set M → ℝ) (hv : Monotone V)
    (U : Set M) (x : M) {r C : ℝ} (hr : 0 < r) (hc : 0 < C)
    (hx : R x = (r ^ 2)⁻¹) (hu : ∀ y ∈ U, R y ≤ C * R x)
    (hcap : ∀ s : ℝ, 0 < s → IsLUB (R '' Metric.ball x s) ((s ^ 2)⁻¹) →
      Metric.ball x s ⊆ U ∧ s ^ 3 / C ≤ V (Metric.ball x s)) :
    r ^ 3 / (C ^ 2 * Real.sqrt C) ≤ V (Metric.ball x r) ∧
    ∃ s : ℝ, 0 < s ∧ IsLUB (R '' Metric.ball x s) ((s ^ 2)⁻¹) ∧
      (r / Real.sqrt C ≤ s ∧ s ≤ r) ∧ s ^ 3 / C ≤ V (Metric.ball x s) := by
  have hp : 0 < R x := hx.symm ▸ inv_pos.mpr (pow_pos hr 2)
  obtain ⟨s, hs, _, h⟩ := contact R hR x hp (fun _ => approach g hg x)
  obtain ⟨hi, hl⟩ := hcap s hs h
  have hb := inside hs hr hc hx h (fun y hy => hu y (hi hy))
  exact ⟨transfer V hv hr hc hb hl, s, hs, h, hb, hl⟩
-- END READER core

-- BEGIN READER pinched
theorem pinched {s X t R : ℝ} (hs : 0 < s) (hu : s ≤ 1) (ht : 0 ≤ t)
    (hb : R ≤ (s ^ 2)⁻¹)
    (hp : Real.exp 4 < X → 2 * X * (Real.log X + Real.log (1 + t) - 3) ≤ R) :
    X * s ^ 2 ≤ Real.exp 4 := by
  have he : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  rcases le_or_gt X (Real.exp 4) with h | h
  · exact (mul_le_mul_of_nonneg_right h (sq_nonneg s)).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le
        (by simpa using pow_le_pow_left₀ hs.le hu 2))
  have hpX := (Real.exp_pos 4).trans h
  have hx : 4 < Real.log X := (Real.lt_log_iff_exp_lt hpX).mpr h
  have ht' := Real.log_nonneg (show 1 ≤ 1 + t by linarith)
  have hf : 1 ≤ Real.log X + Real.log (1 + t) - 3 := by linarith
  have hXR : X ≤ R :=
    (show X ≤ 2 * X by linarith).trans
      ((le_mul_of_one_le_right (by positivity) hf).trans (hp h))
  exact ((le_div_iff₀ (pow_pos hs 2)).mp (by simpa using hXR.trans hb :
      X ≤ 1 / s ^ 2)).trans he
-- END READER pinched

-- BEGIN READER test
theorem test {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : (r ^ 2)⁻¹ ≤ 6 * (a ^ 2)⁻¹) : a ≤ 3 * r := by
  rw [← one_div, ← div_eq_mul_inv] at h
  have hb := (div_le_div_iff₀ (pow_pos hr 2) (pow_pos ha 2)).mp h
  apply (sq_le_sq₀ ha.le (by positivity : 0 ≤ 3 * r)).mp
  nlinarith [sq_nonneg r]
-- END READER test

-- BEGIN READER scales
theorem scales (V : Set X → ℝ) (hv : Monotone V)
    {x : X} {a r s C b : ℝ} (ha : 0 < a) (hs : 0 < s) (hc : 0 < C) (hb : 0 ≤ b)
    (ht : a ≤ 3 * r) (hl : r / Real.sqrt C ≤ s)
    (hvol : s ^ 3 / C ≤ V (Metric.ball x s))
    (hrel : a < s → b * (a / s) ^ 3 * V (Metric.ball x s) ≤ V (Metric.ball x a)) :
    min (b / C) (1 / (27 * C ^ 2 * Real.sqrt C)) * a ^ 3 ≤ V (Metric.ball x a) := by
  rcases lt_or_ge a s with h | h
  · calc
      _ ≤ b / C * a ^ 3 := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = b * (a / s) ^ 3 * (s ^ 3 / C) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hvol (by positivity)).trans (hrel h)
  have h' : a / (3 * Real.sqrt C) ≤ s := by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      (by linarith : a ≤ r * 3)) (Real.sqrt_nonneg _)).trans hl
  calc
    _ ≤ 1 / (27 * C ^ 2 * Real.sqrt C) * a ^ 3 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = (a / (3 * Real.sqrt C)) ^ 3 / C := by
      rw [div_pow, mul_pow, pow_succ (Real.sqrt C) 2, Real.sq_sqrt hc.le]
      ring
    _ ≤ s ^ 3 / C := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' _) hc.le
    _ ≤ _ := hvol.trans (hv (Metric.ball_subset_ball h))
-- END READER scales

end RicciFlow.Poincare.CapRadius
