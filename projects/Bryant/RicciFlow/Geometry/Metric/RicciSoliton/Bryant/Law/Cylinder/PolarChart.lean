/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarBlowdown

/-! # The moving log-polar chart as a partial diffeomorphism -/

noncomputable section
open Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- Euclidean radius of the point having potential height `s` at scale `R` and time `t`. -/
def logPolarRadius (R t s : ℝ) : ℝ := Real.exp ((s - R * (1 - t)) / √R)

private theorem logPolarRadius_height {R : ℝ} (hR : 0 < R) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    logPolarRadius R t (movingHeight R t (Real.log a)) = a := by
  have hr := Real.sqrt_pos.mpr hR
  simp [logPolarRadius,movingHeight,hr.ne',Real.exp_log ha]

private theorem height_logPolarRadius {R : ℝ} (hR : 0 < R) (t s : ℝ) :
    movingHeight R t (Real.log (logPolarRadius R t s)) = s := by
  have hr := Real.sqrt_pos.mpr hR
  simp only [logPolarRadius, movingHeight, Real.log_exp]
  field_simp
  ring

private theorem logPolarRadius_lt {R : ℝ} (hR : 0 < R) (t a : ℝ) {b : ℝ} (hb : 0 < b) :
    logPolarRadius R t a < b ↔ a < movingHeight R t (Real.log b) := by
  rw [logPolarRadius, ← Real.log_lt_log_iff (Real.exp_pos _) hb, Real.log_exp,
    div_lt_iff₀ (Real.sqrt_pos.mpr hR)]
  dsimp [movingHeight]
  constructor <;> intro h <;> linarith [mul_comm (Real.log b) (√R)]

/-- The radial map is a diffeomorphism between the exterior of the cutoff
radius and the Euclidean exterior at height `a`. -/
def logPolarDiffeomorph (R t : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 ≤ a) :
    PartialDiffeomorph I₄ I₄ (Euc 4) (Euc 4) ∞ :=
  exteriorRadialDiffeomorph (fun b => movingHeight R t (Real.log b)) (logPolarRadius R t)
    (a := logPolarRadius R t a) (b := a) (Real.exp_pos _).le ha
    (fun b hb => by
      have hp := (Real.exp_pos _).trans hb
      exact (contDiffAt_const.add (contDiffAt_const.mul
        (Real.contDiffAt_log.mpr hp.ne'))).contDiffWithinAt)
    (by unfold logPolarRadius; fun_prop)
    (fun b hb => (logPolarRadius_lt hR t a ((Real.exp_pos _).trans hb)).mp hb)
    (fun b hb => by
      apply (logPolarRadius_lt hR t a (Real.exp_pos _)).mpr
      change a < movingHeight R t (Real.log (logPolarRadius R t b))
      rwa [height_logPolarRadius hR])
    (fun b hb => logPolarRadius_height hR t ((Real.exp_pos _).trans hb))
    (fun b _ => height_logPolarRadius hR t b)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The actual moving coordinates on the soliton, with the explicit logarithmic inverse. -/
def normalMovingChart (C : NormalEndChart g f) (R t : ℝ) (hR : 0 < R) :
    PartialDiffeomorph I₄ I₄ (Euc 4) M ∞ :=
  (logPolarDiffeomorph R t hR C.start C.start_pos.le).trans C.chart

theorem normalMovingChart_apply (C : NormalEndChart g f) (R t : ℝ) (hR : 0 < R) (y : Euc 4) :
    normalMovingChart C R t hR y = C.chart (logPolarMap R t y) := rfl

theorem mem_normalMovingChart (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R) {y : Euc 4}
    (hy : y ≠ 0) (hs : C.start < movingHeight R t (Real.log ‖y‖)) :
    y ∈ (normalMovingChart C R t hR).source := by
  have hnorm := norm_pos_iff.mpr hy
  refine ⟨(logPolarRadius_lt hR t C.start hnorm).mpr hs, ?_⟩
  apply (C.source_iff _).mpr
  change C.start < ‖logPolarMap R t y‖
  rwa [logPolarMap,norm_radialMap hnorm (C.start_pos.trans hs).le]

theorem normalMovingChart_source_iff (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R) {y : Euc 4} :
    y ∈ (normalMovingChart C R t hR).source ↔
      y ≠ 0 ∧ C.start < movingHeight R t (Real.log ‖y‖) := by
  constructor
  · intro h
    have hrad : logPolarRadius R t C.start < ‖y‖ := h.1
    have hpos := (Real.exp_pos _).trans hrad
    exact ⟨norm_pos_iff.mp hpos, (logPolarRadius_lt hR t C.start hpos).mp hrad⟩
  · exact fun h => mem_normalMovingChart C hR h.1 h.2

end BryantLaw
