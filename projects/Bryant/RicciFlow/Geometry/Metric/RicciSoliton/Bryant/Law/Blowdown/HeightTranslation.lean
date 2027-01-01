/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarBlowdown
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalClockLie

/-! # The actual potential-height chart moves by a Euclidean dilation

At height scale `r`, changing time from `t` to `s` acts on log-polar
coordinates by the dilation `y ↦ exp(−√r(s−t))y`. Both differentials in
the pullback of a covariant tensor contribute one power of the dilation.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Euclidean dilation factor corresponding to a change of the normal time coordinate. -/
def clockDilation (r t s : ℝ) : ℝ := Real.exp (-Real.sqrt r * (s - t))

theorem logPolarMap_clock_shift {r : ℝ} (hr : 0 ≤ r) (t s : ℝ) (y : Euc 4) :
    logPolarMap r s y = logPolarMap r t (clockDilation r t s • y) := by
  let k := clockDilation r t s
  have hk : 0 < k := Real.exp_pos _
  by_cases hy : y = 0
  · subst y
    simp [logPolarMap_eq, radialDirection]
  have hn := norm_pos_iff.mpr hy
  have he : ‖k • y‖ = k * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
  have hd : radialDirection (k • y) = radialDirection y := by
    rw [radialDirection, he, smul_smul, radialDirection]
    congr 1
    field_simp
  have htime : movingHeight r t (Real.log ‖k • y‖) = movingHeight r s (Real.log ‖y‖) := by
    rw [he, Real.log_mul hk.ne' hn.ne']
    simp only [k, clockDilation, Real.log_exp, movingHeight]
    nlinarith [Real.sq_sqrt hr, mul_left_comm (Real.sqrt r) (Real.sqrt r) (s-t),
      congrArg (fun a : ℝ => a * (s - t)) (Real.sq_sqrt hr)]
  rw [logPolarMap_eq, logPolarMap_eq, ← hd, ← htime]

theorem logPolarMap_contDiffAt (r t : ℝ) {y : Euc 4} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (logPolarMap r t) y := by
  have hn := contDiffAt_norm (n := ∞) ℝ hy
  have ha := hn.log (norm_pos_iff.mpr hy).ne'
  simp_rw [show logPolarMap r t = fun w => movingHeight r t (Real.log ‖w‖) • radialDirection w
    from funext (logPolarMap_eq r t)]
  exact (contDiffAt_const.add (contDiffAt_const.mul ha)).smul
    ((hn.inv (norm_pos_iff.mpr hy).ne').smul contDiffAt_id)

/-- Actual map from the Euclidean log-polar coordinates into the soliton end. -/
def normalMovingMap (C : NormalEndChart g f) (r t : ℝ) (y : Euc 4) : M :=
  C.chart (logPolarMap r t y)

theorem normalMovingMap_contMDiffAt (C : NormalEndChart g f) (r t : ℝ) {y : Euc 4} (hy : y ≠ 0)
    (hc : logPolarMap r t y ∈ C.chart.source) : ContMDiffAt I₄ I₄ ∞ (normalMovingMap C r t) y :=
  (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hc)).comp y
    (logPolarMap_contDiffAt r t hy).contMDiffAt

/-- Actual two-slot pullback. The normalization coefficient can vary with
height and is held fixed along the time interval. -/
def normalMovingTensor (C : NormalEndChart g f) (r m t : ℝ)
    (A : Tensor0SField (I := I₄) (M := M) (n := ∞) 2) (y u v : Euc 4) : ℝ :=
  let Φ := normalMovingMap C r t
  m * A (Φ y) (vec2 (I := I₄) (mfderiv I₄ I₄ Φ y u) (mfderiv I₄ I₄ Φ y v))

theorem normalMovingTensor_clock_shift (C : NormalEndChart g f) {r : ℝ} (hr : 0 < r) (m t s : ℝ)
    (A : Tensor0SField (I := I₄) (M := M) (n := ∞) 2) {y : Euc 4} (hy : y ≠ 0)
    (hc : logPolarMap r s y ∈ C.chart.source) (u v : Euc 4) :
    normalMovingTensor C r m s A y u v = (clockDilation r t s)^2 *
      normalMovingTensor C r m t A (clockDilation r t s • y) u v := by
  let k := clockDilation r t s
  let D : Euc 4 →L[ℝ] Euc 4 := k • ContinuousLinearMap.id ℝ _
  have hk : 0 < k := Real.exp_pos _
  have hmap : normalMovingMap C r s = (normalMovingMap C r t) ∘ D := by
    funext x
    exact congrArg C.chart (logPolarMap_clock_shift hr.le t s x)
  have hy' : D y ≠ 0 := smul_ne_zero hk.ne' hy
  have hc' : logPolarMap r t (D y) ∈ C.chart.source := by
    change logPolarMap r t (clockDilation r t s • y) ∈ C.chart.source
    rw [← logPolarMap_clock_shift hr.le t s y]
    exact hc
  have hφ := (normalMovingMap_contMDiffAt C r t hy' hc').mdifferentiableAt (by simp)
  have hd := hφ.hasMFDerivAt.comp y (D.hasFDerivAt.hasMFDerivAt_model)
  unfold normalMovingTensor
  dsimp only
  rw [hmap, hd.mfderiv]
  change m * A (normalMovingMap C r t (D y)) (vec2 (I := I₄)
    (mfderiv I₄ I₄ (normalMovingMap C r t) (D y) (k • u))
    (mfderiv I₄ I₄ (normalMovingMap C r t) (D y) (k • v))) = _
  let d := mfderiv I₄ I₄ (normalMovingMap C r t) (D y)
  have hu : d (k • u) = k • d u := d.map_smul k u
  have hv : d (k • v) = k • d v := d.map_smul k v
  change m * A (normalMovingMap C r t (D y)) (vec2 (I := I₄) (d (k • u)) (d (k • v))) = _
  rw [hu, hv, ← tensorLeftSlot_apply, map_smul, tensorLeftSlot_apply,
    ← tensorRightSlot_apply, map_smul, tensorRightSlot_apply]
  let B := A (normalMovingMap C r t (D y)) (vec2 (I := I₄) (d u) (d v))
  change m * (k * (k * B)) = k^2 * (m * B)
  ring

end BryantLaw
