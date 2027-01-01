/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedMaximum
import RicciFlow.VolumeDichotomy.SignedReactionAlgebra

/-! # Convex regularization of the lower gap on a simple-spectrum patch -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

private def gapRoot (ε s : ℝ) := Real.sqrt (s^2 + ε^2)

private theorem gapRoot_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < gapRoot ε s :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))

private theorem gapRoot_sq {ε : ℝ} (s : ℝ) : (gapRoot ε s)^2 = s^2 + ε^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem gapRoot_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (gapRoot ε) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun s =>
    (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hε)).ne'

private theorem gapRoot_hasDerivAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (gapRoot ε) (s / gapRoot ε s) s := by
  have h := (((hasDerivAt_pow 2 s).add_const (ε^2)).sqrt
    (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hε)).ne')
  have hd : (2:ℝ) * s^(2-1 : ℕ) / (2 * Real.sqrt (s^2+ε^2)) = s / gapRoot ε s := by
    unfold gapRoot
    field_simp
    ring
  rw [← hd]
  exact h

private theorem gapRoot_second {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (deriv (gapRoot ε)) s = ε^2 / (gapRoot ε s)^3 := by
  have hfun : deriv (gapRoot ε) = fun t => t / gapRoot ε t :=
    funext fun t => (gapRoot_hasDerivAt hε t).deriv
  have hd : HasDerivAt (fun t : ℝ => t / gapRoot ε t)
      ((1 * gapRoot ε s - s * (s / gapRoot ε s)) / (gapRoot ε s)^2) s :=
    (hasDerivAt_id s).div (gapRoot_hasDerivAt hε s) (gapRoot_pos hε s).ne'
  rw [hfun, hd.deriv]
  have hs := gapRoot_sq (ε := ε) s
  field_simp [(gapRoot_pos hε s).ne']
  nlinarith [hs]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On a smooth branch of the nonnegative lower gap, its unregularized upper
reaction estimate gives the regularized estimate with the same rotation
coefficient and an explicit error linear in ε. A smooth extension of the branch
can be used since the calculation concerns its germ at x. -/
theorem calibrationOperator_regularized_gap_le
    (g : SmoothRiemannianMetric I M) (f c : C^∞⟮I, M; ℝ⟯) (x : M)
    {ε w W K err : ℝ} (hε : 0 < ε) (hc : 0 ≤ c x) (hS : 0 ≤ metricScalarAt g x)
    (hw : w ≤ W) (hW : 0 ≤ W) (hK : 0 ≤ K) (herr : 0 ≤ err)
    (hQ : calibrationOperator g f c x ≤ -4 * w * c x + 2 * K + err) :
    let v : C^∞⟮I, M; ℝ⟯ := ⟨fun y => Real.sqrt ((c y)^2 + ε^2),
      (gapRoot_smooth hε).contMDiff.comp c.contMDiff⟩
    calibrationOperator g f v x ≤ -4*w*v x + 2*K + err + (1 + 4*W)*ε := by
  intro v
  let t := gapRoot ε (c x)
  have ht : 0 < t := gapRoot_pos hε _
  have ht2 : t^2 = (c x)^2 + ε^2 := gapRoot_sq _
  have hct : c x ≤ t := by nlinarith [sq_nonneg (t-c x)]
  let θ := c x / t
  have hθ : 0 ≤ θ := div_nonneg hc ht.le
  have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hct
  have hfactors : θ*c x = (c x)^2 / t := by dsimp only [θ]; ring
  have hremgap : 0 ≤ t - θ*c x ∧ t - θ*c x ≤ ε := by
    rw [hfactors]
    exact regularized_gap_reaction_error (c x) hε
  have hb := weightedLaplacian_smooth_scalar_comp g f c (gapRoot_smooth hε) x
  change weightedLaplacian g f v x = _ at hb
  rw [(gapRoot_hasDerivAt hε (c x)).deriv, gapRoot_second hε] at hb
  have hexact : calibrationOperator g f v x =
      θ * calibrationOperator g f c x + (1-metricScalarAt g x)*(t-θ*c x) -
        (ε^2/t^3)*normGradSqFun g c x := by
    simp only [calibrationOperator, hb]
    change (1 - metricScalarAt g x)*t - (θ * _ + (ε^2/t^3) * _) = _
    ring
  have hforce : θ*(2*K+err) ≤ 2*K+err :=
    mul_le_of_le_one_left (by positivity) hθ1
  have hrem : (1-metricScalarAt g x+4*w)*(t-θ*c x) ≤ (1+4*W)*ε :=
    (mul_le_mul_of_nonneg_right (by linarith) hremgap.1).trans
      (mul_le_mul_of_nonneg_left hremgap.2 (by positivity))
  have hconvex : 0 ≤ (ε^2/t^3)*normGradSqFun g c x :=
    mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg ht.le _)) (normGradSqFun_nonneg _ _ _)
  rw [hexact]
  change _ ≤ -4*w*t+2*K+err+(1+4*W)*ε
  linarith only [mul_le_mul_of_nonneg_left hQ hθ, hforce, hrem, hconvex]

end RicciFlow.VolumeDichotomy
