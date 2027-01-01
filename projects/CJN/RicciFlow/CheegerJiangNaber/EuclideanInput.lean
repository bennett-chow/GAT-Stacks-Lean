/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Inputs
import RicciFlow.Geometry.Metric.EuclideanDistance
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A concrete non-vacuity model for the CJN hypotheses: the constant sequence
of standard Euclidean manifolds, with positive actual unit-ball volume. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure MeasureTheory Metric
open scoped Manifold ContDiff

namespace CheegerJiangNaber

/-- Standard Euclidean space as a pointed smooth Riemannian manifold. -/
def euclideanPointedManifold (n : ℕ) : PointedRiemannianManifold (𝓡 n) where
  M := EuclideanSpace ℝ (Fin n)
  basepoint := 0
  metric := euclideanMetric

theorem euclideanPointedManifold_normalized (n : ℕ) (hn : 0 < n) :
    IsNormalizedNoncollapsed (euclideanPointedManifold n)
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  dsimp only [IsNormalizedNoncollapsed, euclideanPointedManifold]
  refine ⟨inferInstance, euclideanMetric_complete, ?_, ?_⟩
  · intro x w
    rw [Geometry.euclideanMetric_ricciTensor]
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
    rcases eq_or_ne w 0 with hw | hw
    · subst w
      simp
    · exact (euclideanMetric.pos x w hw).le
  · rw [riemannianVolumeMeasure_euclideanMetric,
      riemannianBallOf_euclideanMetric (0 : EuclideanSpace ℝ (Fin n)) (r := 1) (by norm_num)]
    simp only [Measure.real, InnerProductSpace.volume_ball, le_refl]

/-- The actual smooth hypotheses admit a standard noncollapsed model. -/
theorem isNoncollapsedRicciLimit_euclidean (n : ℕ) (hn : 0 < n) :
    IsNoncollapsedRicciLimit n (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      (0 : EuclideanSpace ℝ (Fin n)) := by
  refine ⟨⟨fun _ => euclideanPointedManifold n,
    fun _ => euclideanPointedManifold_normalized n hn, ?_⟩⟩
  change @TendstoPointedGromovHausdorff (fun _ => EuclideanSpace ℝ (Fin n))
    (fun _ => (euclideanMetric (E := EuclideanSpace ℝ (Fin n))).toPseudoMetricSpace)
    (fun _ => 0) (EuclideanSpace ℝ (Fin n)) inferInstance 0
  apply @tendstoPointedGromovHausdorff_of_isometries
    (fun _ => EuclideanSpace ℝ (Fin n))
    (fun _ => (euclideanMetric (E := EuclideanSpace ℝ (Fin n))).toPseudoMetricSpace)
    (fun _ => 0) (EuclideanSpace ℝ (Fin n)) inferInstance 0 (fun _ => id)
  · intro i x y
    exact (riemannianEDistOf_euclideanMetric x y).symm
  · exact fun _ => rfl
  · exact fun _ => Function.surjective_id

theorem euclidean_unitBall_volume_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne'
    isBounded_ball.measure_lt_top.ne

end CheegerJiangNaber
