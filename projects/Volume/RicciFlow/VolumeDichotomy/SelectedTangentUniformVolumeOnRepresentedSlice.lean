/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedTangentSourceNeighborhoodVolume

/-! # One source volume constant before choosing the target center -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {hfull : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q hfull hb z T scale)
  (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t)


/-- Fix one reference family in the actual comparison. Every converging family
of representatives on these same rows has the same fourth-power lower bound.
The constant is chosen before the target point, representatives and radii.
Only the starting row may depend on the family of representatives. -/
theorem exists_ball_volume_constant_for_all_represented_points
    (diverges : Tendsto (fun i => (scale i : ℝ)) atTop atTop)
    (ric : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    {q : T.flow.Slice ⟨S.time, S.mem_times none⟩}
    (P : S.SourceCentersWithVolume hint q) :
    ∃ γ > (0 : ℝ), ∀ (p : T.flow.Slice ⟨S.time, S.mem_times none⟩)
      (y : (n : ℕ) → (S.normalized hint (P.rows n)).model.M),
      Tendsto (fun n => S.correspondence.embedding (some (P.rows n))
        ⟨S.time, P.retained (some n)⟩ ((S.normalized hint (P.rows n)).identify (y n))) atTop
          (𝓝 (S.correspondence.embedding none ⟨S.time, P.retained none⟩ p)) →
      ∀ᶠ n in atTop, ∀ r : ℝ, 0 < r → r ≤ (scale (S.subseq (P.rows n)) : ℝ) →
        ENNReal.ofReal (γ * r^4) ≤ riemannianVolumeMeasure (𝓡 4)
          (S.normalized hint (P.rows n)).model.M (S.normalized hint (P.rows n)).model.metric
          (riemannianBallOf (S.normalized hint (P.rows n)).model.metric (y n) r) := by
  obtain ⟨γ, pos, lower⟩ := S.source_ball_lower_in_growing_neighborhood hint diverges ric P
  refine ⟨γ / (1 + 2)^4, div_pos pos (by norm_num), ?_⟩
  intro p y converges
  let c (n : ℕ) : ℝ := scale (S.subseq (P.rows n))
  have scales : Tendsto (fun n => ENNReal.ofReal (c n)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp ((diverges.comp S.strict.tendsto_atTop).comp
      P.strict.tendsto_atTop)
  have distances := converges.edist P.approaches
  have metricEq (n : ℕ) := ((S.correspondence.isometry_embedding (some (P.rows n))
    ⟨S.time, P.retained (some n)⟩).edist_eq _ _).trans
      ((S.normalized hint (P.rows n)).edist_eq (y n) (P.point n))
  have cv : Tendsto (fun n => riemannianEDistOf (S.normalized hint (P.rows n)).model.metric
      (y n) (P.point n)) atTop (𝓝 (edist p q)) := by
    have target := (S.correspondence.isometry_embedding none
      ⟨S.time, P.retained none⟩).edist_eq p q
    apply (congrArg (fun a : ℝ≥0∞ => Tendsto (fun n => riemannianEDistOf
      (S.normalized hint (P.rows n)).model.metric (y n) (P.point n)) atTop (𝓝 a)) target).mp
    simpa only [metricEq] using distances
  obtain ⟨B, above, finite⟩ := exists_between (edist_lt_top p q)
  filter_upwards [cv.eventually_lt_const above, scales.eventually_const_lt finite,
    lower 1 zero_le_one] with n near large bound
  exact bound (y n) (by simpa only [one_mul] using near.le.trans large.le)

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
