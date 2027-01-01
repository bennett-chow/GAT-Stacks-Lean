/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedTangentSourceVolumeAtAllRadii
import RicciFlow.VolumeDichotomy.SelectedTangentNormalizedSourceRicci
import RicciFlow.VolumeDichotomy.CarrilloNiFourDimensional

/-! # Gaussian detection from the volume bound at the prescribed tangent basepoints -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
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


/-- Once the original source representatives and their volume bound have been fixed,
a smooth pointed comparison along any further subsequence gives Gaussianity of the
specified shrinking slice. Both the Ricci sign and the volume estimate are taken
along the source rows of these particular maps. -/
theorem shrinking_slice_isGaussian_of_prescribed_source_volume
    (diverges : Tendsto (fun i => (scale i : ℝ)) atTop atTop)
    (ric : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (R : ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice ⟨S.time, S.mem_times none⟩))
    (P : S.SourceCentersWithVolume hint (R.identify R.model.basepoint))
    {θ : ℕ → ℕ} (strict : StrictMono θ)
    (maps : PointedRiemannianConvergenceMaps
      (⟨fun n => (S.normalized hint (P.rows n)).model.repoint (P.point n)⟩ :
        PointedRiemannianSeq (𝓡 4)) R.model θ)
    (metric : MetricConvergenceData maps)
    (canonical : ∀ n, metric.domain n = CanonicalMetricCompactness.canonicalSourceData maps n) :
    isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
      R.model.metric R.potential R.sigma := by
  let : ConnectedSpace R.model.M := R.connected
  have limitRic := pointed_smooth_limit_ricci_nonneg maps metric canonical
    (fun i => S.normalized_source_ricci_nonnegative hint ric (P.rows i))
  by_contra nonGaussian
  have complete : RiemannianMetricComplete R.model.metric :=
    ⟨MetricComplete.complete R.model R.toRiemannianSliceRealization.metricComplete⟩
  have zero := zero_volume_ratio_of_nonGaussian_shrinker complete R.soliton R.sigma_pos
    limitRic nonGaussian (carrilloNiFourDimensional R.model R.potential R.sigma) R.model.basepoint
  obtain ⟨γ, positive, volume⟩ := P.ball_volume
  apply pointed_limit_not_zero_volume_ratio_of_source_ball_lower maps metric canonical
    R.toRiemannianSliceRealization.metricComplete positive _ (by simpa using zero)
  intro A hA
  have large := (((diverges.comp S.strict.tendsto_atTop).comp P.strict.tendsto_atTop).comp
    strict.tendsto_atTop).eventually (eventually_ge_atTop A)
  filter_upwards [strict.tendsto_atTop.eventually volume,large] with i hi hlarge
  rw [finrank_euclideanSpace_fin]
  exact hi A hA hlarge

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
