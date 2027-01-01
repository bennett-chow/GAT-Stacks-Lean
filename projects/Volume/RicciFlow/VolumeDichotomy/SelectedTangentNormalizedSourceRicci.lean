/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InteriorTangentSlices
import RicciFlow.VolumeDichotomy.TangentGoodSourceGeometry

/-! # The Ricci lower bound of the actual rescaled source slices -/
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


/-- Nonnegative Ricci curvature on the smooth original charts persists in each
normalized source metric, on the same physical manifold and tangent vectors. -/
theorem normalized_source_ricci_nonnegative
    (ric : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (i : ℕ) (x : (S.normalized hint i).model.M) (v : TangentSpace (𝓡 4) x) :
    0 ≤ ricciTensor (S.normalized hint i).model.metric x v v := by
  have original := interiorOriginalSourceRealization_ricci_nonneg Q hfull hb z
    (scale (S.subseq i)) ⟨S.time, S.native_mem_times i⟩ (S.physical_good i)
    (hint _) (fun φ ht => ric φ _ ht) x v
  have scaled := ricciTensor_scaleMetric (I := 𝓡 4) ((scale (S.subseq i) : ℝ)^2)
    (sq_scale_pos (c := scale (S.subseq i))) (S.original hint i).model.metric x v v
  exact original.trans_eq scaled.symm

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
