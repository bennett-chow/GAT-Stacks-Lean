/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentBusemannFactor
import RicciFlow.VolumeDichotomy.TangentGoodSliceRicci
import RicciFlow.VolumeDichotomy.ClosedStrongLimitLine
import DifferentialGeometry.Geometry.Curvature.RicciNonnegativeConvergence

/-! # Complete smooth three-dimensional factors on good slices of a split limit -/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}

/-- The global Gaussian product supplies an isometric line in the slice
through any specified point of that slice. -/
theorem InteriorGaussianSplit.exists_metric_line (L : InteriorGaussianSplit F)
    (t : Iio h) (p : F.Slice t) : ∃ γ : ℝ → F.Slice t, (∃ a, γ a = p) ∧
      ∀ a b, edist (γ a) (γ b) = ENNReal.ofReal |a-b| := by
  let q := ((L.identify t).symm p).ofLp
  let γ := fun a : ℝ => L.identify t (WithLp.toLp 2 (q.1,a))
  refine ⟨γ,⟨q.2,?_⟩,?_⟩
  · exact (L.identify t).apply_symm_apply p
  intro a b
  change edist (L.identify t _) (L.identify t _) = _
  rw [(L.identify t).edist_eq,WithLp.prod_edist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [WithLp.fst,WithLp.snd,edist_self,ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),zero_add,← ENNReal.rpow_mul]
  norm_num [edist_dist,Real.dist_eq]

/-- The full Riemannian isometry and completeness are obtained on a
four-dimensionally regular slice from its genuine canonical smooth metric. -/
theorem InteriorGaussianSplit.complete_smooth_factor_at_good_time (L : InteriorGaussianSplit F)
    {t : ℝ} (ht : t < h) (p : F.Slice ⟨t, ht⟩)
    (hdim : ∀ x : F.Slice ⟨t, ht⟩, F.HasLocalDimension ⟨⟨t, ht⟩,x⟩ 4)
    (hintr : F.IsIntrinsicAt ⟨t, ht⟩)
    (hcurv : ∀ (φ : F.RegularChart), t ∈ φ.openTimes → ∀ x : φ.Carrier,
      metricAlgebraicCurvatureTensorAt (φ.metric t) x ∈ algebraicCurvatureOperatorNonnegativeCone) :
    ∃ R : RiemannianSliceRealization (I := 𝓡 4) (F.Slice ⟨t, ht⟩),
      RiemannianMetricComplete R.model.metric ∧ ConnectedSpace R.model.M ∧
        HasCompleteSmoothThreeFactor R.model.metric := by
  have hIn : (Iio h).Nontrivial :=
    ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
  let R := goodSliceRealization F ordConnected_Iio hIn ht 4 p hdim hintr
  let : ConnectedSpace R.model.M := R.connectedSpace hintr
  have hr := goodSliceRealization_ricci_nonneg F ordConnected_Iio hIn ht 4 p hdim hintr
    (fun φ ht x v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _ (hcurv φ ht x) v)
  obtain ⟨γ,_,hγ⟩ := L.exists_metric_line ⟨t, ht⟩ p
  exact ⟨R,R.riemannianMetricComplete,inferInstance,R.hasCompleteSmoothThreeFactor_of_metricLine
    (by simp) (fun x v => by simpa only [zero_mul] using hr x v) γ hγ⟩

end RicciFlow.VolumeDichotomy
