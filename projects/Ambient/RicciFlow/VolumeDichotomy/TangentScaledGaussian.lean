/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentEventualReferenceVolume

/-! Scalar normalization in the direct metric scale c² used by the native
parabolic-rescaling slices. This avoids changing the actual smooth pointed
comparison maps to a separately represented inverse-length sequence.
The volume comparison is Chow--Lu--Ni, *Hamilton's Ricci Flow*,
GSM77/tex/chapters/chapter1.tex, `Thm bish vol compr` (K=0).
Carrillo--Ni arXiv:0806.2417, Corollary1.1/Proposition2.1 remains the
explicit general published input. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The exact metric scaling used by native tangent source realizations. -/
def scalarScaledPointedSequence (X : PointedRiemannianSeq.{u} (𝓡 4))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) : PointedRiemannianSeq.{u} (𝓡 4) where
  obj i := (X.obj i).scaleMetric ((c i)^2) (sq_pos_of_pos (hc i))

/-- A smooth shrinking limit of actual c²-scaled complete Ricci-nonnegative
source metrics is Gaussian once a positive original reference ball remains
at bounded original distance. All conclusions use the actual comparison maps. -/
theorem scalar_scaled_tangent_isGaussian_of_reference_ball
    (X : PointedRiemannianSeq.{u} (𝓡 4)) (w : ∀ i, (X.obj i).M)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    (hRic : ∀ i y, ∀ v : TangentSpace (𝓡 4) y, 0 ≤ ricciTensor (X.obj i).metric y v v)
    {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {D r₀ v : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀) (hv : 0 < v)
    (hdist : ∀ᶠ i in atTop,
      riemannianEDistOf (X.obj (κ i)).metric (X.obj (κ i)).basepoint (w (κ i)) ≤ ENNReal.ofReal D)
    (hvolume : ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 4) (X.obj (κ i)).M (X.obj (κ i)).metric
        (riemannianBallOf (X.obj (κ i)).metric (w (κ i)) r₀))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hcinf : Tendsto c atTop atTop)
    {P : PointedRiemannianManifold.{u} (𝓡 4)}
    (Φ : PointedRiemannianConvergenceMaps (scalarScaledPointedSequence X c hc) P κ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hPcomplete : MetricComplete P) [ConnectedSpace P.M]
    (f : C^∞⟮𝓡 4, P.M; ℝ⟯) (σ : ℝ) (hsol : gradientRicciSoliton P.metric f σ)
    (hσ : 0 < σ) (hCN : CarrilloNiShrinkerZeroAVRStatement P.metric f σ) :
    isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4)) P.metric f σ := by
  have hRicP := pointed_smooth_limit_ricci_nonneg Φ C hcanonical (by
    intro i
    change ∀ y, ∀ v : TangentSpace (𝓡 4) y,
      0 ≤ ricciTensor (scaleMetric ((c i)^2) (sq_pos_of_pos (hc i)) (X.obj i).metric) y v v
    intro y v
    rw [ricciTensor_scaleMetric]
    exact hRic i y v)
  by_contra hnot
  have hcp : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hPcomplete⟩
  apply pointed_limit_not_zero_volume_ratio_of_source_ball_lower Φ C hcanonical hPcomplete
    (κ := v/(D+r₀+1)^4) (div_pos hv (pow_pos (by linarith) _)) _
    (by simpa using (zero_volume_ratio_of_nonGaussian_shrinker
      hcp hsol hσ hRicP hnot hCN P.basepoint))
  intro A hA
  have hinv : Tendsto (fun i => (c i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcinf
  have hs : ∀ᶠ i in atTop, (c (κ i))⁻¹*A ≤ D+r₀+1 := by
    have ht := (hinv.comp hκ.tendsto_atTop).mul_const A
    exact (ht.eventually (gt_mem_nhds
      (by simpa using (show 0 < D+r₀+1 by linarith)))).mono (fun _ hi => hi.le)
  filter_upwards [hs,hdist,hvolume]
    with i hi hd hvv
  have h := length_rescaled_ball_lower_of_reference (X.obj (κ i)).metric
    (X.obj (κ i)).basepoint (w (κ i)) (hcomplete (κ i)) (hRic (κ i))
    hD hr₀ hv hd hvv (inv_pos.mpr (hc (κ i))) hA hi
  simp only [inv_inv,finrank_euclideanSpace_fin] at h
  rw [finrank_euclideanSpace_fin]
  change ENNReal.ofReal (v/(D+r₀+1)^4*A^4) ≤
    riemannianVolumeMeasure (𝓡 4) (X.obj (κ i)).M
      (scaleMetric ((c (κ i))^2) (sq_pos_of_pos (hc (κ i))) (X.obj (κ i)).metric)
      (riemannianBallOf
        (scaleMetric ((c (κ i))^2) (sq_pos_of_pos (hc (κ i))) (X.obj (κ i)).metric)
        (X.obj (κ i)).basepoint A)
  exact h

end RicciFlow.VolumeDichotomy
