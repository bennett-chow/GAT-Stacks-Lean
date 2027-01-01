import IndexTheory.Geometry.AngularFormNaturality
import IndexTheory.Geometry.EuclideanRadialAngularForm4
import IndexTheory.Geometry.AngularRadialFirstJet

/-! # Flat radial angular normalization on an open neighborhood of the sphere -/
noncomputable section
open Bundle Manifold Module Set Filter Metric DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- Restricting the flat ambient metric to any open neighborhood of the unit
sphere leaves its actual radial angular pullback unchanged. -/
theorem four_normalizedRadial_flatOpen_sphere
    (U : TopologicalSpace.Opens E4) (q : C^∞⟮𝓡 3,S3;𝓡 4,U⟯)
    (hq : ∀ p : S3, (q p : E4) = (p : E4)) :
    let o := ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
    let hne : ∀ p : S3, (q p : E4) ≠ 0 := by
      intro p
      rw [hq]
      exact ne_zero_of_mem_unit_sphere p
    let u := normalizeAlong ((euclideanMetric (E := E4)).restrictOpen U) q
      (fun y => (q y : E4)) (contMDiff_radialFieldAlong_onOpen U q) hne
    DifferentialForm.pullback u u.contMDiff
      (four ((euclideanMetric (E := E4)).restrictOpen U) (o.restrictOpen U)) =
      DifferentialForm.pullback euclideanRadialUnitSection euclideanRadialUnitSection.contMDiff
        (four (euclideanMetric (E := E4)) o) := by
  intro o hne u
  let g := euclideanMetric (E := E4)
  let hp := isLocalDiffeomorph_subtype_val (I := 𝓡 4) U
  let gp := localPullMetric g (Subtype.val : U → E4) hp
  let v := normalizeAlong gp q (fun y => (q y : E4))
    (contMDiff_radialFieldAlong_onOpen U q) hne
  let T := mapLocalIsometry gp g hp (localPullMetric_inner g _ hp)
  have hpos (x : U) : Orientation.map (Fin 4)
      (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        ((o.restrictOpen U).orientation x) = o.orientation (x : E4) := by
    have he : (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
        LinearEquiv.refl ℝ E4 := by
      apply LinearEquiv.ext
      intro X
      exact mfderiv_subtype_val_apply U x X
    erw [he,Orientation.map_refl]
    rfl
  have hv : T.comp v = euclideanRadialUnitSection := by
    apply ContMDiffMap.ext
    intro p
    apply Subtype.ext
    refine TotalSpace.ext (hq p) ?_
    apply heq_of_eq
    have hn : gp.inner (q p) (q p : E4) (q p : E4) = 1 := by
      dsimp only [gp]
      erw [localPullMetric_inner,mfderiv_subtype_val_apply]
      change inner ℝ (q p : E4) (q p : E4) = 1
      rw [hq,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
      norm_num
    change mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → E4) (q p)
      ((Real.sqrt (gp.inner (q p) (q p : E4) (q p : E4)))⁻¹ • (q p : E4)) = (p : E4)
    erw [mfderiv_subtype_val_apply,hn,Real.sqrt_one,inv_one,one_smul,hq]
  have hn := pullback_four_normalizeAlong_localPullMetric g hp (o.restrictOpen U) o hpos q
    (fun y => (q y : E4)) (contMDiff_radialFieldAlong_onOpen U q) hne
  change DifferentialForm.pullback (T.comp v) (T.comp v).contMDiff (four g o) =
    DifferentialForm.pullback v v.contMDiff (four gp (o.restrictOpen U)) at hn
  rw [hv] at hn
  have hgp : gp = g.restrictOpen U := localPullMetric_subtype_val g U
  let A (k : SmoothRiemannianMetric (𝓡 4) U) :=
    DifferentialForm.pullback
      (normalizeAlong k q (fun y => (q y : E4)) (contMDiff_radialFieldAlong_onOpen U q) hne)
      (normalizeAlong k q (fun y => (q y : E4)) (contMDiff_radialFieldAlong_onOpen U q) hne).contMDiff
      (four k (o.restrictOpen U))
  have hh := congrArg A hgp
  exact hh.symm.trans hn.symm

/-- The flat radial angular integral is +1 even when the metric is supplied
only on an open neighborhood of the unit sphere. -/
theorem integral_four_normalizedRadial_flatOpen_sphere
    (U : TopologicalSpace.Opens E4) (q : C^∞⟮𝓡 3,S3;𝓡 4,U⟯)
    (hq : ∀ p : S3, (q p : E4) = (p : E4))
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let o := ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
    let hne : ∀ p : S3, (q p : E4) ≠ 0 := by
      intro p
      rw [hq]
      exact ne_zero_of_mem_unit_sphere p
    let u := normalizeAlong ((euclideanMetric (E := E4)).restrictOpen U) q
      (fun y => (q y : E4)) (contMDiff_radialFieldAlong_onOpen U q) hne
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback u u.contMDiff
        (four ((euclideanMetric (E := E4)).restrictOpen U) (o.restrictOpen U))) = 1 := by
  dsimp only
  rw [four_normalizedRadial_flatOpen_sphere U q hq]
  exact integral_four_euclideanRadialUnitSection σ

end IndexTheory.AngularForm
