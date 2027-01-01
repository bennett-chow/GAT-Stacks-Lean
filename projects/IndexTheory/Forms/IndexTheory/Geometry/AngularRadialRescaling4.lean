import IndexTheory.Topology.OrthogonalExteriorSphere
import IndexTheory.Topology.SphereOpenInclusion
import IndexTheory.Integration.TopFormIntegral
import DifferentialGeometry.Topology.Manifold.SphereOrientation
import IndexTheory.Topology.ModelOrientation
import IndexTheory.Geometry.MetricFixedOpenRescale
import IndexTheory.Geometry.AngularFormNaturality
import IndexTheory.Geometry.AngularScaling4
import IndexTheory.Geometry.AngularRadialFirstJet
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Actual radial angular forms under metric dilation -/
noncomputable section
open Set Manifold Metric Module DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable (U A : TopologicalSpace.Opens E4)
  (R : ℝ) (hR : 0 < R)
  (hA : A ≤ (⟨(fun x : E4 => R • x) ⁻¹' U,
    U.isOpen.preimage (show Continuous (fun x : E4 => R • x) from
      (R • ContinuousLinearMap.id ℝ E4).continuous)⟩ : TopologicalSpace.Opens E4))

private def dilationMap : C^∞⟮𝓡 4,A;𝓡 4,U⟯ :=
  ⟨fun x => ⟨R • (x : E4),hA x.property⟩,
    fun _ => codRestr_contMDiffAt (f := fun y : A => R • (y : E4)) (V := U)
      (fun y : A => hA y.property)
      (((R • ContinuousLinearMap.id ℝ E4).contDiff (n := ∞)).contMDiff.comp
        (contMDiff_subtype_val (I := 𝓡 4))).contMDiffAt⟩

include hR in
private theorem dilationMap_localDiffeomorph :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (dilationMap U A R hA) := by
  let e := (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne') : E4 ≃L[ℝ] E4)
  have he := isLocalDiffeomorph_comp e.toDiffeomorph.isLocalDiffeomorph
    (isLocalDiffeomorph_subtype_val A)
  intro x
  exact isLocalDiffeomorphAt_subtypeCodRestrict (V := U)
    (f := fun y : A => R • (y : E4)) (fun y : A => hA y.property) (he x)

private theorem mfderiv_dilationMap (x : A) :
    mfderiv (𝓡 4) (𝓡 4) (dilationMap U A R hA) x =
      R • (ContinuousLinearMap.id ℝ E4) := by
  rw [← mfderiv_subtypeVal_comp]
  change mfderiv (𝓡 4) (𝓡 4) (fun y : A => R • (y : E4)) x = _
  rw [mfderiv_restrict_open]
  change mfderiv (𝓡 4) (𝓡 4) (R • ContinuousLinearMap.id ℝ E4) (x : E4) = _
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

private theorem dilationMap_positive (x : A) :
    Orientation.map (Fin 4)
      ((dilationMap_localDiffeomorph U A R hR hA).mfderivToContinuousLinearEquiv
        (by simp) x).toLinearEquiv
      (((ManifoldOrientation.modelSpace
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A).orientation x) =
      (((ManifoldOrientation.modelSpace
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen U).orientation
          (dilationMap U A R hA x)) := by
  let L := LinearEquiv.smulOfNeZero ℝ E4 R hR.ne'
  have hd : ((dilationMap_localDiffeomorph U A R hR hA).mfderivToContinuousLinearEquiv
      (by simp) x).toLinearEquiv = L := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 4) (𝓡 4) (dilationMap U A R hA) x v = R • v
    rw [mfderiv_dilationMap]
    rfl
  change Orientation.map (Fin 4) _ (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  rw [hd]
  apply (Orientation.map_eq_iff_det_pos _ L (by simp)).mpr
  change 0 < LinearMap.det (R • (LinearMap.id : E4 →ₗ[ℝ] E4))
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  exact pow_pos hR _

include hA in
private theorem rescaleMetricOnFixedOpen_eq_scaled_dilationPullback
    (g : SmoothRiemannianMetric (𝓡 4) U) :
    rescaleMetricOnFixedOpen U A g R =
      scaleMetric (R^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hR))
        (localPullMetric g (dilationMap U A R hA)
          (dilationMap_localDiffeomorph U A R hR hA)) := by
  classical
  unfold rescaleMetricOnFixedOpen
  rw [dite_eq_left ⟨hR,hA⟩]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change E4 at v w
  erw [rescaleMetricOnOpen_restrictSubset_inner]
  erw [scaleMetric_inner,localPullMetric_inner,mfderiv_dilationMap]
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := g.inner ⟨R • (x : E4),hA x.property⟩
  change B v w = (R^2)⁻¹ * B (R • v) (R • w)
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp

section Source
variable {F B P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] {J : ModelWithCorners ℝ F B}
  [TopologicalSpace P] [ChartedSpace B P] [IsManifold J ∞ P]

include hA in
/-- The actual radial angular form on a dilated map equals the radial angular
form for the actual rescaled metric. The point law fixes the dilation, while
its differential, positive orientation and metric compatibility are derived. -/
theorem pullback_normalizedRadial_rescaleMetricOnFixedOpen
    (g : SmoothRiemannianMetric (𝓡 4) U)
    (q : C^∞⟮J,P;𝓡 4,A⟯) (qR : C^∞⟮J,P;𝓡 4,U⟯)
    (hqR : ∀ x, (qR x : E4) = R • (q x : E4))
    (hne : ∀ x, (q x : E4) ≠ 0) :
    let oA := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A
    let oU := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen U
    let hneR : ∀ x, (qR x : E4) ≠ 0 := by
      intro x
      rw [hqR]
      exact smul_ne_zero hR.ne' (hne x)
    let u := normalizeAlong (rescaleMetricOnFixedOpen U A g R) q (fun x => (q x : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    let uR := normalizeAlong g qR (fun x => (qR x : E4))
      (contMDiff_radialFieldAlong_onOpen U qR) hneR
    DifferentialForm.pullback uR uR.contMDiff (four g oU) =
      DifferentialForm.pullback u u.contMDiff (four (rescaleMetricOnFixedOpen U A g R) oA) := by
  intro oA oU hneR u uR
  let f := dilationMap U A R hA
  let hf := dilationMap_localDiffeomorph U A R hR hA
  let gm := localPullMetric g f hf
  let V := fun x : P => (q x : E4)
  let hV := contMDiff_radialFieldAlong_onOpen A q
  let v := normalizeAlong gm q V hV hne
  let T := mapLocalIsometry gm g hf (localPullMetric_inner g f hf)
  have hb (x : P) : f (q x) = qR x := Subtype.ext (hqR x).symm
  have hd (x : P) : mfderiv (𝓡 4) (𝓡 4) f (q x) (q x : E4) = (qR x : E4) := by
    rw [mfderiv_dilationMap]
    exact (hqR x).symm
  have hm (x : P) : gm.inner (q x) (q x : E4) (q x : E4) =
      g.inner (qR x) (qR x : E4) (qR x : E4) := by
    change g.inner (f (q x)) (mfderiv (𝓡 4) (𝓡 4) f (q x) (q x : E4))
      (mfderiv (𝓡 4) (𝓡 4) f (q x) (q x : E4)) = _
    rw [hd,hb]
  have hmap : T.comp v = uR := by
    apply ContMDiffMap.ext
    intro x
    apply Subtype.ext
    refine Bundle.TotalSpace.ext (hb x) ?_
    apply heq_of_eq
    change mfderiv (𝓡 4) (𝓡 4) f (q x)
        ((Real.sqrt (gm.inner (q x) (q x : E4) (q x : E4)))⁻¹ • (q x : E4)) =
      (Real.sqrt (g.inner (qR x) (qR x : E4) (qR x : E4)))⁻¹ • (qR x : E4)
    erw [map_smul,hd,hm]
    rfl
  have hn := pullback_four_normalizeAlong_localPullMetric g hf oA oU
    (dilationMap_positive U A R hR hA) q V hV hne
  change DifferentialForm.pullback (T.comp v) (T.comp v).contMDiff (four g oU) =
    DifferentialForm.pullback v v.contMDiff (four gm oA) at hn
  rw [hmap] at hn
  let H := fun gA : SmoothRiemannianMetric (𝓡 4) A =>
    DifferentialForm.pullback (normalizeAlong gA q V hV hne)
      (normalizeAlong gA q V hV hne).contMDiff (four gA oA)
  have hscaled : H (rescaleMetricOnFixedOpen U A g R) = H gm := by
    calc
      _ = H (scaleMetric (R^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hR)) gm) :=
        congrArg H (rescaleMetricOnFixedOpen_eq_scaled_dilationPullback U A R hR hA g)
      _ = _ := pullback_normalizeAlong_scaleMetric (R^2)⁻¹
        (inv_pos.mpr (sq_pos_of_pos hR)) gm oA q V hV hne
  exact hn.trans hscaled.symm

end Source

private instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
local notation "S3" => sphere (0 : E4) 1

include hA in
/-- The radial angular integral is exactly preserved when the actual end
metric and radius sphere are rescaled together onto one fixed open set. -/
theorem integral_normalizedRadial_rescaleMetricOnFixedOpen
    (g : SmoothRiemannianMetric (𝓡 4) U)
    (q : C^∞⟮𝓡 3,S3;𝓡 4,A⟯) (qR : C^∞⟮𝓡 3,S3;𝓡 4,U⟯)
    (hqR : ∀ x, (qR x : E4) = R • (q x : E4))
    (hne : ∀ x, (q x : E4) ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let oA := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A
    let oU := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen U
    let hneR : ∀ x, (qR x : E4) ≠ 0 := by
      intro x
      rw [hqR]
      exact smul_ne_zero hR.ne' (hne x)
    let u := normalizeAlong (rescaleMetricOnFixedOpen U A g R) q (fun x => (q x : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    let uR := normalizeAlong g qR (fun x => (qR x : E4))
      (contMDiff_radialFieldAlong_onOpen U qR) hneR
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback uR uR.contMDiff (four g oU)) =
      integralTopForm σ (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback u u.contMDiff (four (rescaleMetricOnFixedOpen U A g R) oA)) := by
  exact congrArg (integralTopForm σ (sphereOrientation 3 (by decide)))
    (pullback_normalizedRadial_rescaleMetricOnFixedOpen U A R hR hA g q qR hqR hne)

end IndexTheory.AngularForm

namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
variable (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Ext" => (TopologicalSpace.Opens.mk
  (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- At every sufficiently large physical radius, the actual exterior sphere
integral equals the fixed standard-annulus integral for the same rescaled
metric. The threshold derives annulus containment and fixes both radial maps. -/
theorem integral_exteriorSphere_eq_rescaled_annulus
    (g : SmoothRiemannianMetric (𝓡 4) Ext)
    (R : ℝ) (hRadius : 2*R₀ < R)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let A : TopologicalSpace.Opens E4 :=
      ⟨{x | (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2},
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)⟩
    let hS : sphere (0 : E4) 1 ⊆ (A : Set E4) := by
      intro x hx
      change (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2
      rw [mem_sphere_zero_iff_norm.mp hx]
      norm_num
    let q := sphereInclusionToOpen (n := 3) A hS
    let qR := exteriorSphereMap R₀ hR₀ R (by linarith)
    let oA := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A
    let oU := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen Ext
    let hne : ∀ x : S3, (q x : E4) ≠ 0 := fun x => ne_zero_of_mem_unit_sphere x
    let hneR : ∀ x : S3, (qR x : E4) ≠ 0 := by
      intro x
      change R • (x : E4) ≠ 0
      exact smul_ne_zero (by linarith : R ≠ 0) (ne_zero_of_mem_unit_sphere x)
    let u := normalizeAlong (rescaleMetricOnFixedOpen Ext A g R) q (fun x => (q x : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    let uR := normalizeAlong g qR (fun x => (qR x : E4))
      (contMDiff_radialFieldAlong_onOpen Ext qR) hneR
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback uR uR.contMDiff (four g oU)) =
      integralTopForm σ (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback u u.contMDiff (four (rescaleMetricOnFixedOpen Ext A g R) oA)) := by
  intro A hS q qR oA oU hne hneR u uR
  have hR : 0 < R := by linarith
  have hA : A ≤ (⟨(fun x : E4 => R • x) ⁻¹' Ext,
      (Ext).isOpen.preimage (R • ContinuousLinearMap.id ℝ E4).continuous⟩ :
        TopologicalSpace.Opens E4) := by
    intro x hx
    change R₀ < ‖R • x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    have hl : (1/2 : ℝ) < ‖x‖ := hx.1
    have hm := mul_lt_mul_of_pos_left hl hR
    linarith
  exact integral_normalizedRadial_rescaleMetricOnFixedOpen Ext A R hR hA g q qR
    (fun _ => rfl) hne σ

end IndexTheory.AngularForm
