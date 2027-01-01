import CylinderOrientation
import IndexTheory.Integration.CylinderStokes
import IndexTheory.Integration.UnitBallStokes
import IndexTheory.Tensor.TopFormPrimitive
import IndexTheory.Tensor.PullbackConstant
import IndexTheory.Topology.CylinderDomainAtlas
import IndexTheory.Integration.PositiveDilation
import IndexTheory.Integration.RadialCylinderIntegral
import IndexTheory.Integration.RadialCylinderRadiusIntegral
import IndexTheory.Integration.TopFormCompactIntegralExtension
import IndexTheory.Geometry.UnitSphereFrameSmoothness
import Mathlib.Geometry.Manifold.Instances.Sphere
import IndexTheory.Residue.ContractionCylinder
import IndexTheory.Geometry.MetricFrameCoordinates

/-! Generalization of the corresponding IndexTheory arguments in the pinned Forms source. -/

/-! # Radial cylinder integration without a polar-coordinate measure assumption -/
noncomputable section
set_option maxHeartbeats 1500000
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩

/-- Pulling any smooth top form through the actual radial contraction
cylinder gives its integral over the unit ball. The radial map collapses
the bottom face; its degeneracy there is handled by Stokes, not omitted. -/
theorem integralTopForm_radialCylinder_general
    (q : SmoothRiemannianMetric (𝓡 n) SN) (β : DifferentialForm (𝓡 (n+1)) EN (n+1)) :
    let C := Topology.cylinderBoundaryAtlas (n := n) (M := SN) (a := (0:ℝ)) (b := 1) zero_lt_one
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let h : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ)); 𝓡 (n+1), EN⟯ :=
      ⟨fun p => p.val.2 • p.val.1.val,
        (contMDiff_snd.comp C.contMDiff_subtype_val).smul
          (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation_general q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))))
      (DifferentialForm.pullback h h.contMDiff β) =
    integralTopFormOn euclideanMetric
      (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation (by simp))
      β (closedBall (0 : EN) 1) := by
  let C := Topology.cylinderBoundaryAtlas (n := n) (M := SN) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let h : C^∞⟮𝓡∂ (n+1), K; 𝓡 (n+1), EN⟯ := ⟨fun p => p.val.2 • p.val.1.val,
    (contMDiff_snd.comp C.contMDiff_subtype_val).smul
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  obtain ⟨α,hα⟩ := exists_primitive_topForm (n := n) (by simp : finrank ℝ EN = n+1) β
  have hStokes := C.integralTopForm_pullback_sub_eq_of_cylinder_general zero_lt_one q
    (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n))) α h
  have hu : h ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩ = (Subtype.val : SN → EN) := by
    funext x
    change (1:ℝ) • x.val = x.val
    exact one_smul ℝ x.val
  have hl : h ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩ = (fun _ : SN => (0:EN)) := by
    funext x
    change (0:ℝ) • x.val = 0
    exact zero_smul ℝ x.val
  have hc : DifferentialForm.pullback (IM := 𝓡 n) (fun _ : SN => (0:EN)) contMDiff_const α = 0 := by
    ext x v
    rw [DifferentialForm.pullback_apply, mfderiv_const]
    exact (α 0).toAlternatingMap.map_coord_zero (i := (0 : Fin n)) rfl
  simp only [hu,hl,hc,integralTopForm_zero,sub_zero,hα] at hStokes
  have hBall := integralTopFormOn_exteriorDerivative_unitBall q α
  rw [hα] at hBall
  exact hStokes.symm.trans hBall.symm

end IndexTheory
end

/-! # Radial cylinder integration without a polar-coordinate measure assumption -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩

/-- The actual radial contraction of a positive-radius ball transports the
top form integral exactly, including its degenerate bottom face. -/
theorem integralTopForm_radialCylinder_radius_general
    {r : ℝ} (hr : 0 < r) (q : SmoothRiemannianMetric (𝓡 n) SN) (β : DifferentialForm (𝓡 (n+1)) EN (n+1)) :
    let C := Topology.cylinderBoundaryAtlas (n := n) (M := SN) (a := (0:ℝ)) (b := 1) zero_lt_one
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let h : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ)); 𝓡 (n+1), EN⟯ :=
      ⟨fun p => (p.val.2 * r) • p.val.1.val,
        ((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
          (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation_general q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))))
      (DifferentialForm.pullback h h.contMDiff β) =
    integralTopFormOn euclideanMetric
      (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation (by simp))
      β (closedBall (0 : EN) r) := by
  let C := Topology.cylinderBoundaryAtlas (n := n) (M := SN) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let h : C^∞⟮𝓡∂ (n+1), K; 𝓡 (n+1), EN⟯ := ⟨fun p => (p.val.2 * r) • p.val.1.val,
    ((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  let D := (LinearEquiv.smulOfNeZero ℝ EN r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  let h₁ : C^∞⟮𝓡∂ (n+1), K; 𝓡 (n+1), EN⟯ := ⟨fun p => p.val.2 • p.val.1.val,
    (contMDiff_snd.comp C.contMDiff_subtype_val).smul
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  have he : D ∘ h₁ = h := by
    funext p
    change r • (p.val.2 • p.val.1.val) = (p.val.2 * r) • p.val.1.val
    rw [smul_smul, mul_comm]
  have hp : DifferentialForm.pullback h h.contMDiff β =
      DifferentialForm.pullback h₁ h₁.contMDiff
        (DifferentialForm.pullback D D.contMDiff β) := by
    simp only [← DifferentialForm.pullback_comp, he]
  change integralTopForm _ _ (DifferentialForm.pullback h h.contMDiff β) = _
  rw [hp]
  exact (integralTopForm_radialCylinder_general q
    (DifferentialForm.pullback D D.contMDiff β)).trans
      (integralTopFormOn_pullback_pos_smul_unitBall euclideanMetric euclideanMetric
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation (by simp) hr β)

end IndexTheory
end

/-! # Radial integration of a top form defined near a closed ball -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩

omit [NeZero n] in
private theorem radialCylinder_mem_closedBall {r : ℝ} (hr : 0 < r)
    (p : ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ))) :
    (p.val.2 * r) • p.val.1.val ∈ closedBall (0 : EN) r := by
  rw [mem_closedBall_zero_iff, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p.property.2.1 hr.le),
    mem_sphere_zero_iff_norm.mp p.val.1.property, mul_one]
  exact mul_le_of_le_one_left hr.le p.property.2.2

/-- The actual radial cylinder integrates any smooth top form on a neighborhood
of the closed ball, using the restricted Euclidean metric and orientation.
No extension of the given form is part of the input. -/
theorem integralTopForm_radialCylinder_restrictOpen_general
    {r : ℝ} (hr : 0 < r) (q : SmoothRiemannianMetric (𝓡 n) SN)
    (U : TopologicalSpace.Opens EN) (hBU : closedBall (0 : EN) r ⊆ U)
    (β : DifferentialForm (𝓡 (n+1)) U (n+1)) :
    let C := Topology.cylinderBoundaryAtlas (n := n) (M := SN) (a := (0:ℝ)) (b := 1) zero_lt_one
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 (n+1)) U.isOpen)
    let h : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ)); 𝓡 (n+1), U⟯ :=
      ⟨fun p => ⟨(p.val.2 * r) • p.val.1.val, hBU (radialCylinder_mem_closedBall hr p)⟩,
        (ContMDiff.subtypeVal_comp_iff U _).mp
          (((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
            (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val)))⟩
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation_general q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))))
      (DifferentialForm.pullback h h.contMDiff β) =
    integralTopFormOn ((euclideanMetric (E := EN)).restrictOpen U)
      ((ManifoldOrientation.modelSpace
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation (by simp)).restrictOpen U)
      β ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r) := by
  let C := Topology.cylinderBoundaryAtlas (n := n) (M := SN) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 (n+1)) U.isOpen)
  let h : C^∞⟮𝓡∂ (n+1), K; 𝓡 (n+1), U⟯ :=
    ⟨fun p => ⟨(p.val.2 * r) • p.val.1.val, hBU (radialCylinder_mem_closedBall hr p)⟩,
      (ContMDiff.subtypeVal_comp_iff U _).mp
        (((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
          (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val)))⟩
  let hE : C^∞⟮𝓡∂ (n+1), K; 𝓡 (n+1), EN⟯ :=
    ⟨fun p => (p.val.2 * r) • p.val.1.val,
      ((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
        (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  obtain ⟨γ,_,⟨V,hBV,_,hpoint⟩,hintegral⟩ :=
    exists_compactSupport_integral_extension_on_isCompact euclideanMetric
      (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
        (by simp)) U β (isCompact_closedBall 0 r) hBU
  have hp : DifferentialForm.pullback h h.contMDiff β =
      DifferentialForm.pullback hE hE.contMDiff γ := by
    have hp' : DifferentialForm.pullback h h.contMDiff β =
        DifferentialForm.pullback h h.contMDiff
          (DifferentialForm.pullback (Subtype.val : U → EN) contMDiff_subtype_val γ) := by
      apply ContMDiffSection.ext
      intro p
      rw [DifferentialForm.pullback_apply, DifferentialForm.pullback_apply,
        DifferentialForm.pullback_apply, mfderiv_subtype_val]
      rw [← hpoint (h p) (hBV (radialCylinder_mem_closedBall hr p))]
      rfl
    exact hp'.trans (DifferentialForm.pullback_comp h h.contMDiff
      (Subtype.val : U → EN) contMDiff_subtype_val γ).symm
  change integralTopForm _ _ (DifferentialForm.pullback h h.contMDiff β) = _
  rw [hp]
  exact (integralTopForm_radialCylinder_radius_general hr q γ).trans hintegral

end IndexTheory
end

noncomputable section
open Bundle Manifold DifferentialGeometry Module Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.Residue
variable {n : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => Metric.sphere (0 : VN) 1
private local instance : Fact (finrank ℝ VN = n+1) := ⟨by simp⟩

/-- The actual radial coordinate map, with sphere variable first and time second. -/
def radialCylinderMap_general (r : ℝ) : ContMDiffMap ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) (SN × ℝ) VN ∞ :=
  ⟨fun z => (z.2 * r) • z.1.val,
    (contMDiff_snd.mul contMDiff_const).smul (contMDiff_coe_sphere.comp contMDiff_fst)⟩

/-- The maximal open radial cylinder staying in the specified coordinate ball. -/
def radialCylinderDomain_general (ρ r : ℝ) : Opens (SN × ℝ) :=
  ⟨(radialCylinderMap_general (n := n) r) ⁻¹' ball (0 : VN) ρ,
    isOpen_ball.preimage (radialCylinderMap_general (n := n) r).contMDiff.continuous⟩

/-- The closed cylinder lies inside this actual open smoothness neighborhood. -/
theorem closedCylinder_subset_radialCylinderDomain_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ) :
    (univ ×ˢ Icc (0 : ℝ) 1 : Set (SN × ℝ)) ⊆ radialCylinderDomain_general (n := n) ρ r := by
  rintro ⟨x,t⟩ ⟨_,ht⟩
  change (t*r) • x.val ∈ ball (0 : VN) ρ
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ht.1 hr.le), mem_sphere_zero_iff_norm.mp x.property, mul_one]
  exact (mul_le_of_le_one_left hr.le ht.2).trans_lt hρ

/-- Radial coordinates as a smooth map into the coordinate ball. -/
def radialCylinderCoordinates_general (ρ r : ℝ) :
    ContMDiffMap ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) (radialCylinderDomain_general (n := n) ρ r)
      (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) ∞ :=
  ⟨fun z => ⟨radialCylinderMap_general (n := n) r z.val,z.property⟩,
    (ContMDiff.subtypeVal_comp_iff _ _).mp
      ((radialCylinderMap_general (n := n) r).contMDiff.comp contMDiff_subtype_val)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

open DifferentialGeometry.MetricUnitTangent

/-- The actual contraction cylinder in the metric unit tangent bundle. Its
base follows radial coordinates while its frame components remain fixed. -/
def contractionCylinder_general (ρ r : ℝ) (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I ((⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 n) (𝓡 n) SN SN ∞) :
    ContMDiffMap ((𝓡 n).prod 𝓘(ℝ)) SModel (radialCylinderDomain_general (n := n) ρ r) (MetricUnitTangent g) ∞ := by
  let f := fun z : radialCylinderDomain_general (n := n) ρ r =>
    fiberParametrizationOfBasis g (q (radialCylinderCoordinates_general (n := n) ρ r z))
      (b (radialCylinderCoordinates_general (n := n) ρ r z)) (hb (radialCylinderCoordinates_general (n := n) ρ r z)) (u z.val.1)
  refine ⟨f, ?_⟩
  exact (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
    ((radialCylinderCoordinates_general (n := n) ρ r).contMDiff.prodMk
      (u.contMDiff.comp (contMDiff_fst.comp contMDiff_subtype_val)))

theorem projection_contractionCylinder_general (ρ r : ℝ) (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I ((⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 n) (𝓡 n) SN SN ∞) (z : radialCylinderDomain_general (n := n) ρ r) :
    projection g (contractionCylinder_general ρ r g q b hb hs u z) =
      q (radialCylinderCoordinates_general (n := n) ρ r z) := rfl

/-- The moving vector has precisely the specified unit frame components. -/
theorem vec_contractionCylinder_general (ρ r : ℝ) (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I ((⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 n) (𝓡 n) SN SN ∞) (z : radialCylinderDomain_general (n := n) ρ r) :
    vec (contractionCylinder_general ρ r g q b hb hs u z) =
      ∑ i, (u z.val.1).val i • b (radialCylinderCoordinates_general (n := n) ρ r z) i :=
  vec_fiberParametrizationOfBasis g _ _ (hb (radialCylinderCoordinates_general (n := n) ρ r z)) (u z.val.1)

/-- At time zero the cylinder is the fixed fiber parametrization at the center. -/
theorem contractionCylinder_zero_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I ((⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 n) (𝓡 n) SN SN ∞) (x : SN) :
    let y₀ : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) := ⟨0, mem_ball_self (hr.trans hρ)⟩
    contractionCylinder_general ρ r g q b hb hs u
      ⟨(x,0),closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ ⟨mem_univ _,by simp⟩⟩ =
        fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀) (u x) := by
  intro y₀
  change fiberParametrizationOfBasis g (q _) (b _) (hb _) (u x) = _
  have hy : radialCylinderCoordinates_general (n := n) ρ r
      ⟨(x,0),closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ ⟨mem_univ _,by simp⟩⟩ = y₀ := by
    apply Subtype.ext
    change (0*r) • x.val = 0
    simp
  rw [hy]

/-- At time one the cylinder is the original frame-coordinate boundary map. -/
theorem contractionCylinder_one_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I ((⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 n) (𝓡 n) SN SN ∞) (x : SN) :
    let y₀ : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) :=
      ⟨r • x.val, by
        change r • x.val ∈ ball (0 : VN) ρ
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          mem_sphere_zero_iff_norm.mp x.property, mul_one]
        exact hρ⟩
    contractionCylinder_general ρ r g q b hb hs u
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ ⟨mem_univ _,by simp⟩⟩ =
        fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀) (u x) := by
  intro y₀
  change fiberParametrizationOfBasis g (q _) (b _) (hb _) (u x) = _
  have hy : radialCylinderCoordinates_general (n := n) ρ r
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ ⟨mem_univ _,by simp⟩⟩ = y₀ := by
    apply Subtype.ext
    change (1*r) • x.val = r • x.val
    simp
  rw [hy]

end IndexTheory.Residue
end

noncomputable section
open Bundle Manifold DifferentialGeometry Module Set Metric TopologicalSpace
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.Residue
variable {n : ℕ}
local notation "VN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => Metric.sphere (0 : VN) 1
private local instance : Fact (finrank ℝ VN = n+1) := ⟨by simp⟩

/-- The radius-r boundary in the supplied coordinate ball. -/
def boundaryCoordinates_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ) :
    ContMDiffMap (𝓡 n) (𝓡 (n+1)) SN (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) ∞ := by
  let f : SN → (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) := fun x => ⟨r • x.val, by
    change r • x.val ∈ ball (0 : VN) ρ
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp x.property,mul_one]
    exact hρ⟩
  have ht : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun _ : SN => r) := contMDiff_const
  have hx : ContMDiff (𝓡 n) (𝓡 (n+1)) ∞ (fun x : SN => x.val) := contMDiff_coe_sphere
  have hc : ContMDiff (𝓡 n) (𝓡 (n+1)) ∞ (fun x : SN => r • x.val) := ht.smul hx
  exact ⟨f,(ContMDiff.subtypeVal_comp_iff _ _).mp hc⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- The sphere map is the normalization of the actual field coefficients on the
boundary; the field may vanish anywhere inside the coordinate ball. -/
def normalizedBoundaryCoordinates_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : SN, W (boundaryCoordinates_general hr hρ x) ≠ 0) :
    ContMDiffMap (𝓡 n) (𝓡 n) SN SN ∞ :=
  normalizedFrameCoordinates g (q.comp (boundaryCoordinates_general hr hρ))
    (fun x => b (boundaryCoordinates_general hr hρ x)) (fun x => hb (boundaryCoordinates_general hr hρ x))
    (fun i => (hs i).comp (boundaryCoordinates_general hr hρ).contMDiff)
    (fun x => W (boundaryCoordinates_general hr hρ x))
    (hW.comp (boundaryCoordinates_general hr hρ).contMDiff) hne

/-- The constructed residue cylinder uses the actual normalized vector field
on its top face and keeps these same components throughout the radial contraction. -/
def fieldContractionCylinder_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : SN, W (boundaryCoordinates_general hr hρ x) ≠ 0) :
    ContMDiffMap ((𝓡 n).prod 𝓘(ℝ)) SModel (radialCylinderDomain_general (n := n) ρ r) (MetricUnitTangent g) ∞ :=
  contractionCylinder_general ρ r g q b hb hs (normalizedBoundaryCoordinates_general hr hρ g q b hb hs W hW hne)

/-- The top vector is exactly the original field divided by its actual metric
norm, not merely a freely supplied sphere-valued map. -/
theorem vec_fieldContractionCylinder_one_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : SN, W (boundaryCoordinates_general hr hρ x) ≠ 0) (x : SN) :
    let y := boundaryCoordinates_general hr hρ x
    vec (fieldContractionCylinder_general hr hρ g q b hb hs W hW hne
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ ⟨mem_univ _,by simp⟩⟩) =
        (Real.sqrt (g.inner (q y) (W y) (W y)))⁻¹ • W y := by
  intro y
  unfold fieldContractionCylinder_general
  rw [contractionCylinder_one_general hr hρ, vec_fiberParametrizationOfBasis]
  have h := normalizedFrameCoordinates_reconstruct g (q.comp (boundaryCoordinates_general hr hρ))
    (fun x => b (boundaryCoordinates_general hr hρ x)) (fun x => hb (boundaryCoordinates_general hr hρ x))
    (fun i => (hs i).comp (boundaryCoordinates_general hr hρ).contMDiff)
    (fun x => W (boundaryCoordinates_general hr hρ x))
    (hW.comp (boundaryCoordinates_general hr hρ).contMDiff) hne x
  change (∑ i, (normalizedBoundaryCoordinates_general hr hρ g q b hb hs W hW hne x).val i • b y i) =
    ‖frameCoordinates b W y‖⁻¹ • W y at h
  have hn : Real.sqrt (g.inner (q y) (W y) (W y)) = ‖frameCoordinates b W y‖ := by
    rw [← frameCoordinates_norm_sq g q b hb W y, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hn]
  exact h

theorem projection_fieldContractionCylinder_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : SN, W (boundaryCoordinates_general hr hρ x) ≠ 0) (z : radialCylinderDomain_general (n := n) ρ r) :
    projection g (fieldContractionCylinder_general hr hρ g q b hb hs W hW hne z) =
      q (radialCylinderCoordinates_general (n := n) ρ r z) := rfl

/-- The bottom face is the same normalized component map in the fixed central fiber. -/
theorem fieldContractionCylinder_zero_general {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 (n+1)) I (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) M ∞)
    (b : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 (n+1)) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : SN, W (boundaryCoordinates_general hr hρ x) ≠ 0) (x : SN) :
    let y₀ : (⟨ball (0 : VN) ρ,isOpen_ball⟩ : Opens VN) := ⟨0,mem_ball_self (hr.trans hρ)⟩
    fieldContractionCylinder_general hr hρ g q b hb hs W hW hne
      ⟨(x,0),closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ ⟨mem_univ _,by simp⟩⟩ =
      fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀)
        (normalizedBoundaryCoordinates_general hr hρ g q b hb hs W hW hne x) :=
  contractionCylinder_zero_general hr hρ g q b hb hs _ x

end IndexTheory.Residue
end
