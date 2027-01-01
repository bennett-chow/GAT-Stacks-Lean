import IndexTheory.Geometry.UnitSphereFrameSmoothness
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
open Bundle Manifold DifferentialGeometry Module Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.Residue

local notation "V4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : V4) 1
private local instance : Fact (finrank ℝ V4 = 3+1) := ⟨by simp⟩

/-- The actual radial coordinate map, with sphere variable first and time second. -/
def radialCylinderMap (r : ℝ) : ContMDiffMap ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (S3 × ℝ) V4 ∞ :=
  ⟨fun z => (z.2 * r) • z.1.val,
    (contMDiff_snd.mul contMDiff_const).smul (contMDiff_coe_sphere.comp contMDiff_fst)⟩

/-- The maximal open radial cylinder staying in the specified coordinate ball. -/
def radialCylinderDomain (ρ r : ℝ) : Opens (S3 × ℝ) :=
  ⟨(radialCylinderMap r) ⁻¹' ball (0 : V4) ρ,
    isOpen_ball.preimage (radialCylinderMap r).contMDiff.continuous⟩

/-- The closed cylinder lies inside this actual open smoothness neighborhood. -/
theorem closedCylinder_subset_radialCylinderDomain {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ) :
    (univ ×ˢ Icc (0 : ℝ) 1 : Set (S3 × ℝ)) ⊆ radialCylinderDomain ρ r := by
  rintro ⟨x,t⟩ ⟨_,ht⟩
  change (t*r) • x.val ∈ ball (0 : V4) ρ
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ht.1 hr.le), mem_sphere_zero_iff_norm.mp x.property, mul_one]
  exact (mul_le_of_le_one_left hr.le ht.2).trans_lt hρ

/-- Radial coordinates as a smooth map into the coordinate ball. -/
def radialCylinderCoordinates (ρ r : ℝ) :
    ContMDiffMap ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (radialCylinderDomain ρ r)
      (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) ∞ :=
  ⟨fun z => ⟨radialCylinderMap r z.val,z.property⟩,
    (ContMDiff.subtypeVal_comp_iff _ _).mp
      ((radialCylinderMap r).contMDiff.comp contMDiff_subtype_val)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

open DifferentialGeometry.MetricUnitTangent

/-- The actual contraction cylinder in the metric unit tangent bundle. Its
base follows radial coordinates while its frame components remain fixed. -/
def contractionCylinder (ρ r : ℝ) (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I ((⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 3) (𝓡 3) S3 S3 ∞) :
    ContMDiffMap ((𝓡 3).prod 𝓘(ℝ)) SModel (radialCylinderDomain ρ r) (MetricUnitTangent g) ∞ := by
  let f := fun z : radialCylinderDomain ρ r =>
    fiberParametrizationOfBasis g (q (radialCylinderCoordinates ρ r z))
      (b (radialCylinderCoordinates ρ r z)) (hb (radialCylinderCoordinates ρ r z)) (u z.val.1)
  refine ⟨f, ?_⟩
  exact (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
    ((radialCylinderCoordinates ρ r).contMDiff.prodMk
      (u.contMDiff.comp (contMDiff_fst.comp contMDiff_subtype_val)))

theorem projection_contractionCylinder (ρ r : ℝ) (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I ((⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 3) (𝓡 3) S3 S3 ∞) (z : radialCylinderDomain ρ r) :
    projection g (contractionCylinder ρ r g q b hb hs u z) =
      q (radialCylinderCoordinates ρ r z) := rfl

/-- The moving vector has precisely the specified unit frame components. -/
theorem vec_contractionCylinder (ρ r : ℝ) (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I ((⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 3) (𝓡 3) S3 S3 ∞) (z : radialCylinderDomain ρ r) :
    vec (contractionCylinder ρ r g q b hb hs u z) =
      ∑ i, (u z.val.1).val i • b (radialCylinderCoordinates ρ r z) i :=
  vec_fiberParametrizationOfBasis g _ _ (hb (radialCylinderCoordinates ρ r z)) (u z.val.1)

/-- At time zero the cylinder is the fixed fiber parametrization at the center. -/
theorem contractionCylinder_zero {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I ((⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 3) (𝓡 3) S3 S3 ∞) (x : S3) :
    let y₀ : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) := ⟨0, mem_ball_self (hr.trans hρ)⟩
    contractionCylinder ρ r g q b hb hs u
      ⟨(x,0),closedCylinder_subset_radialCylinderDomain hr hρ ⟨mem_univ _,by simp⟩⟩ =
        fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀) (u x) := by
  intro y₀
  change fiberParametrizationOfBasis g (q _) (b _) (hb _) (u x) = _
  have hy : radialCylinderCoordinates ρ r
      ⟨(x,0),closedCylinder_subset_radialCylinderDomain hr hρ ⟨mem_univ _,by simp⟩⟩ = y₀ := by
    apply Subtype.ext
    change (0*r) • x.val = 0
    simp
  rw [hy]

/-- At time one the cylinder is the original frame-coordinate boundary map. -/
theorem contractionCylinder_one {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I ((⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (u : ContMDiffMap (𝓡 3) (𝓡 3) S3 S3 ∞) (x : S3) :
    let y₀ : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) :=
      ⟨r • x.val, by
        change r • x.val ∈ ball (0 : V4) ρ
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          mem_sphere_zero_iff_norm.mp x.property, mul_one]
        exact hρ⟩
    contractionCylinder ρ r g q b hb hs u
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain hr hρ ⟨mem_univ _,by simp⟩⟩ =
        fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀) (u x) := by
  intro y₀
  change fiberParametrizationOfBasis g (q _) (b _) (hb _) (u x) = _
  have hy : radialCylinderCoordinates ρ r
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain hr hρ ⟨mem_univ _,by simp⟩⟩ = y₀ := by
    apply Subtype.ext
    change (1*r) • x.val = r • x.val
    simp
  rw [hy]

end IndexTheory.Residue
