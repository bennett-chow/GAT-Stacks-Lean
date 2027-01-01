import IndexTheory.Residue.ContractionCylinder
import IndexTheory.Geometry.MetricFrameCoordinates

noncomputable section
open Bundle Manifold DifferentialGeometry Module Set Metric TopologicalSpace
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.Residue
local notation "V4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : V4) 1
private local instance : Fact (finrank ℝ V4 = 3+1) := ⟨by simp⟩

/-- The radius-r boundary in the supplied coordinate ball. -/
def boundaryCoordinates {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ) :
    ContMDiffMap (𝓡 3) (𝓡 4) S3 (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) ∞ := by
  let f : S3 → (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) := fun x => ⟨r • x.val, by
    change r • x.val ∈ ball (0 : V4) ρ
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp x.property,mul_one]
    exact hρ⟩
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun _ : S3 => r) := contMDiff_const
  have hx : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun x : S3 => x.val) := contMDiff_coe_sphere
  have hc : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun x : S3 => r • x.val) := ht.smul hx
  exact ⟨f,(ContMDiff.subtypeVal_comp_iff _ _).mp hc⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- The sphere map is the normalization of the actual field coefficients on the
boundary; the field may vanish anywhere inside the coordinate ball. -/
def normalizedBoundaryCoordinates {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : S3, W (boundaryCoordinates hr hρ x) ≠ 0) :
    ContMDiffMap (𝓡 3) (𝓡 3) S3 S3 ∞ :=
  normalizedFrameCoordinates g (q.comp (boundaryCoordinates hr hρ))
    (fun x => b (boundaryCoordinates hr hρ x)) (fun x => hb (boundaryCoordinates hr hρ x))
    (fun i => (hs i).comp (boundaryCoordinates hr hρ).contMDiff)
    (fun x => W (boundaryCoordinates hr hρ x))
    (hW.comp (boundaryCoordinates hr hρ).contMDiff) hne

/-- The constructed residue cylinder uses the actual normalized vector field
on its top face and keeps these same components throughout the radial contraction. -/
def fieldContractionCylinder {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : S3, W (boundaryCoordinates hr hρ x) ≠ 0) :
    ContMDiffMap ((𝓡 3).prod 𝓘(ℝ)) SModel (radialCylinderDomain ρ r) (MetricUnitTangent g) ∞ :=
  contractionCylinder ρ r g q b hb hs (normalizedBoundaryCoordinates hr hρ g q b hb hs W hW hne)

/-- The top vector is exactly the original field divided by its actual metric
norm, not merely a freely supplied sphere-valued map. -/
theorem vec_fieldContractionCylinder_one {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : S3, W (boundaryCoordinates hr hρ x) ≠ 0) (x : S3) :
    let y := boundaryCoordinates hr hρ x
    vec (fieldContractionCylinder hr hρ g q b hb hs W hW hne
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain hr hρ ⟨mem_univ _,by simp⟩⟩) =
        (Real.sqrt (g.inner (q y) (W y) (W y)))⁻¹ • W y := by
  intro y
  unfold fieldContractionCylinder
  rw [contractionCylinder_one hr hρ, vec_fiberParametrizationOfBasis]
  have h := normalizedFrameCoordinates_reconstruct g (q.comp (boundaryCoordinates hr hρ))
    (fun x => b (boundaryCoordinates hr hρ x)) (fun x => hb (boundaryCoordinates hr hρ x))
    (fun i => (hs i).comp (boundaryCoordinates hr hρ).contMDiff)
    (fun x => W (boundaryCoordinates hr hρ x))
    (hW.comp (boundaryCoordinates hr hρ).contMDiff) hne x
  change (∑ i, (normalizedBoundaryCoordinates hr hρ g q b hb hs W hW hne x).val i • b y i) =
    ‖frameCoordinates b W y‖⁻¹ • W y at h
  have hn : Real.sqrt (g.inner (q y) (W y) (W y)) = ‖frameCoordinates b W y‖ := by
    rw [← frameCoordinates_norm_sq g q b hb W y, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hn]
  exact h

theorem projection_fieldContractionCylinder {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : S3, W (boundaryCoordinates hr hρ x) ≠ 0) (z : radialCylinderDomain ρ r) :
    projection g (fieldContractionCylinder hr hρ g q b hb hs W hW hne z) =
      q (radialCylinderCoordinates ρ r z) := rfl

/-- The bottom face is the same normalized component map in the fixed central fiber. -/
theorem fieldContractionCylinder_zero {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric I M)
    (q : ContMDiffMap (𝓡 4) I (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) M ∞)
    (b : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → Basis (Fin 4) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (W : (y : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4)) → TangentSpace I (q y))
    (hW : ContMDiff (𝓡 4) I.tangent ∞ (fun y => (⟨q y,W y⟩ : TangentBundle I M)))
    (hne : ∀ x : S3, W (boundaryCoordinates hr hρ x) ≠ 0) (x : S3) :
    let y₀ : (⟨ball (0 : V4) ρ,isOpen_ball⟩ : Opens V4) := ⟨0,mem_ball_self (hr.trans hρ)⟩
    fieldContractionCylinder hr hρ g q b hb hs W hW hne
      ⟨(x,0),closedCylinder_subset_radialCylinderDomain hr hρ ⟨mem_univ _,by simp⟩⟩ =
      fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀)
        (normalizedBoundaryCoordinates hr hρ g q b hb hs W hW hne x) :=
  contractionCylinder_zero hr hρ g q b hb hs _ x

end IndexTheory.Residue
