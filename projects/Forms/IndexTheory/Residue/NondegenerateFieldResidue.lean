import IndexTheory.Residue.ActualFieldCylinderIdentity
import IndexTheory.Residue.NondegenerateLocalIndex
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-! # Residues of a nondegenerate field in an oriented orthonormal frame -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent DifferentialGeometry.LocalDegree

namespace IndexTheory.Residue
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M]

/-- Near a nondegenerate zero, the normalized actual frame components have
sphere integral equal to their independently defined homological local degree.
The extension outside the coordinate ball is fixed and is used only to invoke
the Euclidean local-degree API. -/
theorem exists_normalizedBoundary_integral_eq_localDegree
    {ρ : ℝ} (hρ : 0 < ρ)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (q : C^∞⟮𝓡 4, (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4); 𝓡 4, M⟯)
    (b : (y : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4)) → Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨q y,b y i⟩ : TangentBundle (𝓡 4) M)))
    (W : (y : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4)) → TangentSpace (𝓡 4) (q y))
    (hW : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨q y,W y⟩ : TangentBundle (𝓡 4) M)))
    (hzero : W ⟨0,mem_ball_self hρ⟩ = 0)
    (hdet : LinearMap.det (fderiv ℝ
      (Function.extend (Subtype.val : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4) → E4)
        (frameCoordinates b W) (fun _ => 0)) 0).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let f := Function.extend
      (Subtype.val : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4) → E4)
      (frameCoordinates b W) (fun _ => 0)
    ∃ h : isolatedZero f 0, ∃ R > 0, ∃ hR : R < ρ,
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : S3, W (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR) x) ≠ 0,
        let u := normalizedBoundaryCoordinates r.property.1 (r.property.2.trans_lt hR)
          g q b hb hs W hW hne
        integralTopForm σ (sphereOrientation 3 (by decide))
          (DifferentialForm.pullback u u.contMDiff
            ((1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
              (Subtype.val : S3 → E4) contMDiff_coe_sphere
              (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet))) =
          (euclideanLocalDegree f 0 h : ℝ) := by
  let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
  let f : E4 → E4 := Function.extend (Subtype.val : U → E4) (frameCoordinates b W) (fun _ => 0)
  have hext : f ∘ (Subtype.val : U → E4) = frameCoordinates b W :=
    Function.extend_comp Subtype.val_injective _ _
  have hf : ContDiffOn ℝ ∞ f (ball (0 : E4) ρ) := by
    intro x hx
    have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (f ∘ (Subtype.val : U → E4)) ⟨x,hx⟩ := by
      rw [hext]
      exact (contMDiff_frameCoordinates g q b hb hs W hW).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hc)).contDiffWithinAt
  have hf0 : f 0 = 0 := by
    have h := congrFun hext ⟨0,mem_ball_self hρ⟩
    change f 0 = frameCoordinates b W ⟨0,mem_ball_self hρ⟩ at h
    rw [h]
    simp [frameCoordinates,hzero]
  obtain ⟨h,A,hA,hAb,hn,hint⟩ := exists_sphere_integral_eq_localDegree hf0 isOpen_ball
    (mem_ball_self hρ) hf hdet σ
  let R := min A (ρ / 2)
  have hRpos : 0 < R := lt_min hA (half_pos hρ)
  have hRρ : R < ρ := (min_le_right A (ρ/2)).trans_lt (half_lt_self hρ)
  refine ⟨h,R,hRpos,hRρ,?_⟩
  intro r
  let rA : Ioc (0 : ℝ) A := ⟨r.val,r.property.1,r.property.2.trans (min_le_left _ _)⟩
  have hfc (x : S3) : f (r.val • x.val) =
      frameCoordinates b W (boundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ) x) :=
    congrFun hext (boundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ) x)
  have hnW : ∀ x : S3, W (boundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ) x) ≠ 0 := by
    intro x hx
    have hfx := hn (r.val • x.val) (by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg r.property.1.le,
        mem_sphere_zero_iff_norm.mp x.property,mul_one]
      exact rA.property.2) (smul_ne_zero r.property.1.ne' (ne_zero_of_mem_unit_sphere x))
    rw [hfc x] at hfx
    exact hfx (by simp [frameCoordinates,hx])
  refine ⟨hnW,?_⟩
  let u := normalizedBoundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ)
    g q b hb hs W hW hnW
  have hu : u = smoothSphereMap (n := 3) (m := 3) isOpen_ball hf hAb hn rA := by
    apply ContMDiffMap.ext
    intro x
    apply Subtype.ext
    rw [smoothSphereMap_apply,zero_add]
    change ‖frameCoordinates b W (boundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ) x)‖⁻¹ •
      frameCoordinates b W (boundaryCoordinates r.property.1 (r.property.2.trans_lt hRρ) x) =
        ‖f (r.val • x.val)‖⁻¹ • f (r.val • x.val)
    rw [hfc x]
  have huF := congrArg (fun v : C^∞⟮𝓡 3, S3; 𝓡 3, S3⟯ =>
    DifferentialForm.pullback v v.contMDiff
      ((1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
        (Subtype.val : S3 → E4) contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet))) hu
  exact (congrArg (integralTopForm σ (sphereOrientation 3 (by decide))) huF).trans (hint rA)

variable [T2Space M] [SigmaCompactSpace M]

/-- The actual normalized field's angular boundary integral plus the Euler
integral over the same coordinate ball equals the independent homological local
degree of its orthonormal components, for every sufficiently small radius. -/
theorem exists_field_residue_eq_localDegree
    {ρ : ℝ} (hρ : 0 < ρ)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (V : Opens M)
    (Φ : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4) ≃ₘ⟮𝓡 4,𝓡 4⟯ V)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        (by simp)).restrictOpen ⟨ball (0 : E4) ρ,isOpen_ball⟩) (o.restrictOpen V))
    (b : (y : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4)) →
      Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 4) M)))
    (ho : (b ⟨0,mem_ball_self hρ⟩).orientation =
      o.orientation (Φ ⟨0,mem_ball_self hρ⟩).val)
    (W : (y : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4)) →
      TangentSpace (𝓡 4) (Φ y).val)
    (hW : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨(Φ y).val,W y⟩ : TangentBundle (𝓡 4) M)))
    (hzero : W ⟨0,mem_ball_self hρ⟩ = 0)
    (hdet : LinearMap.det (fderiv ℝ
      (Function.extend (Subtype.val : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4) → E4)
        (frameCoordinates b W) (fun _ => 0)) 0).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :

    let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    let f := Function.extend (Subtype.val : U → E4) (frameCoordinates b W) (fun _ => 0)
    ∃ h : isolatedZero f 0, ∃ R > 0, ∃ hR : R < ρ,
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : S3, W (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR) x) ≠ 0,
    let top := normalizeAlong g (q.comp (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR)))
      (fun x => W (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR) x))
      (hW.comp (boundaryCoordinates r.property.1 (r.property.2.trans_lt hR)).contMDiff) hne
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback top top.contMDiff (AngularForm.four g o)) +
    integralTopFormOn g o (EulerForm.four g o)
      (q '' ((Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r.val)) =
    (euclideanLocalDegree f 0 h : ℝ) := by
  let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  obtain ⟨h,R,hRpos,hRρ,hint⟩ := exists_normalizedBoundary_integral_eq_localDegree
    hρ g q b hb hs W hW hzero hdet σ
  refine ⟨h,R,hRpos,hRρ,?_⟩
  intro r
  obtain ⟨hne,hi⟩ := hint r
  refine ⟨hne,?_⟩
  exact (exactCylinderIdentity_of_field r.property.1 (r.property.2.trans_lt hRρ)
    g o V Φ hΦ b hb hs ho W hW hne σ).trans hi

end IndexTheory.Residue
