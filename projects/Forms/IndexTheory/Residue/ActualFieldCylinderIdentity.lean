import IndexTheory.Residue.ExactCylinderIdentity
import IndexTheory.Geometry.UnitTangentNormalization

/-! # The exact angular identity for an actual nonvanishing boundary field -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E4 × E4) - finrank ℝ ℝ) → ℝ)
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The boundary angular form is pulled back by the normalization of the actual
field. The sphere-map side uses that same field's orthonormal components. -/
theorem exactCylinderIdentity_of_field
    {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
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
    (ho : (b ⟨0,mem_ball_self (hr.trans hρ)⟩).orientation =
      o.orientation (Φ ⟨0,mem_ball_self (hr.trans hρ)⟩).val)
    (W : (y : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4)) →
      TangentSpace (𝓡 4) (Φ y).val)
    (hW : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨(Φ y).val,W y⟩ : TangentBundle (𝓡 4) M)))
    (hne : ∀ x : S3, W (boundaryCoordinates hr hρ x) ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    let u := normalizedBoundaryCoordinates hr hρ g q b hb hs W hW hne
    let top := normalizeAlong g (q.comp (boundaryCoordinates hr hρ))
      (fun x => W (boundaryCoordinates hr hρ x))
      (hW.comp (boundaryCoordinates hr hρ).contMDiff) hne
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback top top.contMDiff (AngularForm.four g o)) +
    integralTopFormOn g o (EulerForm.four g o)
      (q '' ((Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r)) =
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback u u.contMDiff
        ((1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
          (Subtype.val : S3 → E4) contMDiff_coe_sphere
          (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet))) := by
  let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  let u := normalizedBoundaryCoordinates hr hρ g q b hb hs W hW hne
  let top : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ :=
    ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates hr hρ x))
      (b (boundaryCoordinates hr hρ x)) (hb (boundaryCoordinates hr hρ x)) (u x),
      (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
        ((boundaryCoordinates hr hρ).contMDiff.prodMk u.contMDiff)⟩
  let N := normalizeAlong g (q.comp (boundaryCoordinates hr hρ))
    (fun x => W (boundaryCoordinates hr hρ x))
    (hW.comp (boundaryCoordinates hr hρ).contMDiff) hne
  have he : top = N := by
    apply ContMDiffMap.ext
    intro x
    apply Subtype.ext
    have hv := vec_fieldContractionCylinder_one hr hρ g q b hb hs W hW hne x
    change vec (contractionCylinder ρ r g q b hb hs u
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain hr hρ ⟨mem_univ _,by simp⟩⟩) = _ at hv
    rw [contractionCylinder_one hr hρ g q b hb hs u] at hv
    exact congrArg (fun v : TangentSpace (𝓡 4) (q (boundaryCoordinates hr hρ x)) =>
      (⟨q (boundaryCoordinates hr hρ x),v⟩ : TangentBundle (𝓡 4) M)) hv
  have hf := congrArg (fun f : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ =>
    DifferentialForm.pullback f f.contMDiff (AngularForm.four g o)) he
  have hi := congrArg (integralTopForm σ (sphereOrientation 3 (by decide))) hf
  have h := exactCylinderIdentity hr hρ g o V Φ hΦ b hb hs ho u σ
  exact (congrArg (fun t : ℝ => t + integralTopFormOn g o (EulerForm.four g o)
    (q '' ((Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r))) hi).symm.trans h

end IndexTheory.Residue
