import IndexTheory.Residue.ExactCylinderIdentityCoordinates
import IndexTheory.Integration.TopFormOpenDiffeomorphIntegral

/-! # The fixed-radius angular identity on an actual coordinate-ball image -/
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

/-- The exact angular identity on the actual image of a closed coordinate ball.
The positive coordinate diffeomorphism, metric and frame determine every map
and every integral in the formula. -/
theorem exactCylinderIdentity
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
    (u : C^∞⟮𝓡 3, S3; 𝓡 3, S3⟯) (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    let top : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ :=
      ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates hr hρ x))
        (b (boundaryCoordinates hr hρ x)) (hb (boundaryCoordinates hr hρ x)) (u x),
        (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
          ((boundaryCoordinates hr hρ).contMDiff.prodMk u.contMDiff)⟩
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
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let q : C^∞⟮𝓡 4, U; 𝓡 4, M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  have h := exactCylinderIdentityInCoordinates hr hρ g o q b hb hs ho u σ
  have hi := integralTopFormOn_openDiffeomorph euclideanMetric g
    (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
      (by simp)) o U V Φ hΦ (EulerForm.four g o)
    (s := (Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r)
    (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  rw [Set.image_image] at hi
  let top : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ :=
    ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates hr hρ x))
      (b (boundaryCoordinates hr hρ x)) (hb (boundaryCoordinates hr hρ x)) (u x),
      (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
        ((boundaryCoordinates hr hρ).contMDiff.prodMk u.contMDiff)⟩
  let a := integralTopForm σ (sphereOrientation 3 (by decide))
    (DifferentialForm.pullback top top.contMDiff (AngularForm.four g o))
  exact (congrArg (fun t : ℝ => a + t) hi).symm.trans h

end IndexTheory.Residue
