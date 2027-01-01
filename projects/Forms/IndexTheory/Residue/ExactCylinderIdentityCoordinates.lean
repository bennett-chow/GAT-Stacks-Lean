import IndexTheory.Geometry.AngularCylinderTransgression
import IndexTheory.Integration.RadialCylinderLocalIntegral
import IndexTheory.Topology.SmoothDomainOpenInclusion
import IndexTheory.Geometry.AngularFiberIntegral
import IndexTheory.Residue.FieldContractionCylinder

/-! # The fixed-radius angular identity in smooth coordinates -/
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
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- The angular integral of the actual frame-coordinate boundary map, plus the
Euler integral in the coordinate ball, equals the normalized sphere integral
of those same components. A smooth coordinate map is sufficient; identifying
this coordinate integral with an image domain requires a separate change of variables. -/
theorem exactCylinderIdentityInCoordinates
    {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (q : C^∞⟮𝓡 4, (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4); 𝓡 4, M⟯)
    (b : (y : (⟨ball (0 : E4) ρ,isOpen_ball⟩ : Opens E4)) →
      Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨q y,b y i⟩ : TangentBundle (𝓡 4) M)))
    (ho : (b ⟨0,mem_ball_self (hr.trans hρ)⟩).orientation =
      o.orientation (q ⟨0,mem_ball_self (hr.trans hρ)⟩))
    (u : C^∞⟮𝓡 3, S3; 𝓡 3, S3⟯) (σ : SmoothRiemannianMetric (𝓡 3) S3) :
    let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
    let top : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ :=
      ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates hr hρ x))
        (b (boundaryCoordinates hr hρ x)) (hb (boundaryCoordinates hr hρ x)) (u x),
        (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
          ((boundaryCoordinates hr hρ).contMDiff.prodMk u.contMDiff)⟩
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback top top.contMDiff (AngularForm.four g o)) +
    integralTopFormOn ((euclideanMetric (E := E4)).restrictOpen U)
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        (by simp)).restrictOpen U)
      (DifferentialForm.pullback q q.contMDiff (EulerForm.four g o))
      ((Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r) =
    integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback u u.contMDiff
        ((1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
          (Subtype.val : S3 → E4) contMDiff_coe_sphere
          (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet))) := by
  let U : Opens E4 := ⟨ball (0 : E4) ρ,isOpen_ball⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  let top : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ :=
    ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates hr hρ x))
      (b (boundaryCoordinates hr hρ x)) (hb (boundaryCoordinates hr hρ x)) (u x),
      (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
        ((boundaryCoordinates hr hρ).contMDiff.prodMk u.contMDiff)⟩
  let C := Topology.cylinderBoundaryAtlas (n := 3) (M := S3) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let j := C.inclusionOpen (radialCylinderDomain ρ r)
    (closedCylinder_subset_radialCylinderDomain hr hρ)
  let H := (contractionCylinder ρ r g q b hb hs u).comp j
  let hrad := (radialCylinderCoordinates ρ r).comp j
  let y₀ : U := ⟨0,mem_ball_self (hr.trans hρ)⟩
  let F := fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀)
  have htop : H ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩ = top := by
    funext x
    exact contractionCylinder_one hr hρ g q b hb hs u x
  have hbottom : H ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩ = F ∘ u := by
    funext x
    exact contractionCylinder_zero hr hρ g q b hb hs u x
  have hprojection : projection g ∘ H = q ∘ hrad := rfl
  have hbulk := integralTopForm_radialCylinder_restrictOpen_four hr σ U
    (closedBall_subset_ball hρ) (DifferentialForm.pullback q q.contMDiff (EulerForm.four g o))
  change integralTopForm (C.inducedMetric (σ.prod (euclideanMetric (E := ℝ))))
    (C.orientation (timeFirstOrientation σ (sphereOrientation 3 (by decide))))
    (DifferentialForm.pullback hrad hrad.contMDiff
      (DifferentialForm.pullback q q.contMDiff (EulerForm.four g o))) = _ at hbulk
  have htrans := AngularForm.integral_four_cylinder zero_lt_one C σ
    (sphereOrientation 3 (by decide)) g o H
  have htB : H.comp (C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩) = top :=
    ContMDiffMap.coe_injective htop
  have hbB : H.comp (C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩) = F.comp u :=
    ContMDiffMap.coe_injective hbottom
  have hpB : (projection g).comp H = q.comp hrad :=
    ContMDiffMap.coe_injective hprojection
  have htF := congrArg (fun f : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ =>
    DifferentialForm.pullback f f.contMDiff (AngularForm.four g o)) htB
  have hbF := congrArg (fun f : C^∞⟮𝓡 3, S3; SModel, MetricUnitTangent g⟯ =>
    DifferentialForm.pullback f f.contMDiff (AngularForm.four g o)) hbB
  have hpF := congrArg (fun f : C^∞⟮𝓡∂ 4, K; 𝓡 4, M⟯ =>
    DifferentialForm.pullback f f.contMDiff (EulerForm.four g o)) hpB
  change DifferentialForm.pullback (H ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩)
    (H.contMDiff.comp (C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩).contMDiff) (AngularForm.four g o) =
    DifferentialForm.pullback top top.contMDiff (AngularForm.four g o) at htF
  change DifferentialForm.pullback (H ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩)
    (H.contMDiff.comp (C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩).contMDiff) (AngularForm.four g o) =
    DifferentialForm.pullback (F ∘ u) (F.contMDiff.comp u.contMDiff) (AngularForm.four g o) at hbF
  change DifferentialForm.pullback (projection g ∘ H)
    ((projection g).contMDiff.comp H.contMDiff) (EulerForm.four g o) =
    DifferentialForm.pullback (q ∘ hrad) (q.contMDiff.comp hrad.contMDiff) (EulerForm.four g o) at hpF
  rw [htF,hbF,hpF,
    DifferentialForm.pullback_comp u u.contMDiff F F.contMDiff (AngularForm.four g o),
    DifferentialForm.pullback_comp hrad hrad.contMDiff q q.contMDiff (EulerForm.four g o),
    AngularForm.four_fiberParametrizationOfBasis g o (q y₀) (b y₀) (hb y₀) ho,
    hbulk] at htrans
  exact htrans

end IndexTheory.Residue
