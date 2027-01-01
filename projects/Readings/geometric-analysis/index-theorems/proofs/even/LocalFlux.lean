import LocalDegree
import Radial
import Primitive
import IndexTheory.Geometry.AngularCylinderTransgression
import IndexTheory.Integration.RadialCylinderLocalIntegral
import IndexTheory.Topology.SmoothDomainOpenInclusion
import IndexTheory.Geometry.AngularFiberIntegral
import IndexTheory.Residue.FieldContractionCylinder
import IndexTheory.Residue.ExactCylinderIdentityCoordinates
import IndexTheory.Integration.TopFormOpenDiffeomorphIntegral
import IndexTheory.Residue.ExactCylinderIdentity
import IndexTheory.Geometry.UnitTangentNormalization
import IndexTheory.Residue.ActualFieldCylinderIdentity
import IndexTheory.Residue.NondegenerateLocalIndex
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel
import IndexTheory.Topology.FrameLocalIndex
import IndexTheory.Residue.NondegenerateFieldResidue
import IndexTheory.Geometry.PositiveBallFrame
import IndexTheory.Residue.NondegenerateManifoldResidue

set_option maxHeartbeats 1800000

/-! Generalization of the corresponding IndexTheory arguments in the pinned Forms source. -/

/-! # The fixed-radius angular identity in smooth coordinates -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (EN × EN) - finrank ℝ ℝ) → ℝ)
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M]

/-- The angular integral of the actual frame-coordinate boundary map, plus the
base integral in the coordinate ball, equals the normalized sphere integral
of those same components. A smooth coordinate map is sufficient; identifying
this coordinate integral with an image domain requires a separate change of variables. -/
theorem exactCylinderIdentityInCoordinates_general
    {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (q : C^∞⟮𝓡 (n+1), (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN); 𝓡 (n+1), M⟯)
    (b : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) →
      Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨q y,b y i⟩ : TangentBundle (𝓡 (n+1)) M)))
    (ho : (b ⟨0,mem_ball_self (hr.trans hρ)⟩).orientation =
      o.orientation (q ⟨0,mem_ball_self (hr.trans hρ)⟩))
    (u : C^∞⟮𝓡 n, SN; 𝓡 n, SN⟯) (σ : SmoothRiemannianMetric (𝓡 n) SN) :
    let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 (n+1)) U.isOpen)
    let top : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ :=
      ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates_general hr hρ x))
        (b (boundaryCoordinates_general hr hρ x)) (hb (boundaryCoordinates_general hr hρ x)) (u x),
        (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
          ((boundaryCoordinates_general hr hρ).contMDiff.prodMk u.contMDiff)⟩
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback top top.contMDiff Ω.angular) +
    integralTopFormOn ((euclideanMetric (E := EN)).restrictOpen U)
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
        (by simp)).restrictOpen U)
      (DifferentialForm.pullback q q.contMDiff Ω.baseForm)
      ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r) =
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback u u.contMDiff
        ((1 / (sphereArea n)) • DifferentialForm.pullback
          (Subtype.val : SN → EN) contMDiff_coe_sphere
          (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) := by
  let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 (n+1)) U.isOpen)
  let top : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ :=
    ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates_general hr hρ x))
      (b (boundaryCoordinates_general hr hρ x)) (hb (boundaryCoordinates_general hr hρ x)) (u x),
      (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
        ((boundaryCoordinates_general hr hρ).contMDiff.prodMk u.contMDiff)⟩
  let C := Topology.cylinderBoundaryAtlas (n := n) (M := SN) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (SN × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let j := C.inclusionOpen (radialCylinderDomain_general (n := n) ρ r)
    (closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ)
  let H := (contractionCylinder_general ρ r g q b hb hs u).comp j
  let hrad := (radialCylinderCoordinates_general (n := n) ρ r).comp j
  let y₀ : U := ⟨0,mem_ball_self (hr.trans hρ)⟩
  let F := fiberParametrizationOfBasis g (q y₀) (b y₀) (hb y₀)
  have htop : H ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩ = top := by
    funext x
    exact contractionCylinder_one_general hr hρ g q b hb hs u x
  have hbottom : H ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩ = F ∘ u := by
    funext x
    exact contractionCylinder_zero_general hr hρ g q b hb hs u x
  have hprojection : projection g ∘ H = q ∘ hrad := rfl
  have hbulk := integralTopForm_radialCylinder_restrictOpen_general hr σ U
    (closedBall_subset_ball hρ) (DifferentialForm.pullback q q.contMDiff Ω.baseForm)
  change integralTopForm (C.inducedMetric (σ.prod (euclideanMetric (E := ℝ))))
    (C.orientation (timeFirstOrientation_general σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))))
    (DifferentialForm.pullback hrad hrad.contMDiff
      (DifferentialForm.pullback q q.contMDiff Ω.baseForm)) = _ at hbulk
  have htrans := AngularForm.integral_general_cylinder zero_lt_one C σ
    (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n))) g o Ω H
  have htB : H.comp (C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩) = top :=
    ContMDiffMap.coe_injective htop
  have hbB : H.comp (C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩) = F.comp u :=
    ContMDiffMap.coe_injective hbottom
  have hpB : (projection g).comp H = q.comp hrad :=
    ContMDiffMap.coe_injective hprojection
  have htF := congrArg (fun f : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ =>
    DifferentialForm.pullback f f.contMDiff Ω.angular) htB
  have hbF := congrArg (fun f : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ =>
    DifferentialForm.pullback f f.contMDiff Ω.angular) hbB
  have hpF := congrArg (fun f : C^∞⟮𝓡∂ (n+1), K; 𝓡 (n+1), M⟯ =>
    DifferentialForm.pullback f f.contMDiff Ω.baseForm) hpB
  change DifferentialForm.pullback (H ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩)
    (H.contMDiff.comp (C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩).contMDiff) Ω.angular =
    DifferentialForm.pullback top top.contMDiff Ω.angular at htF
  change DifferentialForm.pullback (H ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩)
    (H.contMDiff.comp (C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩).contMDiff) Ω.angular =
    DifferentialForm.pullback (F ∘ u) (F.contMDiff.comp u.contMDiff) Ω.angular at hbF
  change DifferentialForm.pullback (projection g ∘ H)
    ((projection g).contMDiff.comp H.contMDiff) Ω.baseForm =
    DifferentialForm.pullback (q ∘ hrad) (q.contMDiff.comp hrad.contMDiff) Ω.baseForm at hpF
  rw [htF,hbF,hpF,
    DifferentialForm.pullback_comp u u.contMDiff F F.contMDiff Ω.angular,
    DifferentialForm.pullback_comp hrad hrad.contMDiff q q.contMDiff Ω.baseForm,
    Ω.fiber (q y₀) (b y₀) (hb y₀) ho,
    hbulk] at htrans
  exact htrans

end IndexTheory.Residue
end

/-! # The fixed-radius angular identity on an actual coordinate-ball image -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (EN × EN) - finrank ℝ ℝ) → ℝ)
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The exact angular identity on the actual image of a closed coordinate ball.
The positive coordinate diffeomorphism, metric and frame determine every map
and every integral in the formula. -/
theorem exactCylinderIdentity_general
    {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (V : Opens M)
    (Φ : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ V)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
        (by simp)).restrictOpen ⟨ball (0 : EN) ρ,isOpen_ball⟩) (o.restrictOpen V))
    (b : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) →
      Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 (n+1)) M)))
    (ho : (b ⟨0,mem_ball_self (hr.trans hρ)⟩).orientation =
      o.orientation (Φ ⟨0,mem_ball_self (hr.trans hρ)⟩).val)
    (u : C^∞⟮𝓡 n, SN; 𝓡 n, SN⟯) (σ : SmoothRiemannianMetric (𝓡 n) SN) :
    let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    let top : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ :=
      ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates_general hr hρ x))
        (b (boundaryCoordinates_general hr hρ x)) (hb (boundaryCoordinates_general hr hρ x)) (u x),
        (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
          ((boundaryCoordinates_general hr hρ).contMDiff.prodMk u.contMDiff)⟩
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback top top.contMDiff Ω.angular) +
    integralTopFormOn g o Ω.baseForm
      (q '' ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r)) =
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback u u.contMDiff
        ((1 / (sphereArea n)) • DifferentialForm.pullback
          (Subtype.val : SN → EN) contMDiff_coe_sphere
          (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) := by
  let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 (n+1)) U.isOpen)
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  have h := exactCylinderIdentityInCoordinates_general hr hρ g o Ω q b hb hs ho u σ
  have hi := integralTopFormOn_openDiffeomorph euclideanMetric g
    (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
      (by simp)) o U V Φ hΦ Ω.baseForm
    (s := (Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r)
    (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  rw [Set.image_image] at hi
  let top : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ :=
    ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates_general hr hρ x))
      (b (boundaryCoordinates_general hr hρ x)) (hb (boundaryCoordinates_general hr hρ x)) (u x),
      (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
        ((boundaryCoordinates_general hr hρ).contMDiff.prodMk u.contMDiff)⟩
  let a := integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
    (DifferentialForm.pullback top top.contMDiff Ω.angular)
  exact (congrArg (fun t : ℝ => a + t) hi).symm.trans h

end IndexTheory.Residue
end

/-! # The exact angular identity for an actual nonvanishing boundary field -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (EN × EN) - finrank ℝ ℝ) → ℝ)
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The boundary angular form is pulled back by the normalization of the actual
field. The sphere-map side uses that same field's orthonormal components. -/
theorem exactCylinderIdentity_of_field_general
    {ρ r : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (V : Opens M)
    (Φ : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ V)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
        (by simp)).restrictOpen ⟨ball (0 : EN) ρ,isOpen_ball⟩) (o.restrictOpen V))
    (b : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) →
      Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 (n+1)) M)))
    (ho : (b ⟨0,mem_ball_self (hr.trans hρ)⟩).orientation =
      o.orientation (Φ ⟨0,mem_ball_self (hr.trans hρ)⟩).val)
    (W : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) →
      TangentSpace (𝓡 (n+1)) (Φ y).val)
    (hW : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨(Φ y).val,W y⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hne : ∀ x : SN, W (boundaryCoordinates_general hr hρ x) ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 n) SN) :
    let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    let u := normalizedBoundaryCoordinates_general hr hρ g q b hb hs W hW hne
    let top := normalizeAlong g (q.comp (boundaryCoordinates_general hr hρ))
      (fun x => W (boundaryCoordinates_general hr hρ x))
      (hW.comp (boundaryCoordinates_general hr hρ).contMDiff) hne
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback top top.contMDiff Ω.angular) +
    integralTopFormOn g o Ω.baseForm
      (q '' ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r)) =
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback u u.contMDiff
        ((1 / (sphereArea n)) • DifferentialForm.pullback
          (Subtype.val : SN → EN) contMDiff_coe_sphere
          (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) := by
  let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  let u := normalizedBoundaryCoordinates_general hr hρ g q b hb hs W hW hne
  let top : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ :=
    ⟨fun x => fiberParametrizationOfBasis g (q (boundaryCoordinates_general hr hρ x))
      (b (boundaryCoordinates_general hr hρ x)) (hb (boundaryCoordinates_general hr hρ x)) (u x),
      (contMDiff_fiberParametrizationOfBasis_along g q b hb hs).comp
        ((boundaryCoordinates_general hr hρ).contMDiff.prodMk u.contMDiff)⟩
  let N := normalizeAlong g (q.comp (boundaryCoordinates_general hr hρ))
    (fun x => W (boundaryCoordinates_general hr hρ x))
    (hW.comp (boundaryCoordinates_general hr hρ).contMDiff) hne
  have he : top = N := by
    apply ContMDiffMap.ext
    intro x
    apply Subtype.ext
    have hv := vec_fieldContractionCylinder_one_general hr hρ g q b hb hs W hW hne x
    change vec (contractionCylinder_general ρ r g q b hb hs u
      ⟨(x,1),closedCylinder_subset_radialCylinderDomain_general (n := n) hr hρ ⟨mem_univ _,by simp⟩⟩) = _ at hv
    rw [contractionCylinder_one_general hr hρ g q b hb hs u] at hv
    exact congrArg (fun v : TangentSpace (𝓡 (n+1)) (q (boundaryCoordinates_general hr hρ x)) =>
      (⟨q (boundaryCoordinates_general hr hρ x),v⟩ : TangentBundle (𝓡 (n+1)) M)) hv
  have hf := congrArg (fun f : C^∞⟮𝓡 n, SN; SModel, MetricUnitTangent g⟯ =>
    DifferentialForm.pullback f f.contMDiff Ω.angular) he
  have hi := congrArg (integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))) hf
  have h := exactCylinderIdentity_general hr hρ g o Ω V Φ hΦ b hb hs ho u σ
  exact (congrArg (fun t : ℝ => t + integralTopFormOn g o Ω.baseForm
    (q '' ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r))) hi).symm.trans h

end IndexTheory.Residue
end

/-! # Residues of a nondegenerate field in an oriented orthonormal frame -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent DifferentialGeometry.LocalDegree

namespace IndexTheory.Residue
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M]

/-- Near a nondegenerate zero, the normalized actual frame components have
sphere integral equal to their independently defined homological local degree.
The extension outside the coordinate ball is fixed and is used only to invoke
the Euclidean local-degree API. -/
theorem exists_normalizedBoundary_integral_eq_localDegree_general
    {ρ : ℝ} (hρ : 0 < ρ)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (q : C^∞⟮𝓡 (n+1), (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN); 𝓡 (n+1), M⟯)
    (b : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) → Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨q y,b y i⟩ : TangentBundle (𝓡 (n+1)) M)))
    (W : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) → TangentSpace (𝓡 (n+1)) (q y))
    (hW : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨q y,W y⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hzero : W ⟨0,mem_ball_self hρ⟩ = 0)
    (hdet : LinearMap.det (fderiv ℝ
      (Function.extend (Subtype.val : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) → EN)
        (frameCoordinates b W) (fun _ => 0)) 0).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 n) SN) :
    let f := Function.extend
      (Subtype.val : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) → EN)
      (frameCoordinates b W) (fun _ => 0)
    ∃ h : isolatedZero f 0, ∃ R > 0, ∃ hR : R < ρ,
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : SN, W (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR) x) ≠ 0,
        let u := normalizedBoundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR)
          g q b hb hs W hW hne
        integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
          (DifferentialForm.pullback u u.contMDiff
            ((1 / (sphereArea n)) • DifferentialForm.pullback
              (Subtype.val : SN → EN) contMDiff_coe_sphere
              (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) =
          (euclideanLocalDegree f 0 h : ℝ) := by
  let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
  let f : EN → EN := Function.extend (Subtype.val : U → EN) (frameCoordinates b W) (fun _ => 0)
  have hext : f ∘ (Subtype.val : U → EN) = frameCoordinates b W :=
    Function.extend_comp Subtype.val_injective _ _
  have hf : ContDiffOn ℝ ∞ f (ball (0 : EN) ρ) := by
    intro x hx
    have hc : ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ (f ∘ (Subtype.val : U → EN)) ⟨x,hx⟩ := by
      rw [hext]
      exact (contMDiff_frameCoordinates g q b hb hs W hW).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hc)).contDiffWithinAt
  have hf0 : f 0 = 0 := by
    have h := congrFun hext ⟨0,mem_ball_self hρ⟩
    change f 0 = frameCoordinates b W ⟨0,mem_ball_self hρ⟩ at h
    rw [h]
    simp [frameCoordinates,hzero]
  obtain ⟨h,A,hA,hAb,hn,hint⟩ := exists_sphere_integral_eq_localDegree_general hf0 isOpen_ball
    (mem_ball_self hρ) hf hdet σ
  let R := min A (ρ / 2)
  have hRpos : 0 < R := lt_min hA (half_pos hρ)
  have hRρ : R < ρ := (min_le_right A (ρ/2)).trans_lt (half_lt_self hρ)
  refine ⟨h,R,hRpos,hRρ,?_⟩
  intro r
  let rA : Ioc (0 : ℝ) A := ⟨r.val,r.property.1,r.property.2.trans (min_le_left _ _)⟩
  have hfc (x : SN) : f (r.val • x.val) =
      frameCoordinates b W (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ) x) :=
    congrFun hext (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ) x)
  have hnW : ∀ x : SN, W (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ) x) ≠ 0 := by
    intro x hx
    have hfx := hn (r.val • x.val) (by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg r.property.1.le,
        mem_sphere_zero_iff_norm.mp x.property,mul_one]
      exact rA.property.2) (smul_ne_zero r.property.1.ne' (ne_zero_of_mem_unit_sphere x))
    rw [hfc x] at hfx
    exact hfx (by simp [frameCoordinates,hx])
  refine ⟨hnW,?_⟩
  let u := normalizedBoundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ)
    g q b hb hs W hW hnW
  have hu : u = smoothSphereMap (n := n) (m := n) isOpen_ball hf hAb hn rA := by
    apply ContMDiffMap.ext
    intro x
    apply Subtype.ext
    rw [smoothSphereMap_apply,zero_add]
    change ‖frameCoordinates b W (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ) x)‖⁻¹ •
      frameCoordinates b W (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ) x) =
        ‖f (r.val • x.val)‖⁻¹ • f (r.val • x.val)
    rw [hfc x]
  have huF := congrArg (fun v : C^∞⟮𝓡 n, SN; 𝓡 n, SN⟯ =>
    DifferentialForm.pullback v v.contMDiff
      ((1 / (sphereArea n)) • DifferentialForm.pullback
        (Subtype.val : SN → EN) contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) hu
  exact (congrArg (integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))) huF).trans (hint rA)

variable [T2Space M] [SigmaCompactSpace M]

/-- The actual normalized field's angular boundary integral plus the base
integral over the same coordinate ball equals the independent homological local
degree of its orthonormal components, for every sufficiently small radius. -/
theorem exists_field_residue_eq_localDegree_general
    {ρ : ℝ} (hρ : 0 < ρ)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (V : Opens M)
    (Φ : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ V)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
        (by simp)).restrictOpen ⟨ball (0 : EN) ρ,isOpen_ball⟩) (o.restrictOpen V))
    (b : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) →
      Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 (n+1)) M)))
    (ho : (b ⟨0,mem_ball_self hρ⟩).orientation =
      o.orientation (Φ ⟨0,mem_ball_self hρ⟩).val)
    (W : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) →
      TangentSpace (𝓡 (n+1)) (Φ y).val)
    (hW : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨(Φ y).val,W y⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hzero : W ⟨0,mem_ball_self hρ⟩ = 0)
    (hdet : LinearMap.det (fderiv ℝ
      (Function.extend (Subtype.val : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) → EN)
        (frameCoordinates b W) (fun _ => 0)) 0).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 n) SN) :

    let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    let f := Function.extend (Subtype.val : U → EN) (frameCoordinates b W) (fun _ => 0)
    ∃ h : isolatedZero f 0, ∃ R > 0, ∃ hR : R < ρ,
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : SN, W (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR) x) ≠ 0,
    let top := normalizeAlong g (q.comp (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR)))
      (fun x => W (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR) x))
      (hW.comp (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR)).contMDiff) hne
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback top top.contMDiff Ω.angular) +
    integralTopFormOn g o Ω.baseForm
      (q '' ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r.val)) =
    (euclideanLocalDegree f 0 h : ℝ) := by
  let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  obtain ⟨h,R,hRpos,hRρ,hint⟩ := exists_normalizedBoundary_integral_eq_localDegree_general
    hρ g q b hb hs W hW hzero hdet σ
  refine ⟨h,R,hRpos,hRρ,?_⟩
  intro r
  obtain ⟨hne,hi⟩ := hint r
  refine ⟨hne,?_⟩
  exact (exactCylinderIdentity_of_field_general r.property.1 (r.property.2.trans_lt hRρ)
    g o Ω V Φ hΦ b hb hs ho W hW hne σ).trans hi

end IndexTheory.Residue
end

/-! # The exact small-radius angular residue is the manifold vector-field index -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- For an actual smooth field with an intrinsically nondegenerate zero, every
sufficiently small positive coordinate sphere satisfies the exact angular
residue formula with the independently defined manifold vector-field index.
No coordinate determinant, index-integral equality, or boundary nonvanishing
premise is required: all three are produced from the given field. -/
theorem exists_field_residue_eq_index_general
    {ρ : ℝ} (hρ : 0 < ρ)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (V : Opens M)
    (Φ : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ V)
    (hΦ : Φ.preservesOrientation
      ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
        (by simp)).restrictOpen ⟨ball (0 : EN) ρ,isOpen_ball⟩) (o.restrictOpen V))
    (b : (y : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN)) →
      Basis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) (Φ y).val))
    (hb : ∀ y i j, g.inner (Φ y).val (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun y => (⟨(Φ y).val,b y i⟩ : TangentBundle (𝓡 (n+1)) M)))
    (ho : (b ⟨0,mem_ball_self hρ⟩).orientation =
      o.orientation (Φ ⟨0,mem_ball_self hρ⟩).val)
    (Z : (x : M) → TangentSpace (𝓡 (n+1)) x)
    (hZ : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)))
    (hz : Z (Φ ⟨0,mem_ball_self hρ⟩).val = 0)
    (hdet : LinearMap.det
      (DifferentialGeometry.VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 n) SN) :

    let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    ∃ hi : DifferentialGeometry.VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) Z
      (Φ ⟨0,mem_ball_self hρ⟩).val,
    ∃ R > 0, ∃ hR : R < ρ,
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : SN, Z (q (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR) x)) ≠ 0,
    let top := normalizeAlong g (q.comp (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR)))
      (fun x => Z (q (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR) x)))
      (hZ.comp (q.comp (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR))).contMDiff) hne
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback top top.contMDiff Ω.angular) +
    integralTopFormOn g o Ω.baseForm
      (q '' ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r.val)) =
    (DifferentialGeometry.VectorField.index (𝓡 (n+1)) Z (Φ ⟨0,mem_ball_self hρ⟩).val hi : ℝ) := by
  let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  obtain ⟨hi,hf,hd,heq⟩ := exists_frameCoordinates_localDegree_eq_index_general g o U V Φ hΦ
    b hb hs ⟨0,mem_ball_self hρ⟩ ho Z hZ hz hdet
  obtain ⟨hc,R,hRpos,hRρ,hint⟩ := exists_field_residue_eq_localDegree_general hρ g o Ω V Φ hΦ
    b hb hs ho (fun y => Z (q y)) (hZ.comp q.contMDiff) hz hd σ
  refine ⟨hi,R,hRpos,hRρ,?_⟩
  intro r
  obtain ⟨hne,hres⟩ := hint r
  refine ⟨hne,?_⟩
  exact hres.trans (congrArg (fun k : ℤ => (k : ℝ)) heq)

end IndexTheory.Residue
end

/-! # The local residue at a nondegenerate zero, with coordinates produced -/
noncomputable section
open Bundle Manifold Set Metric Module TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.Residue
variable {n : ℕ} [NeZero n]
local notation "EN" => EuclideanSpace ℝ (Fin (n+1))
local notation "SN" => sphere (0 : EN) 1
private local instance : Fact (finrank ℝ EN = n+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A nondegenerate zero of the actual smooth field admits positive coordinate
balls on which its normalized angular residue equals the intrinsic index.
The chart and metric frame are produced; nonvanishing holds on the entire
punctured small ball. -/
theorem exists_residue_ball_of_nondegenerate_zero_general
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (Ω : IndexTheory.EvenRank.AngularDatum g o)
    (Z : (x : M) → TangentSpace (𝓡 (n+1)) x)
    (hZ : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)))
    (p : M) (hz : Z p = 0)
    (hdet : LinearMap.det
      (DifferentialGeometry.VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz).toLinearMap ≠ 0)
    (σ : SmoothRiemannianMetric (𝓡 n) SN) :
    ∃ hi : DifferentialGeometry.VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) Z p,
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ∃ V : Opens M,
    ∃ Φ : (⟨ball (0 : EN) ρ,isOpen_ball⟩ : Opens EN) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ V,
      (Φ ⟨0,mem_ball_self hρ⟩).val = p ∧
      Φ.preservesOrientation
        ((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation
          (by simp)).restrictOpen ⟨ball (0 : EN) ρ,isOpen_ball⟩) (o.restrictOpen V) ∧
    let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
    let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
      ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
    ∃ R > 0, ∃ hR : R < ρ,
      (∀ y : U, ‖y.val‖ ≤ R → y.val ≠ 0 → Z (q y) ≠ 0) ∧
      ∀ r : Ioc (0 : ℝ) R,
      ∃ hne : ∀ x : SN, Z (q (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR) x)) ≠ 0,
    let top := normalizeAlong g (q.comp (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR)))
      (fun x => Z (q (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR) x)))
      (hZ.comp (q.comp (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hR))).contMDiff) hne
    integralTopForm σ (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback top top.contMDiff Ω.angular) +
    integralTopFormOn g o Ω.baseForm
      (q '' ((Subtype.val : U → EN) ⁻¹' closedBall (0 : EN) r.val)) =
    (DifferentialGeometry.VectorField.index (𝓡 (n+1)) Z p hi : ℝ) := by
  obtain ⟨ρ,hρ,V,Φ,hcenter,hΦ,b,hb,hs,ho⟩ := exists_positive_ball_chart_frame (Nat.succ_pos n) g o p
  subst p
  let U : Opens EN := ⟨ball (0 : EN) ρ,isOpen_ball⟩
  let q : C^∞⟮𝓡 (n+1), U; 𝓡 (n+1), M⟯ :=
    ⟨(Subtype.val : V → M) ∘ Φ,contMDiff_subtype_val.comp Φ.contMDiff⟩
  have hz' : Z (Φ ⟨0,mem_ball_self hρ⟩).val = 0 := hz
  have hd' : LinearMap.det
      (DifferentialGeometry.VectorField.linearizationAtZero (hZ.mdifferentiableAt (by simp)) hz').toLinearMap ≠ 0 := by
    exact hdet
  obtain ⟨hi,R,hRpos,hRρ,hres⟩ := exists_field_residue_eq_index_general hρ g o Ω V Φ hΦ b hb hs
    (ho ⟨0,mem_ball_self hρ⟩) Z hZ hz' hd' σ
  have hip : DifferentialGeometry.VectorField.HasContinuousIsolatedZero (𝓡 (n+1)) Z (Φ ⟨0,mem_ball_self hρ⟩).val := hi
  refine ⟨hip,ρ,hρ,V,Φ,rfl,hΦ,R,hRpos,hRρ,?_,?_⟩
  · intro y hy hyn
    have hynorm : 0 < ‖y.val‖ := norm_pos_iff.mpr hyn
    let r : Ioc (0 : ℝ) R := ⟨‖y.val‖,hynorm,hy⟩
    let x : SN := ⟨‖y.val‖⁻¹ • y.val,by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hynorm),
        inv_mul_cancel₀ hynorm.ne']⟩
    obtain ⟨hne,_⟩ := hres r
    have he : boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ) x = y := by
      apply Subtype.ext
      change ‖y.val‖ • (‖y.val‖⁻¹ • y.val) = y.val
      rw [smul_smul,mul_inv_cancel₀ hynorm.ne',one_smul]
    have hnex := hne x
    change Z (q (boundaryCoordinates_general r.property.1 (r.property.2.trans_lt hRρ) x)) ≠ 0 at hnex
    rw [he] at hnex
    exact hnex
  · intro r
    obtain ⟨hne,hr⟩ := hres r
    refine ⟨hne,?_⟩
    exact hr

end IndexTheory.Residue
end
