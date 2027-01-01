/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDensityInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform

/-! # Gram identity for the actual cover -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G


open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open DifferentialGeometry.DifferentialForm (pullback)

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] in
private theorem on_whole (R D : Form E G 2)
    (eq : pullback (Subtype.val : (⊤ : Op) → G) contMDiff_subtype_val R =
      pullback (Subtype.val : (⊤ : Op) → G) contMDiff_subtype_val D) : R = D := by
  apply ContMDiffSection.ext
  intro x
  ext t
  let z : (⊤ : Op) := ⟨x,trivial⟩
  have h := congrArg (fun B : Form E (⊤ : Op) 2 => B z ![t 0,t 1]) eq
  erw [pluri_pair,pluri_pair,mfderiv_subtype_val_apply,mfderiv_subtype_val_apply] at h
  have ht : ![t 0,t 1] = t := by funext i; fin_cases i <;> rfl
  simpa only [ht] using h

private theorem model_gram (b : ℕ) (i : M ⟶ Proj (gradeℂ b))
    (m : G → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (a : G → Fin (b + 1)) (P : ∀ y, ({l // l ≠ a y} → ℂ) → ℝ)
    (h : Met) (R : Form E G 2) :
    let v : Fin (b + 1) → MvPolynomial (Fin (b + 1)) ℂ := MvPolynomial.X
    let hv : ∀ j, v j ∈ gradeℂ b 1 := MvPolynomial.isHomogeneous_X ℂ
    let K := fun y t => P y fun l => nativeDiscPatchEval (gradeℂ b) i m ε (v (a y))
      (Away.isLocalizationElem (hv (a y)) (hv l)) t
    CanonicalKahlerPotential.IsKahler h → nativeDiscPointSections E m ε →
    nativeDiscPointGerms (gradeℂ b) i v hv m ε a P → nativeDiscPointModel K R →
    AmbientGram E (ambientJacobian h R) := by
  intro v hv K kh hs hg model
  let c := fun y : G => chartAt E y
  have hc (y : G) : c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G ∧ y ∈ (c y).source :=
    ⟨IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y⟩
  obtain ⟨U,hu,hz,glue⟩ := native_disc_marking_pointambient (gradeℂ b) i v hv m ε a P c hs hc hg
  have patch (y : G) : y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y :=
    ⟨(hc y).2,hu y⟩
  obtain ⟨D,hD,_⟩ := native_disc_marking_pointforms c U (fun y => K y ∘ (c y).symm)
    (fun y => (hc y).1) patch (fun y z hz' => (hz y z hz').2.2.2) glue
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : (⊤ : Op) → G) := contMDiff_subtype_val
  have eq : R = D := on_whole R D (native_disc_marking_pointtargetform ⊤ Subtype.val hi c U K K
    R D hc (fun y => (hu y).2.2) model hD (fun _ => rfl))
  subst D
  exact projective_jacobian (gradeℂ b) i v hv m ε a P hs hg h kh U
    (fun y => (hu y).1.mem_nhds (hu y).2.2) R hD

omit [T2Space G] [CompactSpace G] in
private theorem class_model.{w} (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₁ : ℕ) (i : X ⟶ Proj (gradeℂ b₁)) [IsClosedImmersion i]
    (pt : G → (Sℂ ⟶ M)) (Ω : Op) (P Y : Form E G 2) (b T : ℝ) :
    let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (pt y)
    let v : Fin (b₁ + 1) → MvPolynomial (Fin (b₁ + 1)) ℂ := MvPolynomial.X
    let hv : ∀ l, v l ∈ gradeℂ b₁ 1 := MvPolynomial.isHomogeneous_X ℂ
    i ≫ baseℂ b₁ = base → (∀ y, pt y ≫ p ≫ base = 𝟙 _) →
    nativeDiscPointSections E m ε → SpatialClassPath.{_,_,w} p base b₁ i pt Ω P Y b →
    T ∈ Ioo 0 b → IsClosedReal11 (P + T • Y) ∧
    ∃ (a : G → Fin (b₁ + 1)) (Q : ∀ y, ({l // l ≠ a y} → ℂ) → ℝ),
      nativeDiscPointGerms (gradeℂ b₁) (p ≫ i) v hv m ε a Q ∧
      nativeDiscPointModel (fun y t => Q y (schemeRatios (p ≫ i) (a y) (pt t))) (P + T • Y) := by
  intro m ε v hv hi hr hs family ht
  obtain ⟨_,f,hl,hq⟩ := family
  let := ordinaryTopology base
  obtain ⟨q,hq,hcont,covers⟩ := hq
  obtain ⟨_,A,hD⟩ := covers T ht
  obtain ⟨f',a,_,hl',H⟩ := cover_projective_atlas base i hi
  have eq := atlas_lines_unique base i f' f hl' hl
  subst f'
  obtain ⟨U,hU,he⟩ := H A
  let u := fun y => pt y ≫ p
  have hu (y : G) : u y ≫ base = 𝟙 _ := by
    dsimp only [u]
    rw [Category.assoc,hr]
  have hg := (native_disc_marking_pointatlas (gradeℂ b₁) p base i v hv a U hU pt hu hs).1
  refine ⟨hD.1,a ∘ u,(fun y => U (u y)),hg,ambient_model_germ (cover_centered hcont hD) ?_⟩
  intro y
  filter_upwards [hcont.continuousAt.eventually (he (q y))] with t ht'
  change A.atCenter (q y) (q t) = U (u y) (schemeRatios (p ≫ i) (a (u y)) (pt t))
  have hrat : schemeRatios (p ≫ i) (a (u y)) (pt t) =
      schemeRatios i (a (u y)) (q t).val := by
    rw [hq t]
    funext l
    exact atlas_patch (gradeℂ b₁) p i (pt t) _
      (Away.isLocalizationElem (𝒜 := gradeℂ b₁) (hv (a (u y))) (hv l))
  rw [hrat,show u y = (q y).val from (hq y).symm]
  exact ht'.2.symm

/-- Identify the prescribed pullback with the form in the projective
Gram calculation by equality of the actual germs on the resolution. -/
theorem spatial_cover_gram.{w} (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₁ : ℕ) (i : X ⟶ Proj (gradeℂ b₁)) [IsClosedImmersion i]
    (pt : G → (Sℂ ⟶ M))
    (Ω : Op) (h : Met) (P Y : Form E G 2) (b T : ℝ) :
    SpatialCoverGram.{_,_,w} p base b₁ i pt Ω h P Y b T := by
  unfold SpatialCoverGram
  intro m ε hi hr hs kh family ht
  obtain ⟨hR,a,Q,hg,model⟩ := class_model p base b₁ i pt Ω P Y b T hi hr hs family ht
  exact ⟨hR,model_gram b₁ (p ≫ i) m ε a Q h (P + T • Y) kh hs hg model⟩

end MMPCheck.Projective
end
