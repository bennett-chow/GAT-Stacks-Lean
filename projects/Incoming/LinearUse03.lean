/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import LinearUse02
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltunit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltcoordinates
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltminors
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltbc
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltpath

/-! # The regular pluricanonical unit on the original source -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- The regular pluricanonical unit on the original source. -/
def nativeDiscIsoMarkingPointkltunitContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      IsProper s' ∧ IsProper (π ≫ s') ∧ IsProper (p' ≫ s') ∧ IsProper p₀ ∧ IsProper π ∧
      (∃ j₀ : M ⟶ CategoryTheory.Limits.pullback (baseℂ r) (π ≫ s'), IsClosedImmersion j₀ ∧
        j₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ r) (π ≫ s') = j ∧
        j₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ r) (π ≫ s') = p₀) ∧
      (∃ i₀ : X ⟶ CategoryTheory.Limits.pullback (baseℂ d) s', IsClosedImmersion i₀ ∧
        i₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ d) s' = i ∧
        i₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ d) s' = π) ∧
    ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y,
    T2Space Y ∧ T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    (nativeDiscPointCotangent (p' ≫ s') ∧ nativeDiscPointCotangent (π ≫ s') ∧
      nativeDiscPointJacRatio (p' ≫ s') ∧ nativeDiscPointJacRatio (π ≫ s') ∧
      nativeDiscPointDiffBasis (p' ≫ s') ∧ nativeDiscPointDiffBasis (π ≫ s')) ∧
    nativeDiscPointLines t i' (fun y : N => y.val) ∧
    ∀ [ConnectedSpace Xc],
      let b' := nativeDiscPointScalars s'
      let b := π.appTop.hom.comp b'
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      nativeDiscPointHeight (p' ≫ s') (n + 2) ∧ nativeDiscPointHeight (π ≫ s') (n + 2) ∧
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y, ∃ k : Y → Fin l,
      let c := fun p : Y => chartAt E p
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      let a := fun y => aX ((pts y).val ≫ p₀)
      let P := fun y => PX ((pts y).val ≫ p₀)
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) ∧
      (∀ p, nativeDiscPointRatioChart r j (fun y => (pts ((c p).symm y)).val)
        (c p p) (k p)) ∧
      let Z := fun p z l => nativeDiscPatchEval 𝒢 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒢 (p₀ ≫ i) v hv m ε a P ∧
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ ∧
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      ∃ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
      (∀ C, nativeDiscPointBackground c U H₀ C → C = C₀) ∧
      (∀ C, nativeDiscPointBackground c U H₁ C → C = C₁) ∧
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) ∧
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      nativeDiscPointDimension m (n + 2) ∧
      nativeDiscPointRegular p₀ m (n + 2) ∧
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      (∀ f : X.functionField ≃+* M.functionField,
        (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
          f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
            algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) ∧
      nativeDiscPointBirational p₀ ∧
      let pC := fun y => (⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀]
        exact (pts y).property⟩ : Xc)
      nativeDiscPointConnectedMap pC ∧
      ConnectedSpace Y ∧ Topology.IsQuotientMap pC ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointImmersion 𝒢 i v hv E z ev ∧
        nativeDiscPointProjections β E V ∧
        SecondCountableTopology V ∧
        ∃ _ : SigmaCompactSpace V,
        ∃ _ : T2Space V,
        (nativeDiscPointSections E z ev ∧ nativeDiscPointStalkJets (π ≫ s') E rV) ∧
        nativeDiscPointDense z ∧
        ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        (∀ i : Ω → V, (∀ x, rV (i x) = (pts x.val).val ≫ p₀) → i = iV) ∧
        nativeDiscPointReach p₀ m z iV ∧
        ∃ hfor : nativeDiscPointForward E iV,
        (∀ χ : Form E V 2,
          (∀ R, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ R → ∀ x, 0 ≤ R (iV x)) ∧
          ∀ T R, nativeDiscPointDensityTests p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ T R →
            ∀ t ∈ Ioo 0 T, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val)
              z₀ α (π ≫ s') rV χ (R t) ∧ ∀ s ∈ Ioo 0 T, ∀ x, R t (iV x) = R s (iV x)) ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
        (∀ C, nativeDiscPointModel HX C → C = AV) ∧ (∀ C, nativeDiscPointModel HY C → C = BV) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      AV + T • χV = BV ∧
      ∀ Φ : ℝ → V → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, E) x, u ≠ 0 →
        0 < localDdc (fun y => (1 - t / T) * HX x y + t / T * HY x y + Φ t y) x u (J x u)) →
      nativeDiscPointKltUnit d i p₀ e E z₀ α
        (π ≫ s') rV χV T HX HY Φ →
      let R := nativeDiscPointObservedDensity (F := E) T HX HY Φ
      let D := R t₀
      (∀ t ∈ Ioo 0 T, R t = D) ∧ nativeDiscPointLeviFlow (F := E) T HX HY Φ D ∧
      nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      (∀ x, 0 < D x) ∧ (∀ D', nativeDiscPointLeviFlow (F := E) T HX HY Φ D' → D' = D) ∧
      nativeDiscPointScalar T AV χV Φ D ∧
      ∃ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (fV νV : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
        (∀ t ∈ Ioo 0 T, ⇑(fV t) = Φ t) ∧ nativeDiscPointPath T AV χV h fV νV ∧
        (∀ t ∈ Ioo 0 T, ∀ y, νV t y = 2 * Real.log
          (((n + 2).factorial : ℝ) * chartDensity (h t) y y / D y)) ∧
        (∀ h' ν', nativeDiscPointPath T AV χV h' fV ν' →
          ∀ t ∈ Ioo 0 T, h' t = h t ∧ ν' t = νV t) ∧
        ∃ g, nativeDiscPointTransport iV h g ∧
        (∀ g', nativeDiscPointTransport iV h g' → g' = g) ∧
      let L := fun x => |(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x : E →L[ℝ] E).det|
      (∀ x, 0 < L x) ∧ (∀ t x, chartDensity (g t) x x =
        L x * chartDensity (h t) (iV x) (iV x)) ∧
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let A₀ := DifferentialForm.pullback iV hR AV
      let χ₀ := DifferentialForm.pullback iV hR χV
      let f₀ := fun t => (⟨(fV t) ∘ iV, (fV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      let ν₀ := fun t => (⟨(νV t) ∘ iV, (νV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T A₀ χ₀ g f₀ ν₀ ∧
      let X₀ := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
      let evX := fun g : Spec (CommRingCat.of ℂ) ⟶ X => nativeDiscPointEvaluation g
      let F₀ := fun p g => P p fun l => nativeDiscPatchEval 𝒢 i X₀ evX (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) g
      let F₁ := fun p g => P₁ p fun l => nativeDiscPatchEval 𝒞 (π ≫ i') X₀ evX (v' (o p))
        (Away.isLocalizationElem (hv' (o p)) (hv' l)) g
      (nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV AV F₀ ∧
      nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV (AV + T • χV) F₁ ∧
      nativeDiscPointEquivalent Ω A₀ B₀ ∧
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ ∧
      nativeDiscPointHermitian p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointFieldFrame p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointCoframe p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointGenerators p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointWedge p₀ E m ε z₀ α Ω iV χV D ∧
      nativeDiscPointPluri p₀ E m ε z₀ α Ω iV χV D ∧
      (∀ x, L x = ‖(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) iV x : E →L[ℂ] E).det‖ ^ 2) ∧
      nativeDiscPointStatic p₀ E m ε z₀ α Ω χ₀ (fun x => L x * D (iV x)) ∧
      (
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ (u : V → ℝ) (K₀ : ℝ), Measurable u → (∀ x, -K₀ ≤ u x) →
      nativeDiscPointChartTrace E Φ u →
      let ξ := riemannianVolumeMeasure 𝓘(ℝ, E) V (h t₀)
      Measure.IsOpenPosMeasure ξ ∧ IsLocallyFiniteMeasure ξ ∧
      (∀ q : SmoothRiemannianMetric 𝓘(ℝ, E) V,
        nativeDiscPointLocalTrace (riemannianVolumeMeasure 𝓘(ℝ, E) V q) Φ u K₀) ∧
      ∃ μ : Measure V, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      ξ ≪ μ ∧ μ ≪ ξ ∧ nativeDiscPointInitial μ Φ u K₀ ∧
      let m₀ := μ.comap iV
      Measure.IsOpenPosMeasure m₀ ∧ m₀.map iV = μ.restrict (Set.range iV) ∧
      (∀ t, eLpNorm ((fun y => fV t y - u y) ∘ iV) 1 m₀ ≤
        eLpNorm (fun y => fV t y - u y) 1 μ) ∧
      nativeDiscPointInitial m₀ (fun t x => fV t (iV x)) (u ∘ iV) K₀ ∧
      ((∀ l, -1 < α l) →
      nativeDiscPointBirational π →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) ∧
      nativeDiscPointBirational p' ∧
      ∀ _ : (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
          (∃ Q, nativeDiscHeatEvolution A T Q) ∧
          ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
            (∀ Q, nativeDiscHeatEvolution A T Q →
              (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
              ∀ a ∈ Ioo 0 T, ∀ y,
                nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
            let : LocallyCompactSpace Z₁ :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
            let G := fun s y z =>
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                (nativeRowMeasure (ν s) (l s z))
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G)))

/-- Realize the regular coefficient using normality and the given Cartier multiple. -/
theorem native_disc_iso_marking_pointkltunit :
    nativeDiscIsoMarkingPointkltunitContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointkltorders 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
    M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs, hx, hm, hr, hp, gm, gx, hn, H⟩ := hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
  have : IsProper (π ≫ s') := hx
  have hnx := LocallyOfFiniteType.isLocallyNoetherian (π ≫ s')
  have := QuasiCompact.compactSpace_of_compactSpace (π ≫ s')
  refine ⟨hs, hx, hm, hr, hp, gm, gx, hn, hnx, ?_⟩
  as_aux_lemma =>
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, loc, lN, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, loc, lN, ?_⟩
    intro _ b' b pts m ε δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar
    obtain ⟨hM, hX, hreg, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨hM, hX, hreg, CY, hy, k, ?_⟩
    intro c hnorm aX PX aY PY hx hy' a P o P₁
    obtain ⟨hc, hW, H⟩ := H hnorm aX PX aY PY hx hy'
    refine ⟨hc, hW, ?_⟩
    intro Z D ψ ρ
    obtain ⟨hP, hP₁, H⟩ := H
    refine ⟨hP, hP₁, ?_⟩
    intro H₀ H₁
    obtain ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := H
    refine ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
    intro B₀ B₁ resLift
    obtain ⟨hrank, step⟩ := step
    refine ⟨hrank, ?_⟩
    intro resUnit
    obtain ⟨h, hh, huni, step⟩ := step
    refine ⟨h, hh, huni, ?_⟩
    obtain ⟨hdim, hreg, e, he, hu', hb₀, H⟩ := step
    refine ⟨hdim, hreg, e, he, hu', hb₀, ?_⟩
    intro pC
    obtain ⟨hpc, hcon, hq, H⟩ := H
    refine ⟨hpc, hcon, hq, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, H⟩ := H
    refine ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, hA', hB', H⟩ := H
      refine ⟨AV, BV, hA, hB, hA', hB', ?_⟩
      intro T t₀ ht χV
      obtain ⟨hχ, H⟩ := H T t₀ ht
      refine ⟨hχ, ?_⟩
      intro Φ hΦ hbound hpos hdens
      exact H Φ hΦ hbound hpos (native_disc_marking_pointkltunit d i p₀ e E
        z₀ α (π ≫ s') rV χV T HX HY Φ hnorm hr loc.2.2.2.2.2 hdens)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointkltunit))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # The scalar equation in arbitrary regular coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- The scalar equation in arbitrary regular coordinates. -/
def nativeDiscIsoMarkingPointkltcoordinatesContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      IsProper s' ∧ IsProper (π ≫ s') ∧ IsProper (p' ≫ s') ∧ IsProper p₀ ∧ IsProper π ∧
      (∃ j₀ : M ⟶ CategoryTheory.Limits.pullback (baseℂ r) (π ≫ s'), IsClosedImmersion j₀ ∧
        j₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ r) (π ≫ s') = j ∧
        j₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ r) (π ≫ s') = p₀) ∧
      (∃ i₀ : X ⟶ CategoryTheory.Limits.pullback (baseℂ d) s', IsClosedImmersion i₀ ∧
        i₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ d) s' = i ∧
        i₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ d) s' = π) ∧
    ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y,
    T2Space Y ∧ T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    (nativeDiscPointCotangent (p' ≫ s') ∧ nativeDiscPointCotangent (π ≫ s') ∧
      nativeDiscPointJacRatio (p' ≫ s') ∧ nativeDiscPointJacRatio (π ≫ s') ∧
      nativeDiscPointDiffBasis (p' ≫ s') ∧ nativeDiscPointDiffBasis (π ≫ s')) ∧
    nativeDiscPointLines t i' (fun y : N => y.val) ∧
    ∀ [ConnectedSpace Xc],
      let b' := nativeDiscPointScalars s'
      let b := π.appTop.hom.comp b'
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      nativeDiscPointHeight (p' ≫ s') (n + 2) ∧ nativeDiscPointHeight (π ≫ s') (n + 2) ∧
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y, ∃ k : Y → Fin l,
      let c := fun p : Y => chartAt E p
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      let a := fun y => aX ((pts y).val ≫ p₀)
      let P := fun y => PX ((pts y).val ≫ p₀)
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) ∧
      (∀ p, nativeDiscPointRatioChart r j (fun y => (pts ((c p).symm y)).val)
        (c p p) (k p)) ∧
      let Z := fun p z l => nativeDiscPatchEval 𝒢 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒢 (p₀ ≫ i) v hv m ε a P ∧
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ ∧
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      ∃ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
      (∀ C, nativeDiscPointBackground c U H₀ C → C = C₀) ∧
      (∀ C, nativeDiscPointBackground c U H₁ C → C = C₁) ∧
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) ∧
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      nativeDiscPointDimension m (n + 2) ∧
      nativeDiscPointRegular p₀ m (n + 2) ∧
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      (∀ f : X.functionField ≃+* M.functionField,
        (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
          f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
            algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) ∧
      nativeDiscPointBirational p₀ ∧
      let pC := fun y => (⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀]
        exact (pts y).property⟩ : Xc)
      nativeDiscPointConnectedMap pC ∧
      ConnectedSpace Y ∧ Topology.IsQuotientMap pC ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointImmersion 𝒢 i v hv E z ev ∧
        nativeDiscPointProjections β E V ∧
        SecondCountableTopology V ∧
        ∃ _ : SigmaCompactSpace V,
        ∃ _ : T2Space V,
        (nativeDiscPointSections E z ev ∧ nativeDiscPointStalkJets (π ≫ s') E rV) ∧
        nativeDiscPointDense z ∧
        ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        (∀ i : Ω → V, (∀ x, rV (i x) = (pts x.val).val ≫ p₀) → i = iV) ∧
        nativeDiscPointReach p₀ m z iV ∧
        ∃ hfor : nativeDiscPointForward E iV,
        (∀ χ : Form E V 2,
          (∀ R, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ R → ∀ x, 0 ≤ R (iV x)) ∧
          ∀ T R, nativeDiscPointDensityTests p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ T R →
            ∀ t ∈ Ioo 0 T, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val)
              z₀ α (π ≫ s') rV χ (R t) ∧ ∀ s ∈ Ioo 0 T, ∀ x, R t (iV x) = R s (iV x)) ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
        (∀ C, nativeDiscPointModel HX C → C = AV) ∧ (∀ C, nativeDiscPointModel HY C → C = BV) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      AV + T • χV = BV ∧
      ∀ Φ : ℝ → V → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, E) x, u ≠ 0 →
        0 < localDdc (fun y => (1 - t / T) * HX x y + t / T * HY x y + Φ t y) x u (J x u)) →
      nativeDiscPointKltCoordinates d i p₀ e E z₀ α
        (π ≫ s') rV χV T HX HY Φ →
      let R := nativeDiscPointObservedDensity (F := E) T HX HY Φ
      let D := R t₀
      (∀ t ∈ Ioo 0 T, R t = D) ∧ nativeDiscPointLeviFlow (F := E) T HX HY Φ D ∧
      nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      (∀ x, 0 < D x) ∧ (∀ D', nativeDiscPointLeviFlow (F := E) T HX HY Φ D' → D' = D) ∧
      nativeDiscPointScalar T AV χV Φ D ∧
      ∃ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (fV νV : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
        (∀ t ∈ Ioo 0 T, ⇑(fV t) = Φ t) ∧ nativeDiscPointPath T AV χV h fV νV ∧
        (∀ t ∈ Ioo 0 T, ∀ y, νV t y = 2 * Real.log
          (((n + 2).factorial : ℝ) * chartDensity (h t) y y / D y)) ∧
        (∀ h' ν', nativeDiscPointPath T AV χV h' fV ν' →
          ∀ t ∈ Ioo 0 T, h' t = h t ∧ ν' t = νV t) ∧
        ∃ g, nativeDiscPointTransport iV h g ∧
        (∀ g', nativeDiscPointTransport iV h g' → g' = g) ∧
      let L := fun x => |(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x : E →L[ℝ] E).det|
      (∀ x, 0 < L x) ∧ (∀ t x, chartDensity (g t) x x =
        L x * chartDensity (h t) (iV x) (iV x)) ∧
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let A₀ := DifferentialForm.pullback iV hR AV
      let χ₀ := DifferentialForm.pullback iV hR χV
      let f₀ := fun t => (⟨(fV t) ∘ iV, (fV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      let ν₀ := fun t => (⟨(νV t) ∘ iV, (νV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T A₀ χ₀ g f₀ ν₀ ∧
      let X₀ := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
      let evX := fun g : Spec (CommRingCat.of ℂ) ⟶ X => nativeDiscPointEvaluation g
      let F₀ := fun p g => P p fun l => nativeDiscPatchEval 𝒢 i X₀ evX (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) g
      let F₁ := fun p g => P₁ p fun l => nativeDiscPatchEval 𝒞 (π ≫ i') X₀ evX (v' (o p))
        (Away.isLocalizationElem (hv' (o p)) (hv' l)) g
      (nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV AV F₀ ∧
      nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV (AV + T • χV) F₁ ∧
      nativeDiscPointEquivalent Ω A₀ B₀ ∧
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ ∧
      nativeDiscPointHermitian p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointFieldFrame p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointCoframe p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointGenerators p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointWedge p₀ E m ε z₀ α Ω iV χV D ∧
      nativeDiscPointPluri p₀ E m ε z₀ α Ω iV χV D ∧
      (∀ x, L x = ‖(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) iV x : E →L[ℂ] E).det‖ ^ 2) ∧
      nativeDiscPointStatic p₀ E m ε z₀ α Ω χ₀ (fun x => L x * D (iV x)) ∧
      (
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ (u : V → ℝ) (K₀ : ℝ), Measurable u → (∀ x, -K₀ ≤ u x) →
      nativeDiscPointChartTrace E Φ u →
      let ξ := riemannianVolumeMeasure 𝓘(ℝ, E) V (h t₀)
      Measure.IsOpenPosMeasure ξ ∧ IsLocallyFiniteMeasure ξ ∧
      (∀ q : SmoothRiemannianMetric 𝓘(ℝ, E) V,
        nativeDiscPointLocalTrace (riemannianVolumeMeasure 𝓘(ℝ, E) V q) Φ u K₀) ∧
      ∃ μ : Measure V, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      ξ ≪ μ ∧ μ ≪ ξ ∧ nativeDiscPointInitial μ Φ u K₀ ∧
      let m₀ := μ.comap iV
      Measure.IsOpenPosMeasure m₀ ∧ m₀.map iV = μ.restrict (Set.range iV) ∧
      (∀ t, eLpNorm ((fun y => fV t y - u y) ∘ iV) 1 m₀ ≤
        eLpNorm (fun y => fV t y - u y) 1 μ) ∧
      nativeDiscPointInitial m₀ (fun t x => fV t (iV x)) (u ∘ iV) K₀ ∧
      ((∀ l, -1 < α l) →
      nativeDiscPointBirational π →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) ∧
      nativeDiscPointBirational p' ∧
      ∀ _ : (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
          (∃ Q, nativeDiscHeatEvolution A T Q) ∧
          ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
            (∀ Q, nativeDiscHeatEvolution A T Q →
              (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
              ∀ a ∈ Ioo 0 T, ∀ y,
                nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
            let : LocallyCompactSpace Z₁ :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
            let G := fun s y z =>
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                (nativeRowMeasure (ν s) (l s z))
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G)))

/-- Transfer the given equation from regular functions on any Cartier patch. -/
theorem native_disc_iso_marking_pointkltcoordinates :
    nativeDiscIsoMarkingPointkltcoordinatesContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointkltunit 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
    M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, H⟩ :=
    hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
  refine ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, ?_⟩
  as_aux_lemma =>
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, loc, lN, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, loc, lN, ?_⟩
    intro _ b' b pts m ε δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar
    obtain ⟨hM, hX, hreg, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨hM, hX, hreg, CY, hy, k, ?_⟩
    intro c hnorm aX PX aY PY hx hy' a P o P₁
    obtain ⟨hc, hW, H⟩ := H hnorm aX PX aY PY hx hy'
    refine ⟨hc, hW, ?_⟩
    intro Z D ψ ρ
    obtain ⟨hP, hP₁, H⟩ := H
    refine ⟨hP, hP₁, ?_⟩
    intro H₀ H₁
    obtain ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := H
    refine ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
    intro B₀ B₁ resLift
    obtain ⟨hrank, step⟩ := step
    refine ⟨hrank, ?_⟩
    intro resUnit
    obtain ⟨h, hh, huni, step⟩ := step
    refine ⟨h, hh, huni, ?_⟩
    obtain ⟨hdim, hreg, e, he, hu', hb₀, H⟩ := step
    refine ⟨hdim, hreg, e, he, hu', hb₀, ?_⟩
    intro pC
    obtain ⟨hpc, hcon, hq, H⟩ := H
    refine ⟨hpc, hcon, hq, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, H⟩ := H
    refine ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, hA', hB', H⟩ := H
      refine ⟨AV, BV, hA, hB, hA', hB', ?_⟩
      intro T t₀ ht χV
      obtain ⟨hχ, H⟩ := H T t₀ ht
      refine ⟨hχ, ?_⟩
      intro Φ hΦ hbound hpos hdens
      exact H Φ hΦ hbound hpos (native_disc_marking_pointkltcoordinates d i p₀ e E
        z₀ α (π ≫ s') rV χV T HX HY Φ hx₀ hr (fun v => v.property)
        (by rw [hn']; exact hX) hsec.1.1 loc.2.2.2.1 hsec.2 hdens)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointkltcoordinates))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Recover the regular scalar law on projective minors -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Recover the regular scalar law on projective minors. -/
def nativeDiscIsoMarkingPointkltminorsContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      IsProper s' ∧ IsProper (π ≫ s') ∧ IsProper (p' ≫ s') ∧ IsProper p₀ ∧ IsProper π ∧
      (∃ j₀ : M ⟶ CategoryTheory.Limits.pullback (baseℂ r) (π ≫ s'), IsClosedImmersion j₀ ∧
        j₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ r) (π ≫ s') = j ∧
        j₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ r) (π ≫ s') = p₀) ∧
      (∃ i₀ : X ⟶ CategoryTheory.Limits.pullback (baseℂ d) s', IsClosedImmersion i₀ ∧
        i₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ d) s' = i ∧
        i₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ d) s' = π) ∧
    ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y,
    T2Space Y ∧ T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    (nativeDiscPointCotangent (p' ≫ s') ∧ nativeDiscPointCotangent (π ≫ s') ∧
      nativeDiscPointJacRatio (p' ≫ s') ∧ nativeDiscPointJacRatio (π ≫ s') ∧
      nativeDiscPointDiffBasis (p' ≫ s') ∧ nativeDiscPointDiffBasis (π ≫ s')) ∧
    nativeDiscPointLines t i' (fun y : N => y.val) ∧
    ∀ [ConnectedSpace Xc],
      let b' := nativeDiscPointScalars s'
      let b := π.appTop.hom.comp b'
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      nativeDiscPointHeight (p' ≫ s') (n + 2) ∧ nativeDiscPointHeight (π ≫ s') (n + 2) ∧
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y, ∃ k : Y → Fin l,
      let c := fun p : Y => chartAt E p
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      let a := fun y => aX ((pts y).val ≫ p₀)
      let P := fun y => PX ((pts y).val ≫ p₀)
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) ∧
      (∀ p, nativeDiscPointRatioChart r j (fun y => (pts ((c p).symm y)).val)
        (c p p) (k p)) ∧
      let Z := fun p z l => nativeDiscPatchEval 𝒢 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒢 (p₀ ≫ i) v hv m ε a P ∧
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ ∧
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      ∃ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
      (∀ C, nativeDiscPointBackground c U H₀ C → C = C₀) ∧
      (∀ C, nativeDiscPointBackground c U H₁ C → C = C₁) ∧
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) ∧
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      nativeDiscPointDimension m (n + 2) ∧
      nativeDiscPointRegular p₀ m (n + 2) ∧
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      (∀ f : X.functionField ≃+* M.functionField,
        (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
          f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
            algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) ∧
      nativeDiscPointBirational p₀ ∧
      let pC := fun y => (⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀]
        exact (pts y).property⟩ : Xc)
      nativeDiscPointConnectedMap pC ∧
      ConnectedSpace Y ∧ Topology.IsQuotientMap pC ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointImmersion 𝒢 i v hv E z ev ∧
        nativeDiscPointProjections β E V ∧
        SecondCountableTopology V ∧
        ∃ _ : SigmaCompactSpace V,
        ∃ _ : T2Space V,
        (nativeDiscPointSections E z ev ∧ nativeDiscPointStalkJets (π ≫ s') E rV) ∧
        nativeDiscPointDense z ∧
        ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        (∀ i : Ω → V, (∀ x, rV (i x) = (pts x.val).val ≫ p₀) → i = iV) ∧
        nativeDiscPointReach p₀ m z iV ∧
        ∃ hfor : nativeDiscPointForward E iV,
        (∀ χ : Form E V 2,
          (∀ R, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ R → ∀ x, 0 ≤ R (iV x)) ∧
          ∀ T R, nativeDiscPointDensityTests p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ T R →
            ∀ t ∈ Ioo 0 T, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val)
              z₀ α (π ≫ s') rV χ (R t) ∧ ∀ s ∈ Ioo 0 T, ∀ x, R t (iV x) = R s (iV x)) ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
        (∀ C, nativeDiscPointModel HX C → C = AV) ∧ (∀ C, nativeDiscPointModel HY C → C = BV) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      (AV + T • χV = BV ∧
        ∀ Φ, nativeDiscPointKltMinors d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ ↔
        nativeDiscPointKltCoordinates d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ) ∧
      ∀ Φ : ℝ → V → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, E) x, u ≠ 0 →
        0 < localDdc (fun y => (1 - t / T) * HX x y + t / T * HY x y + Φ t y) x u (J x u)) →
      nativeDiscPointKltMinors d i p₀ e E z₀ α
        (π ≫ s') rV χV T HX HY Φ →
      let R := nativeDiscPointObservedDensity (F := E) T HX HY Φ
      let D := R t₀
      (∀ t ∈ Ioo 0 T, R t = D) ∧ nativeDiscPointLeviFlow (F := E) T HX HY Φ D ∧
      nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      (∀ x, 0 < D x) ∧ (∀ D', nativeDiscPointLeviFlow (F := E) T HX HY Φ D' → D' = D) ∧
      nativeDiscPointScalar T AV χV Φ D ∧
      ∃ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (fV νV : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
        (∀ t ∈ Ioo 0 T, ⇑(fV t) = Φ t) ∧ nativeDiscPointPath T AV χV h fV νV ∧
        (∀ t ∈ Ioo 0 T, ∀ y, νV t y = 2 * Real.log
          (((n + 2).factorial : ℝ) * chartDensity (h t) y y / D y)) ∧
        (∀ h' ν', nativeDiscPointPath T AV χV h' fV ν' →
          ∀ t ∈ Ioo 0 T, h' t = h t ∧ ν' t = νV t) ∧
        ∃ g, nativeDiscPointTransport iV h g ∧
        (∀ g', nativeDiscPointTransport iV h g' → g' = g) ∧
      let L := fun x => |(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x : E →L[ℝ] E).det|
      (∀ x, 0 < L x) ∧ (∀ t x, chartDensity (g t) x x =
        L x * chartDensity (h t) (iV x) (iV x)) ∧
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let A₀ := DifferentialForm.pullback iV hR AV
      let χ₀ := DifferentialForm.pullback iV hR χV
      let f₀ := fun t => (⟨(fV t) ∘ iV, (fV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      let ν₀ := fun t => (⟨(νV t) ∘ iV, (νV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T A₀ χ₀ g f₀ ν₀ ∧
      let X₀ := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
      let evX := fun g : Spec (CommRingCat.of ℂ) ⟶ X => nativeDiscPointEvaluation g
      let F₀ := fun p g => P p fun l => nativeDiscPatchEval 𝒢 i X₀ evX (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) g
      let F₁ := fun p g => P₁ p fun l => nativeDiscPatchEval 𝒞 (π ≫ i') X₀ evX (v' (o p))
        (Away.isLocalizationElem (hv' (o p)) (hv' l)) g
      (nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV AV F₀ ∧
      nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV (AV + T • χV) F₁ ∧
      nativeDiscPointEquivalent Ω A₀ B₀ ∧
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ ∧
      nativeDiscPointHermitian p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointFieldFrame p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointCoframe p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointGenerators p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointWedge p₀ E m ε z₀ α Ω iV χV D ∧
      nativeDiscPointPluri p₀ E m ε z₀ α Ω iV χV D ∧
      (∀ x, L x = ‖(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) iV x : E →L[ℂ] E).det‖ ^ 2) ∧
      nativeDiscPointStatic p₀ E m ε z₀ α Ω χ₀ (fun x => L x * D (iV x)) ∧
      (
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ (u : V → ℝ) (K₀ : ℝ), Measurable u → (∀ x, -K₀ ≤ u x) →
      nativeDiscPointChartTrace E Φ u →
      let ξ := riemannianVolumeMeasure 𝓘(ℝ, E) V (h t₀)
      Measure.IsOpenPosMeasure ξ ∧ IsLocallyFiniteMeasure ξ ∧
      (∀ q : SmoothRiemannianMetric 𝓘(ℝ, E) V,
        nativeDiscPointLocalTrace (riemannianVolumeMeasure 𝓘(ℝ, E) V q) Φ u K₀) ∧
      ∃ μ : Measure V, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      ξ ≪ μ ∧ μ ≪ ξ ∧ nativeDiscPointInitial μ Φ u K₀ ∧
      let m₀ := μ.comap iV
      Measure.IsOpenPosMeasure m₀ ∧ m₀.map iV = μ.restrict (Set.range iV) ∧
      (∀ t, eLpNorm ((fun y => fV t y - u y) ∘ iV) 1 m₀ ≤
        eLpNorm (fun y => fV t y - u y) 1 μ) ∧
      nativeDiscPointInitial m₀ (fun t x => fV t (iV x)) (u ∘ iV) K₀ ∧
      ((∀ l, -1 < α l) →
      nativeDiscPointBirational π →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) ∧
      nativeDiscPointBirational p' ∧
      ∀ _ : (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
          (∃ Q, nativeDiscHeatEvolution A T Q) ∧
          ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
            (∀ Q, nativeDiscHeatEvolution A T Q →
              (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
              ∀ a ∈ Ioo 0 T, ∀ y,
                nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
            let : LocallyCompactSpace Z₁ :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
            let G := fun s y z =>
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                (nativeRowMeasure (ν s) (l s z))
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G)))

/-- Use the finite projective tests and retain their equivalence to the local law. -/
theorem native_disc_iso_marking_pointkltminors :
    nativeDiscIsoMarkingPointkltminorsContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointkltcoordinates 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
    M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, H⟩ :=
    hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
  refine ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, ?_⟩
  as_aux_lemma =>
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, loc, lN, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, loc, lN, ?_⟩
    intro _ b' b pts m ε δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar
    obtain ⟨hM, hX, hreg, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨hM, hX, hreg, CY, hy, k, ?_⟩
    intro c hnorm aX PX aY PY hx hy' a P o P₁
    obtain ⟨hc, hW, H⟩ := H hnorm aX PX aY PY hx hy'
    refine ⟨hc, hW, ?_⟩
    intro Z D ψ ρ
    obtain ⟨hP, hP₁, H⟩ := H
    refine ⟨hP, hP₁, ?_⟩
    intro H₀ H₁
    obtain ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := H
    refine ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
    intro B₀ B₁ resLift
    obtain ⟨hrank, step⟩ := step
    refine ⟨hrank, ?_⟩
    intro resUnit
    obtain ⟨h, hh, huni, step⟩ := step
    refine ⟨h, hh, huni, ?_⟩
    obtain ⟨hdim, hreg, e, he, hu', hb₀, H⟩ := step
    refine ⟨hdim, hreg, e, he, hu', hb₀, ?_⟩
    intro pC
    obtain ⟨hpc, hcon, hq, H⟩ := H
    refine ⟨hpc, hcon, hq, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, H⟩ := H
    refine ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, hA', hB', H⟩ := H
      refine ⟨AV, BV, hA, hB, hA', hB', ?_⟩
      intro T t₀ ht χV
      obtain ⟨hχ, H⟩ := H T t₀ ht
      have heq := fun Φ => native_disc_marking_pointkltminors d i p₀ e E
        z₀ α (π ≫ s') rV χV T HX HY Φ hx₀ hr (fun v => v.property)
        (by rw [hn']; exact hX) hi hsec.1 loc.2.2.2.1 hsec.2
      refine ⟨⟨hχ, heq⟩, ?_⟩
      intro Φ hΦ hbound hpos hdens
      exact H Φ hΦ hbound hpos ((heq Φ).mp hdens)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointkltminors))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Curvature independent of the Cartier frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Curvature independent of the Cartier frame. -/
def nativeDiscIsoMarkingPointkltmetricContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      IsProper s' ∧ IsProper (π ≫ s') ∧ IsProper (p' ≫ s') ∧ IsProper p₀ ∧ IsProper π ∧
      (∃ j₀ : M ⟶ CategoryTheory.Limits.pullback (baseℂ r) (π ≫ s'), IsClosedImmersion j₀ ∧
        j₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ r) (π ≫ s') = j ∧
        j₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ r) (π ≫ s') = p₀) ∧
      (∃ i₀ : X ⟶ CategoryTheory.Limits.pullback (baseℂ d) s', IsClosedImmersion i₀ ∧
        i₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ d) s' = i ∧
        i₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ d) s' = π) ∧
    ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y,
    T2Space Y ∧ T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    (nativeDiscPointCotangent (p' ≫ s') ∧ nativeDiscPointCotangent (π ≫ s') ∧
      nativeDiscPointJacRatio (p' ≫ s') ∧ nativeDiscPointJacRatio (π ≫ s') ∧
      nativeDiscPointDiffBasis (p' ≫ s') ∧ nativeDiscPointDiffBasis (π ≫ s')) ∧
    nativeDiscPointLines t i' (fun y : N => y.val) ∧
    ∀ [ConnectedSpace Xc],
      let b' := nativeDiscPointScalars s'
      let b := π.appTop.hom.comp b'
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      nativeDiscPointHeight (p' ≫ s') (n + 2) ∧ nativeDiscPointHeight (π ≫ s') (n + 2) ∧
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y, ∃ k : Y → Fin l,
      let c := fun p : Y => chartAt E p
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      let a := fun y => aX ((pts y).val ≫ p₀)
      let P := fun y => PX ((pts y).val ≫ p₀)
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) ∧
      (∀ p, nativeDiscPointRatioChart r j (fun y => (pts ((c p).symm y)).val)
        (c p p) (k p)) ∧
      let Z := fun p z l => nativeDiscPatchEval 𝒢 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒢 (p₀ ≫ i) v hv m ε a P ∧
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ ∧
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      ∃ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
      (∀ C, nativeDiscPointBackground c U H₀ C → C = C₀) ∧
      (∀ C, nativeDiscPointBackground c U H₁ C → C = C₁) ∧
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) ∧
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      nativeDiscPointDimension m (n + 2) ∧
      nativeDiscPointRegular p₀ m (n + 2) ∧
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      (∀ f : X.functionField ≃+* M.functionField,
        (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
          f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
            algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) ∧
      nativeDiscPointBirational p₀ ∧
      let pC := fun y => (⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀]
        exact (pts y).property⟩ : Xc)
      nativeDiscPointConnectedMap pC ∧
      ConnectedSpace Y ∧ Topology.IsQuotientMap pC ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointImmersion 𝒢 i v hv E z ev ∧
        nativeDiscPointProjections β E V ∧
        SecondCountableTopology V ∧
        ∃ _ : SigmaCompactSpace V,
        ∃ _ : T2Space V,
        (nativeDiscPointSections E z ev ∧ nativeDiscPointStalkJets (π ≫ s') E rV) ∧
        nativeDiscPointDense z ∧
        ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        (∀ i : Ω → V, (∀ x, rV (i x) = (pts x.val).val ≫ p₀) → i = iV) ∧
        nativeDiscPointReach p₀ m z iV ∧
        ∃ hfor : nativeDiscPointForward E iV,
        (∀ χ : Form E V 2,
          (∀ R, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ R → ∀ x, 0 ≤ R (iV x)) ∧
          ∀ T R, nativeDiscPointDensityTests p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ T R →
            ∀ t ∈ Ioo 0 T, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val)
              z₀ α (π ≫ s') rV χ (R t) ∧ ∀ s ∈ Ioo 0 T, ∀ x, R t (iV x) = R s (iV x)) ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
        (∀ C, nativeDiscPointModel HX C → C = AV) ∧ (∀ C, nativeDiscPointModel HY C → C = BV) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      (AV + T • χV = BV ∧
        ∀ Φ, nativeDiscPointKltMetric d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ ↔
        nativeDiscPointKltCoordinates d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ) ∧
      ∀ Φ : ℝ → V → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, E) x, u ≠ 0 →
        0 < localDdc (fun y => (1 - t / T) * HX x y + t / T * HY x y + Φ t y) x u (J x u)) →
      nativeDiscPointKltMetric d i p₀ e E z₀ α
        (π ≫ s') rV χV T HX HY Φ →
      let R := nativeDiscPointObservedDensity (F := E) T HX HY Φ
      let D := R t₀
      (∀ t ∈ Ioo 0 T, R t = D) ∧ nativeDiscPointLeviFlow (F := E) T HX HY Φ D ∧
      nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      (∀ x, 0 < D x) ∧ (∀ D', nativeDiscPointLeviFlow (F := E) T HX HY Φ D' → D' = D) ∧
      nativeDiscPointScalar T AV χV Φ D ∧
      ∃ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (fV νV : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
        (∀ t ∈ Ioo 0 T, ⇑(fV t) = Φ t) ∧ nativeDiscPointPath T AV χV h fV νV ∧
        (∀ t ∈ Ioo 0 T, ∀ y, νV t y = 2 * Real.log
          (((n + 2).factorial : ℝ) * chartDensity (h t) y y / D y)) ∧
        (∀ h' ν', nativeDiscPointPath T AV χV h' fV ν' →
          ∀ t ∈ Ioo 0 T, h' t = h t ∧ ν' t = νV t) ∧
        ∃ g, nativeDiscPointTransport iV h g ∧
        (∀ g', nativeDiscPointTransport iV h g' → g' = g) ∧
      let L := fun x => |(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x : E →L[ℝ] E).det|
      (∀ x, 0 < L x) ∧ (∀ t x, chartDensity (g t) x x =
        L x * chartDensity (h t) (iV x) (iV x)) ∧
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let A₀ := DifferentialForm.pullback iV hR AV
      let χ₀ := DifferentialForm.pullback iV hR χV
      let f₀ := fun t => (⟨(fV t) ∘ iV, (fV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      let ν₀ := fun t => (⟨(νV t) ∘ iV, (νV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T A₀ χ₀ g f₀ ν₀ ∧
      let X₀ := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
      let evX := fun g : Spec (CommRingCat.of ℂ) ⟶ X => nativeDiscPointEvaluation g
      let F₀ := fun p g => P p fun l => nativeDiscPatchEval 𝒢 i X₀ evX (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) g
      let F₁ := fun p g => P₁ p fun l => nativeDiscPatchEval 𝒞 (π ≫ i') X₀ evX (v' (o p))
        (Away.isLocalizationElem (hv' (o p)) (hv' l)) g
      (nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV AV F₀ ∧
      nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV (AV + T • χV) F₁ ∧
      nativeDiscPointEquivalent Ω A₀ B₀ ∧
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ ∧
      nativeDiscPointHermitian p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointFieldFrame p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointCoframe p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointGenerators p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointWedge p₀ E m ε z₀ α Ω iV χV D ∧
      nativeDiscPointPluri p₀ E m ε z₀ α Ω iV χV D ∧
      (∀ x, L x = ‖(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) iV x : E →L[ℂ] E).det‖ ^ 2) ∧
      nativeDiscPointStatic p₀ E m ε z₀ α Ω χ₀ (fun x => L x * D (iV x)) ∧
      (
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ (u : V → ℝ) (K₀ : ℝ), Measurable u → (∀ x, -K₀ ≤ u x) →
      nativeDiscPointChartTrace E Φ u →
      let ξ := riemannianVolumeMeasure 𝓘(ℝ, E) V (h t₀)
      Measure.IsOpenPosMeasure ξ ∧ IsLocallyFiniteMeasure ξ ∧
      (∀ q : SmoothRiemannianMetric 𝓘(ℝ, E) V,
        nativeDiscPointLocalTrace (riemannianVolumeMeasure 𝓘(ℝ, E) V q) Φ u K₀) ∧
      ∃ μ : Measure V, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      ξ ≪ μ ∧ μ ≪ ξ ∧ nativeDiscPointInitial μ Φ u K₀ ∧
      let m₀ := μ.comap iV
      Measure.IsOpenPosMeasure m₀ ∧ m₀.map iV = μ.restrict (Set.range iV) ∧
      (∀ t, eLpNorm ((fun y => fV t y - u y) ∘ iV) 1 m₀ ≤
        eLpNorm (fun y => fV t y - u y) 1 μ) ∧
      nativeDiscPointInitial m₀ (fun t x => fV t (iV x)) (u ∘ iV) K₀ ∧
      ((∀ l, -1 < α l) →
      nativeDiscPointBirational π →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) ∧
      nativeDiscPointBirational p' ∧
      ∀ _ : (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
          (∃ Q, nativeDiscHeatEvolution A T Q) ∧
          ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
            (∀ Q, nativeDiscHeatEvolution A T Q →
              (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
              ∀ a ∈ Ioo 0 T, ∀ y,
                nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
            let : LocallyCompactSpace Z₁ :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
            let G := fun s y z =>
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                (nativeRowMeasure (ν s) (l s z))
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G)))

/-- Transport the one-patch curvature identity to all the regular scalar tests. -/
theorem native_disc_iso_marking_pointkltmetric :
    nativeDiscIsoMarkingPointkltmetricContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointkltminors 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
    M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, H⟩ :=
    hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
  refine ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, ?_⟩
  as_aux_lemma =>
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, loc, lN, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, loc, lN, ?_⟩
    intro _ b' b pts m ε δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar
    obtain ⟨hM, hX, hreg, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨hM, hX, hreg, CY, hy, k, ?_⟩
    intro c hnorm aX PX aY PY hx hy' a P o P₁
    obtain ⟨hc, hW, H⟩ := H hnorm aX PX aY PY hx hy'
    refine ⟨hc, hW, ?_⟩
    intro Z D ψ ρ
    obtain ⟨hP, hP₁, H⟩ := H
    refine ⟨hP, hP₁, ?_⟩
    intro H₀ H₁
    obtain ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := H
    refine ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
    intro B₀ B₁ resLift
    obtain ⟨hrank, step⟩ := step
    refine ⟨hrank, ?_⟩
    intro resUnit
    obtain ⟨h, hh, huni, step⟩ := step
    refine ⟨h, hh, huni, ?_⟩
    obtain ⟨hdim, hreg, e, he, hu', hb₀, H⟩ := step
    refine ⟨hdim, hreg, e, he, hu', hb₀, ?_⟩
    intro pC
    obtain ⟨hpc, hcon, hq, H⟩ := H
    refine ⟨hpc, hcon, hq, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, H⟩ := H
    refine ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, hA', hB', H⟩ := H
      refine ⟨AV, BV, hA, hB, hA', hB', ?_⟩
      intro T t₀ ht χV
      obtain ⟨⟨hχ, he⟩, H⟩ := H T t₀ ht
      have heq := fun Φ => native_disc_marking_pointkltmetric d i p₀ e E
        z₀ α (π ≫ s') rV χV T HX HY Φ hr hsec.1
      refine ⟨⟨hχ, fun Φ => (heq Φ).trans (he Φ)⟩, ?_⟩
      intro Φ hΦ hbound hpos hdens
      exact H Φ hΦ hbound hpos ((heq Φ).mp hdens)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointkltmetric))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # The smooth Bott–Chern correction on the original space -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- The smooth Bott–Chern correction on the original space. -/
def nativeDiscIsoMarkingPointkltbcContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      IsProper s' ∧ IsProper (π ≫ s') ∧ IsProper (p' ≫ s') ∧ IsProper p₀ ∧ IsProper π ∧
      (∃ j₀ : M ⟶ CategoryTheory.Limits.pullback (baseℂ r) (π ≫ s'), IsClosedImmersion j₀ ∧
        j₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ r) (π ≫ s') = j ∧
        j₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ r) (π ≫ s') = p₀) ∧
      (∃ i₀ : X ⟶ CategoryTheory.Limits.pullback (baseℂ d) s', IsClosedImmersion i₀ ∧
        i₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ d) s' = i ∧
        i₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ d) s' = π) ∧
    ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y,
    T2Space Y ∧ T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    (nativeDiscPointCotangent (p' ≫ s') ∧ nativeDiscPointCotangent (π ≫ s') ∧
      nativeDiscPointJacRatio (p' ≫ s') ∧ nativeDiscPointJacRatio (π ≫ s') ∧
      nativeDiscPointDiffBasis (p' ≫ s') ∧ nativeDiscPointDiffBasis (π ≫ s')) ∧
    nativeDiscPointLines t i' (fun y : N => y.val) ∧
    ∀ [ConnectedSpace Xc],
      let b' := nativeDiscPointScalars s'
      let b := π.appTop.hom.comp b'
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      nativeDiscPointHeight (p' ≫ s') (n + 2) ∧ nativeDiscPointHeight (π ≫ s') (n + 2) ∧
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y, ∃ k : Y → Fin l,
      let c := fun p : Y => chartAt E p
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      let a := fun y => aX ((pts y).val ≫ p₀)
      let P := fun y => PX ((pts y).val ≫ p₀)
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) ∧
      (∀ p, nativeDiscPointRatioChart r j (fun y => (pts ((c p).symm y)).val)
        (c p p) (k p)) ∧
      let Z := fun p z l => nativeDiscPatchEval 𝒢 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒢 (p₀ ≫ i) v hv m ε a P ∧
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ ∧
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      ∃ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
      (∀ C, nativeDiscPointBackground c U H₀ C → C = C₀) ∧
      (∀ C, nativeDiscPointBackground c U H₁ C → C = C₁) ∧
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) ∧
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      nativeDiscPointDimension m (n + 2) ∧
      nativeDiscPointRegular p₀ m (n + 2) ∧
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      (∀ f : X.functionField ≃+* M.functionField,
        (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
          f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
            algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) ∧
      nativeDiscPointBirational p₀ ∧
      let pC := fun y => (⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀]
        exact (pts y).property⟩ : Xc)
      nativeDiscPointConnectedMap pC ∧
      ConnectedSpace Y ∧ Topology.IsQuotientMap pC ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointImmersion 𝒢 i v hv E z ev ∧
        nativeDiscPointProjections β E V ∧
        SecondCountableTopology V ∧
        ∃ _ : SigmaCompactSpace V,
        ∃ _ : T2Space V,
        (nativeDiscPointSections E z ev ∧ nativeDiscPointStalkJets (π ≫ s') E rV) ∧
        nativeDiscPointDense z ∧
        ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        (∀ i : Ω → V, (∀ x, rV (i x) = (pts x.val).val ≫ p₀) → i = iV) ∧
        nativeDiscPointReach p₀ m z iV ∧
        ∃ hfor : nativeDiscPointForward E iV,
        (∀ χ : Form E V 2,
          (∀ R, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ R → ∀ x, 0 ≤ R (iV x)) ∧
          ∀ T R, nativeDiscPointDensityTests p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ T R →
            ∀ t ∈ Ioo 0 T, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val)
              z₀ α (π ≫ s') rV χ (R t) ∧ ∀ s ∈ Ioo 0 T, ∀ x, R t (iV x) = R s (iV x)) ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
        (∀ C, nativeDiscPointModel HX C → C = AV) ∧ (∀ C, nativeDiscPointModel HY C → C = BV) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      (AV + T • χV = BV ∧
        ∀ Φ, nativeDiscPointKltBC d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ ↔
        nativeDiscPointKltCoordinates d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ) ∧
      ∀ Φ : ℝ → V → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, E) x, u ≠ 0 →
        0 < localDdc (fun y => (1 - t / T) * HX x y + t / T * HY x y + Φ t y) x u (J x u)) →
      nativeDiscPointKltBC d i p₀ e E z₀ α
        (π ≫ s') rV χV T HX HY Φ →
      let R := nativeDiscPointObservedDensity (F := E) T HX HY Φ
      let D := R t₀
      (∀ t ∈ Ioo 0 T, R t = D) ∧ nativeDiscPointLeviFlow (F := E) T HX HY Φ D ∧
      nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      (∀ x, 0 < D x) ∧ (∀ D', nativeDiscPointLeviFlow (F := E) T HX HY Φ D' → D' = D) ∧
      nativeDiscPointScalar T AV χV Φ D ∧
      ∃ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (fV νV : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
        (∀ t ∈ Ioo 0 T, ⇑(fV t) = Φ t) ∧ nativeDiscPointPath T AV χV h fV νV ∧
        (∀ t ∈ Ioo 0 T, ∀ y, νV t y = 2 * Real.log
          (((n + 2).factorial : ℝ) * chartDensity (h t) y y / D y)) ∧
        (∀ h' ν', nativeDiscPointPath T AV χV h' fV ν' →
          ∀ t ∈ Ioo 0 T, h' t = h t ∧ ν' t = νV t) ∧
        ∃ g, nativeDiscPointTransport iV h g ∧
        (∀ g', nativeDiscPointTransport iV h g' → g' = g) ∧
      let L := fun x => |(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x : E →L[ℝ] E).det|
      (∀ x, 0 < L x) ∧ (∀ t x, chartDensity (g t) x x =
        L x * chartDensity (h t) (iV x) (iV x)) ∧
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let A₀ := DifferentialForm.pullback iV hR AV
      let χ₀ := DifferentialForm.pullback iV hR χV
      let f₀ := fun t => (⟨(fV t) ∘ iV, (fV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      let ν₀ := fun t => (⟨(νV t) ∘ iV, (νV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T A₀ χ₀ g f₀ ν₀ ∧
      let X₀ := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
      let evX := fun g : Spec (CommRingCat.of ℂ) ⟶ X => nativeDiscPointEvaluation g
      let F₀ := fun p g => P p fun l => nativeDiscPatchEval 𝒢 i X₀ evX (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) g
      let F₁ := fun p g => P₁ p fun l => nativeDiscPatchEval 𝒞 (π ≫ i') X₀ evX (v' (o p))
        (Away.isLocalizationElem (hv' (o p)) (hv' l)) g
      (nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV AV F₀ ∧
      nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV (AV + T • χV) F₁ ∧
      nativeDiscPointEquivalent Ω A₀ B₀ ∧
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ ∧
      nativeDiscPointHermitian p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointFieldFrame p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointCoframe p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointGenerators p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointWedge p₀ E m ε z₀ α Ω iV χV D ∧
      nativeDiscPointPluri p₀ E m ε z₀ α Ω iV χV D ∧
      (∀ x, L x = ‖(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) iV x : E →L[ℂ] E).det‖ ^ 2) ∧
      nativeDiscPointStatic p₀ E m ε z₀ α Ω χ₀ (fun x => L x * D (iV x)) ∧
      (
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ (u : V → ℝ) (K₀ : ℝ), Measurable u → (∀ x, -K₀ ≤ u x) →
      nativeDiscPointChartTrace E Φ u →
      let ξ := riemannianVolumeMeasure 𝓘(ℝ, E) V (h t₀)
      Measure.IsOpenPosMeasure ξ ∧ IsLocallyFiniteMeasure ξ ∧
      (∀ q : SmoothRiemannianMetric 𝓘(ℝ, E) V,
        nativeDiscPointLocalTrace (riemannianVolumeMeasure 𝓘(ℝ, E) V q) Φ u K₀) ∧
      ∃ μ : Measure V, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      ξ ≪ μ ∧ μ ≪ ξ ∧ nativeDiscPointInitial μ Φ u K₀ ∧
      let m₀ := μ.comap iV
      Measure.IsOpenPosMeasure m₀ ∧ m₀.map iV = μ.restrict (Set.range iV) ∧
      (∀ t, eLpNorm ((fun y => fV t y - u y) ∘ iV) 1 m₀ ≤
        eLpNorm (fun y => fV t y - u y) 1 μ) ∧
      nativeDiscPointInitial m₀ (fun t x => fV t (iV x)) (u ∘ iV) K₀ ∧
      ((∀ l, -1 < α l) →
      nativeDiscPointBirational π →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) ∧
      nativeDiscPointBirational p' ∧
      ∀ _ : (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
          (∃ Q, nativeDiscHeatEvolution A T Q) ∧
          ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
            (∀ Q, nativeDiscHeatEvolution A T Q →
              (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
              ∀ a ∈ Ioo 0 T, ∀ y,
                nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
            let : LocallyCompactSpace Z₁ :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
            let G := fun s y z =>
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                (nativeRowMeasure (ν s) (l s z))
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G)))

/-- Realize the smooth correction on the original Hermitian data. -/
theorem native_disc_iso_marking_pointkltbc :
    nativeDiscIsoMarkingPointkltbcContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointkltmetric 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
    M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, H⟩ :=
    hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
  refine ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, ?_⟩
  as_aux_lemma =>
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, loc, lN, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, loc, lN, ?_⟩
    intro _ b' b pts m ε δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar
    obtain ⟨hM, hX, hreg, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨hM, hX, hreg, CY, hy, k, ?_⟩
    intro c hnorm aX PX aY PY hx hy' a P o P₁
    obtain ⟨hc, hW, H⟩ := H hnorm aX PX aY PY hx hy'
    refine ⟨hc, hW, ?_⟩
    intro Z D ψ ρ
    obtain ⟨hP, hP₁, H⟩ := H
    refine ⟨hP, hP₁, ?_⟩
    intro H₀ H₁
    obtain ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := H
    refine ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
    intro B₀ B₁ resLift
    obtain ⟨hrank, step⟩ := step
    refine ⟨hrank, ?_⟩
    intro resUnit
    obtain ⟨h, hh, huni, step⟩ := step
    refine ⟨h, hh, huni, ?_⟩
    obtain ⟨hdim, hreg, e, he, hu', hb₀, H⟩ := step
    refine ⟨hdim, hreg, e, he, hu', hb₀, ?_⟩
    intro pC
    obtain ⟨hpc, hcon, hq, H⟩ := H
    refine ⟨hpc, hcon, hq, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, H⟩ := H
    refine ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, hA', hB', H⟩ := H
      refine ⟨AV, BV, hA, hB, hA', hB', ?_⟩
      intro T t₀ ht χV
      obtain ⟨⟨hχ, he⟩, H⟩ := H T t₀ ht
      have heq := fun Φ => native_disc_marking_pointkltbc d i p₀ e E
        z₀ α (π ≫ s') rV χV T HX HY Φ hr hsec.1
      refine ⟨⟨hχ, fun Φ => (heq Φ).trans (he Φ)⟩, ?_⟩
      intro Φ hΦ hbound hpos hdens
      exact H Φ hΦ hbound hpos ((heq Φ).mp hdens)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointkltbc))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # The original potential and trace before the reference change -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- The original potential and trace before the reference change. -/
def nativeDiscIsoMarkingPointkltpathContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      IsProper s' ∧ IsProper (π ≫ s') ∧ IsProper (p' ≫ s') ∧ IsProper p₀ ∧ IsProper π ∧
      (∃ j₀ : M ⟶ CategoryTheory.Limits.pullback (baseℂ r) (π ≫ s'), IsClosedImmersion j₀ ∧
        j₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ r) (π ≫ s') = j ∧
        j₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ r) (π ≫ s') = p₀) ∧
      (∃ i₀ : X ⟶ CategoryTheory.Limits.pullback (baseℂ d) s', IsClosedImmersion i₀ ∧
        i₀ ≫ CategoryTheory.Limits.pullback.fst (baseℂ d) s' = i ∧
        i₀ ≫ CategoryTheory.Limits.pullback.snd (baseℂ d) s' = π) ∧
    ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y,
    T2Space Y ∧ T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    (nativeDiscPointCotangent (p' ≫ s') ∧ nativeDiscPointCotangent (π ≫ s') ∧
      nativeDiscPointJacRatio (p' ≫ s') ∧ nativeDiscPointJacRatio (π ≫ s') ∧
      nativeDiscPointDiffBasis (p' ≫ s') ∧ nativeDiscPointDiffBasis (π ≫ s')) ∧
    nativeDiscPointLines t i' (fun y : N => y.val) ∧
    ∀ [ConnectedSpace Xc],
      let b' := nativeDiscPointScalars s'
      let b := π.appTop.hom.comp b'
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      nativeDiscPointHeight (p' ≫ s') (n + 2) ∧ nativeDiscPointHeight (π ≫ s') (n + 2) ∧
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y, ∃ k : Y → Fin l,
      let c := fun p : Y => chartAt E p
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      let a := fun y => aX ((pts y).val ≫ p₀)
      let P := fun y => PX ((pts y).val ≫ p₀)
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) ∧
      (∀ p, nativeDiscPointRatioChart r j (fun y => (pts ((c p).symm y)).val)
        (c p p) (k p)) ∧
      let Z := fun p z l => nativeDiscPatchEval 𝒢 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒢 (p₀ ≫ i) v hv m ε a P ∧
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ ∧
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      ∃ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
      (∀ C, nativeDiscPointBackground c U H₀ C → C = C₀) ∧
      (∀ C, nativeDiscPointBackground c U H₁ C → C = C₁) ∧
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) ∧
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      nativeDiscPointDimension m (n + 2) ∧
      nativeDiscPointRegular p₀ m (n + 2) ∧
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      (∀ f : X.functionField ≃+* M.functionField,
        (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
          f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
            algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) ∧
      nativeDiscPointBirational p₀ ∧
      let pC := fun y => (⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀]
        exact (pts y).property⟩ : Xc)
      nativeDiscPointConnectedMap pC ∧
      ConnectedSpace Y ∧ Topology.IsQuotientMap pC ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointImmersion 𝒢 i v hv E z ev ∧
        nativeDiscPointProjections β E V ∧
        SecondCountableTopology V ∧
        ∃ _ : SigmaCompactSpace V,
        ∃ _ : T2Space V,
        (nativeDiscPointSections E z ev ∧ nativeDiscPointStalkJets (π ≫ s') E rV) ∧
        nativeDiscPointDense z ∧
        ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        (∀ i : Ω → V, (∀ x, rV (i x) = (pts x.val).val ≫ p₀) → i = iV) ∧
        nativeDiscPointReach p₀ m z iV ∧
        ∃ hfor : nativeDiscPointForward E iV,
        (∀ χ : Form E V 2,
          (∀ R, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ R → ∀ x, 0 ≤ R (iV x)) ∧
          ∀ T R, nativeDiscPointDensityTests p₀ e E (fun y => (pts y).val) z₀ α
            (π ≫ s') rV χ T R →
            ∀ t ∈ Ioo 0 T, nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val)
              z₀ α (π ≫ s') rV χ (R t) ∧ ∀ s ∈ Ioo 0 T, ∀ x, R t (iV x) = R s (iV x)) ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
        (∀ C, nativeDiscPointModel HX C → C = AV) ∧ (∀ C, nativeDiscPointModel HY C → C = BV) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      (AV + T • χV = BV ∧
        ∀ Φ, nativeDiscPointKltBC d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ ↔
        nativeDiscPointKltCoordinates d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY Φ) ∧
      ∀ (φ : ℝ → V → ℝ) (A B : V → ℝ) (L : ℝ),
      nativeDiscPointKltPath d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY φ A B L →
      let Φ := fun t y => φ t y - A y - t * B y
      ((∀ t x y, (1 - t / T) * (HX x y - A y) + t / T * (HY x y - (A y + T * B y)) + φ t y =
          (1 - t / T) * HX x y + t / T * HY x y + Φ t y) ∧
        (letI : MeasurableSpace V := borel V
         ∀ (u : V → ℝ) (c : ℝ), Measurable u → (∀ x, -c ≤ u x) →
          nativeDiscPointChartTrace E φ u →
          Measurable (u - A) ∧ (∀ x, -(c + L) ≤ (u - A) x) ∧
            nativeDiscPointChartTrace E Φ (u - A))) ∧
      let R := nativeDiscPointObservedDensity (F := E) T HX HY Φ
      let D := R t₀
      (∀ t ∈ Ioo 0 T, R t = D) ∧ nativeDiscPointLeviFlow (F := E) T HX HY Φ D ∧
      nativeDiscPointCanonicalField p₀ e E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      (∀ x, 0 < D x) ∧ (∀ D', nativeDiscPointLeviFlow (F := E) T HX HY Φ D' → D' = D) ∧
      nativeDiscPointScalar T AV χV Φ D ∧
      ∃ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (fV νV : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
        (∀ t ∈ Ioo 0 T, ⇑(fV t) = Φ t) ∧ nativeDiscPointPath T AV χV h fV νV ∧
        (∀ t ∈ Ioo 0 T, ∀ y, νV t y = 2 * Real.log
          (((n + 2).factorial : ℝ) * chartDensity (h t) y y / D y)) ∧
        (∀ h' ν', nativeDiscPointPath T AV χV h' fV ν' →
          ∀ t ∈ Ioo 0 T, h' t = h t ∧ ν' t = νV t) ∧
        ∃ g, nativeDiscPointTransport iV h g ∧
        (∀ g', nativeDiscPointTransport iV h g' → g' = g) ∧
      let L := fun x => |(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x : E →L[ℝ] E).det|
      (∀ x, 0 < L x) ∧ (∀ t x, chartDensity (g t) x x =
        L x * chartDensity (h t) (iV x) (iV x)) ∧
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let A₀ := DifferentialForm.pullback iV hR AV
      let χ₀ := DifferentialForm.pullback iV hR χV
      let f₀ := fun t => (⟨(fV t) ∘ iV, (fV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      let ν₀ := fun t => (⟨(νV t) ∘ iV, (νV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T A₀ χ₀ g f₀ ν₀ ∧
      let X₀ := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
      let evX := fun g : Spec (CommRingCat.of ℂ) ⟶ X => nativeDiscPointEvaluation g
      let F₀ := fun p g => P p fun l => nativeDiscPatchEval 𝒢 i X₀ evX (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) g
      let F₁ := fun p g => P₁ p fun l => nativeDiscPatchEval 𝒞 (π ≫ i') X₀ evX (v' (o p))
        (Away.isLocalizationElem (hv' (o p)) (hv' l)) g
      (nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV AV F₀ ∧
      nativeDiscPointBC (π ≫ s') (fun y => (pts y).val ≫ p₀) rV (AV + T • χV) F₁ ∧
      nativeDiscPointEquivalent Ω A₀ B₀ ∧
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ ∧
      nativeDiscPointHermitian p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointFieldFrame p₀ E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV D ∧
      nativeDiscPointCoframe p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointGenerators p₀ E (fun y => (pts y).val) z₀ α Ω rV iV χV D ∧
      nativeDiscPointWedge p₀ E m ε z₀ α Ω iV χV D ∧
      nativeDiscPointPluri p₀ E m ε z₀ α Ω iV χV D ∧
      (∀ x, L x = ‖(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) iV x : E →L[ℂ] E).det‖ ^ 2) ∧
      nativeDiscPointStatic p₀ E m ε z₀ α Ω χ₀ (fun x => L x * D (iV x)) ∧
      (
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ (u : V → ℝ) (K₀ : ℝ), Measurable u → (∀ x, -K₀ ≤ u x) →
      nativeDiscPointChartTrace E Φ u →
      let ξ := riemannianVolumeMeasure 𝓘(ℝ, E) V (h t₀)
      Measure.IsOpenPosMeasure ξ ∧ IsLocallyFiniteMeasure ξ ∧
      (∀ q : SmoothRiemannianMetric 𝓘(ℝ, E) V,
        nativeDiscPointLocalTrace (riemannianVolumeMeasure 𝓘(ℝ, E) V q) Φ u K₀) ∧
      ∃ μ : Measure V, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      ξ ≪ μ ∧ μ ≪ ξ ∧ nativeDiscPointInitial μ Φ u K₀ ∧
      let m₀ := μ.comap iV
      Measure.IsOpenPosMeasure m₀ ∧ m₀.map iV = μ.restrict (Set.range iV) ∧
      (∀ t, eLpNorm ((fun y => fV t y - u y) ∘ iV) 1 m₀ ≤
        eLpNorm (fun y => fV t y - u y) 1 μ) ∧
      nativeDiscPointInitial m₀ (fun t x => fV t (iV x)) (u ∘ iV) K₀ ∧
      ((∀ l, -1 < α l) →
      nativeDiscPointBirational π →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) ∧
      nativeDiscPointBirational p' ∧
      ∀ _ : (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
          (∃ Q, nativeDiscHeatEvolution A T Q) ∧
          ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
            (∀ Q, nativeDiscHeatEvolution A T Q →
              (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
              ∀ a ∈ Ioo 0 T, ∀ y,
                nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
            let : LocallyCompactSpace Z₁ :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
            let G := fun s y z =>
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                (nativeRowMeasure (ν s) (l s z))
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G)))

/-- Apply the supplied path in its original references on the same carrier. -/
theorem native_disc_iso_marking_pointkltpath :
    nativeDiscIsoMarkingPointkltpathContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointkltbc 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
    M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, H⟩ :=
    hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
  refine ⟨hs, hx₀, hm, hr, hp, gm, gx, hn, hnx, ?_⟩
  as_aux_lemma =>
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, loc, lN, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, loc, lN, ?_⟩
    intro _ b' b pts m ε δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar
    obtain ⟨hM, hX, hreg, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨hM, hX, hreg, CY, hy, k, ?_⟩
    intro c hnorm aX PX aY PY hx hy' a P o P₁
    obtain ⟨hc, hW, H⟩ := H hnorm aX PX aY PY hx hy'
    refine ⟨hc, hW, ?_⟩
    intro Z D ψ ρ
    obtain ⟨hP, hP₁, H⟩ := H
    refine ⟨hP, hP₁, ?_⟩
    intro H₀ H₁
    obtain ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := H
    refine ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
    intro B₀ B₁ resLift
    obtain ⟨hrank, step⟩ := step
    refine ⟨hrank, ?_⟩
    intro resUnit
    obtain ⟨h, hh, huni, step⟩ := step
    refine ⟨h, hh, huni, ?_⟩
    obtain ⟨hdim, hreg, e, he, hu', hb₀, H⟩ := step
    refine ⟨hdim, hreg, e, he, hu', hb₀, ?_⟩
    intro pC
    obtain ⟨hpc, hcon, hq, H⟩ := H
    refine ⟨hpc, hcon, hq, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, H⟩ := H
    refine ⟨hi, hpj, ht, hc, hs₂, hsec, hdense, hcon, iV, hiV, huniq, hreach, hfor, htest, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, hA', hB', H⟩ := H
      refine ⟨AV, BV, hA, hB, hA', hB', ?_⟩
      intro T t₀ ht χV
      obtain ⟨hχ, H⟩ := H T t₀ ht
      refine ⟨hχ, ?_⟩
      intro φ A B L hp₁ Φ
      obtain ⟨hsum, ht₀, hΦ, hbound, hpos, hdens⟩ :=
        native_disc_marking_pointkltpath d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY
          φ A B L (ht.1.trans ht.2) hp₁
      exact ⟨⟨hsum, ht₀⟩, H Φ hΦ hbound hpos hdens⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointkltpath))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end
