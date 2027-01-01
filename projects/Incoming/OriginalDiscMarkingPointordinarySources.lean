/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointordinary
import OriginalDiscMarkingPointgradingSources

/-! # Ordinary complex carriers and the actual regular subspace -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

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

/-- Ordinary complex carriers and the actual regular subspace. -/
def nativeDiscIsoMarkingPointordinaryContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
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
    ∃ _ : IsLocallyNoetherian M,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∀ [T2Space Y] [CompactSpace Y] [T2Space Xc] [ConnectedSpace Xc] [T2Space N],
      let b' := nativeDiscPointScalars s'
      let b := π.appTop.hom.comp b'
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y],
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (c : Y → OpenPartialHomeomorph Y E)
        (k : Y → Fin l) (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      let a := fun y => aX ((pts y).val ≫ p₀)
      let P := fun y => PX ((pts y).val ≫ p₀)
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (c p p) (k p)) →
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
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) →
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      (∀ p : Y, ∃ (t : Fin (n + 2) → M.presheaf.stalk (m p)) (k : δ → Fin (n + 2)),
        IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range t) ∧
        Set.InjOn k {i | z₀ i ⤳ m p} ∧
        (∀ i, ∀ hi : z₀ i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
          (IsLocalRing.maximalIdeal (M.presheaf.stalk (z₀ i))) = Ideal.span {t (k i)})) →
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
      ∀ [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V],
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointImmersion 𝒢 i v hv E z ev →
        nativeDiscPointProjections β E V ∧
        SecondCountableTopology V ∧
        ∃ _ : SigmaCompactSpace V,
        ∃ _ : T2Space V,
        nativeDiscPointSections E z ev ∧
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
      let R := nativeDiscPointObservedDensity (F := E) T HX HY Φ
      nativeDiscPointDensityTests p₀ e E (fun y => (pts y).val) z₀ α (π ≫ s') rV χV T R →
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
      ∀ (ξ : Measure V) [Measure.IsOpenPosMeasure ξ] [IsLocallyFiniteMeasure ξ]
        (u : V → ℝ) (K₀ : ℝ), nativeDiscPointLocalTrace ξ Φ u K₀ →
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

/-- Use the same ordinary-point family throughout, with the induced regular subspace. -/
theorem native_disc_iso_marking_pointordinary :
    nativeDiscIsoMarkingPointordinaryContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointgrading 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ hτ d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv' M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs, hx, hm, hr, hp, gm, gx, hn, H⟩ := hfull d r t p₀ π i j i'₀ s' hi' hi hj
  refine ⟨hs, hx, hm, hr, hp, gm, gx, hn, ?_⟩
  as_aux_lemma =>
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    intro _ _ _ _ _ b' b pts m ε δ _ α D₀ Ω hD E _ _ _ _ _ _ n hn' hnorm
      c k aX PX aY PY hx hy a P o P₁ hc hW Z D ψ ρ
    obtain ⟨hP, hP₁, H⟩ := H pts α D₀ hD n hn' hnorm c k aX PX aY PY hx hy hc hW
    refine ⟨hP, hP₁, ?_⟩
    intro H₀ H₁
    obtain ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := H
    refine ⟨U, hu, C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
    intro B₀ B₁ resLift hrank resUnit
    obtain ⟨h, hh, huni, step⟩ := step hrank
    refine ⟨h, hh, huni, ?_⟩
    intro z₀ hz₀ hd₀ hpar
    obtain ⟨hdim, hreg, e, he, hu', hb₀, H⟩ := step z₀ hz₀ hd₀ hpar
    refine ⟨hdim, hreg, e, he, hu', hb₀, ?_⟩
    intro pC
    have hpc : nativeDiscPointConnectedMap pC :=
      (native_disc_marking_pointordinary τ hτ r d j i (p' ≫ s') (π ≫ s') p₀
        (Category.assoc p₀ π s').symm hj hi hb₀ hnorm).1
    obtain ⟨hcon, hq, H⟩ := H hpc
    refine ⟨hpc, hcon, hq, ?_⟩
    as_aux_lemma =>
      intro V _ _ rV z ev hrv him
      have hinj : Function.Injective rV :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      have hcov : ∀ f : Sℂ ⟶ X, f ≫ π ≫ s' = 𝟙 _ →
          IsRegularLocalRing (X.presheaf.stalk (f (IsLocalRing.closedPoint ℂ))) →
          ∃ y, rV y = f := fun f hf hreg => ⟨⟨⟨f, hf⟩, hreg⟩, rfl⟩
      obtain ⟨hp, hc', hσ, ht₂, hs, hd, hy', iV, hiV, hui, hreach, hfor, htest, H⟩ :=
        H rV hinj hrv hcov him
      refine ⟨hp, hc', hσ, ht₂, hs, hd, hy', iV, hiV, hui, hreach, hfor, htest, ?_⟩
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, ha, hb, H⟩ := H
      refine ⟨AV, BV, hA, hB, ha, hb, ?_⟩
      intro T t₀ ht χV
      obtain ⟨hend, H⟩ := H T t₀ ht
      refine ⟨hend, ?_⟩
      intro Φ hΦ hbd hpos R htests D'
      obtain ⟨hfixed, hflow, hfield, hpos', hdu, hsc, gV, fV, νV, hf, hp, hv, huniqV,
        g, htrans, huniq, H⟩ := H Φ hΦ hbd hpos htests
      refine ⟨hfixed, hflow, hfield, hpos', hdu, hsc, gV, fV, νV, hf, hp, hv, huniqV,
        g, htrans, huniq, ?_⟩
      intro L
      obtain ⟨hl, he', H⟩ := H
      refine ⟨hl, he', ?_⟩
      intro hR A₀ χ₀ f₀ ν₀
      obtain ⟨hV, hg, hpath, H⟩ := H
      refine ⟨hV, hg, hpath, ?_⟩
      intro X₀ evX F₀ F₁
      refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, ?_⟩
      have J := H.2.2.2.2
      refine ⟨J.1, J.2.1, J.2.2.1, J.2.2.2.1, J.2.2.2.2.1, ?_⟩
      have L₁ := J.2.2.2.2.2
      refine ⟨L₁.1, L₁.2.1, L₁.2.2.1, L₁.2.2.2.1, ?_⟩
      have H := L₁.2.2.2.2
      let : MeasurableSpace V := borel V
      have : BorelSpace V := ⟨rfl⟩
      intro ξ _ _ u K₀ ht'
      obtain ⟨μ, hfin, hopen, ha', hb', hinit, H⟩ := H ξ u K₀ ht'
      refine ⟨μ, hfin, hopen, ha', hb', hinit, ?_⟩
      intro m₀
      obtain ⟨hvol, hmap, hlp, hup, H⟩ := H
      refine ⟨hvol, hmap, hlp, hup, ?_⟩
      intro hk hbir
      obtain ⟨hiso, hb', H⟩ := H hk hbir
      refine ⟨hiso, hb', ?_⟩
      intro hnorm' tar q πC
      have hπ : nativeDiscPointConnectedMap πC :=
        (native_disc_marking_pointordinary τ hτ d t i i'₀ (π ≫ s') s' π
          rfl hi hi' hbir hnorm').1
      exact ⟨hπ, H tar hπ⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointordinary))

end DifferentialGeometry.PDE.RicciFlow
end
