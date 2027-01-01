/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import LinearUse06
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarkedcurve
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpullratio
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmix
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmixform
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointshort
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstop

/-! # Compact curve marking and the terminal coefficient rate -/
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

/-- Compact curve marking and the terminal coefficient rate. -/
def nativeDiscIsoMarkingPointmarkedcurveContract : Prop :=
  (∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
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
      ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y,
    T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    ∀ [ConnectedSpace Xc],
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      (∀ l, -1 < α l) → nativeDiscPointBirational π →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y,
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointCompatible d i E rV ∧
        nativeDiscPointStalkJets (π ≫ s') E rV ∧
        ∃ _ : SigmaCompactSpace V, ∃ _ : T2Space V, ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        nativeDiscPointForward E iV ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      ∀ (φ : ℝ → V → ℝ) (Aₓ Bₓ : (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ),
      nativeDiscPointKltFrame d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY φ Aₓ Bₓ →
      ∀ u : V → ℝ, nativeDiscPointKltInitial E φ u →
      ∃ h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V,
        (∃ _ : ConnectedSpace Ω, ∃ g, nativeDiscPointTransport iV h g ∧
          nativeDiscPointProperCompact g T ∧ nativeDiscPointProperMove iV g h T) ∧
        (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
          (h t).inner x v w = localDdc (fun y =>
            (1 - t / T) * (HX x y - Aₓ (rV y)) +
              t / T * (HY x y - (Aₓ (rV y) + T * Bₓ (rV y))) + φ t y) x v (J x w)) ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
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
            (∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscPointProbability (ν s) q₀ j T (Q s) (l s) ∧
              nativeDiscPointDualGap (ν s) (l s)) ∧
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
              nativeDiscPointFull π rV Z₁ Q h₀' T G ∧
              let X₁ := UniformSpace.Completion Z₁
              ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
              ∃ e₁ : X₁ ≃ₜ N, (∀ x : Z₁, e₁ x = Q x) ∧
                (∀ u : X₁ → N, Continuous u → (∀ x : Z₁, u x = Q x) → u = e₁) ∧
                nativeDiscPointJoint h T (fun x : V => πC x.val) e₁ G) ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ n t : ℕ,
    let ℬ := gradeℂ n
    let 𝒞 := gradeℂ t
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let v₁ : Fin (t + 1) → MvPolynomial (Fin (t + 1)) ℂ := MvPolynomial.X
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let h₁ : ∀ i, v₁ i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X')
      (j : X ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Sℂ), i' ≫ baseℂ t = s' → j ≫ baseℂ n = π ≫ s' →
      Order.krullDim X = 1 → (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      nativeDiscPointBirational π → (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      IsIso π ∧
      let Y := ptsℂ (π ≫ s')
      let N := ptsℂ s'
      letI := τ (π ≫ s')
      letI := τ s'
      let m := fun y : Y => y.val (IsLocalRing.closedPoint ℂ)
      let ε := fun y : Y => nativeDiscPointEvaluation y.val
      let q := fun y : Y => (⟨y.val ≫ π, by rw [Category.assoc]; exact y.property⟩ : N)
      ∃ _ : CompactSpace Y, ∃ _ : T2Space Y, T2Space N ∧ CompactSpace N ∧
      ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
      ∀ [ConnectedSpace Y] (F : Type uChart) [NormedAddCommGroup F] [NormedSpace ℂ F]
        [FiniteDimensional ℂ F], Module.finrank ℂ F = 1 →
        ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y,
        nativeDiscPointCompatible n j F (fun y : Y => y.val) ∧
        ∀ (aX : (Sℂ ⟶ X) → Fin (n + 1)) (PX : ∀ g, ({l // l ≠ aX g} → ℂ) → ℝ)
          (aY : (Sℂ ⟶ X') → Fin (t + 1)) (PY : ∀ g, ({l // l ≠ aY g} → ℂ) → ℝ),
        nativeDiscPointAtlas ℬ (π ≫ s') j w hw aX PX →
        nativeDiscPointAtlas 𝒞 s' i' v₁ h₁ aY PY →
        let VX := nativeDiscPointCurveForms (F := F) n j m ε
          (fun x => aX x.val) (fun x => PX x.val)
        let VY := nativeDiscPointCurveForms (F := F) t (π ≫ i') m ε
          (fun x => aY (x.val ≫ π)) (fun x => PY (x.val ≫ π))
        ∃ B₀ B₁ : Form F Y 2, VX B₀ ∧ VY B₁ ∧
          (∀ B, VX B → B = B₀) ∧ (∀ B, VY B → B = B₁) ∧
        let H := fun (x y : Y) => PX x.val fun l =>
          nativeDiscPatchEval ℬ j m ε (w (aX x.val))
            (Away.isLocalizationElem (hw (aX x.val)) (hw l)) y
        let K := fun (x y : Y) => PY (x.val ≫ π) fun l =>
          nativeDiscPatchEval 𝒞 (π ≫ i') m ε (v₁ (aY (x.val ≫ π)))
            (Away.isLocalizationElem (h₁ (aY (x.val ≫ π))) (h₁ l)) y
        ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
          let χ := T⁻¹ • (B₁ - B₀)
          ∀ (Φ : ℝ → Y → ℝ) (ρ : Y → ℝ), nativeDiscPointCurveScalar T H K χ Φ ρ →
          ∃ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
          (∀ t ∈ Ioo 0 T, ⇑(φ t) = Φ t) ∧
          (∀ t ∈ Ioo 0 T, ∀ x : Y, ∀ v w : TangentSpace 𝓘(ℝ, F) x,
            (g t).inner x v w = localDdc (fun y =>
              (1 - t / T) * H x y + t / T * K x y + Φ t y) x v (J x w)) ∧
          let D := RealTimeInterval.openInterval 0 T t₀ ht
          let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
          IsSolutionOn S ∧
          letI : MeasurableSpace Y := borel Y
          letI : BorelSpace Y := ⟨rfl⟩
          let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
          ∃ h, nativeDiscPointLimit g h T ∧
          ∃ P, nativeDiscPointHeat S T P ∧
          ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
            let ν := fun s y => nativeRowMeasure (μ s) (k s y)
            (∀ R, nativeDiscHeatEvolution S T R → ∀ s ∈ Ioo 0 T,
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscPointProbability (μ s) q id T (R s) (k s) ∧
              nativeDiscPointDualGap (μ s) (k s)) ∧
            let G := fun s y z =>
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscCompletedGap (ν s y) (ν s z)
            let : PseudoMetricSpace Y := h.toPseudoMetricSpace
            nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
            nativeDiscPointRetained (fun y => π (m y)) q h T G ∧
            let X₁ := UniformSpace.Completion Y
            ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
              nativeDiscPointRate g T (fun x : Y => (x : X₁)) ∧
              ∃ e₁ : X₁ ≃ₜ N, (∀ x : Y, e₁ x = q x) ∧
                (∀ u : X₁ → N, Continuous u → (∀ x : Y, u x = q x) → u = e₁) ∧
                nativeDiscPointJoint g T q e₁ G

/-- Keep the higher-dimensional marked theorem and use compactness on the
original curve with the same heat rows at each positive proper clock. -/
theorem native_disc_iso_marking_pointmarkedcurve :
    nativeDiscIsoMarkingPointmarkedcurveContract := by
  obtain ⟨hfull, hcurve⟩ := native_disc_iso_marking_pointmarked
  refine ⟨hfull, ?_⟩
  intro τ hτ hL n t ℬ 𝒞 w v₁ hw h₁ X X' _ _ π j _ i' _ s' hi hj hd hn hπ hn'
  obtain ⟨hiπ, H⟩ := hcurve τ hτ hL n t π j i' s' hi hj hd hn hπ hn'
  refine ⟨hiπ, ?_⟩
  intro Y N
  let := τ (π ≫ s')
  let := τ s'
  intro m ε q
  obtain ⟨cy, ty, tn, cn, e, he, H⟩ := H
  refine ⟨cy, ty, tn, cn, e, he, ?_⟩
  intro _ F _ _ _ hF
  obtain ⟨cY, hm, hch, H⟩ := H F hF
  refine ⟨cY, hm, hch, ?_⟩
  intro aX PX aY PY hx hy VX VY
  obtain ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, hflow⟩ := H aX PX aY PY hx hy
  refine ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, ?_⟩
  as_aux_lemma =>
    intro H₀ H₁ T t₀ ht χ Φ ρ hs
    obtain ⟨g, φ, hf, hg, hsol, H⟩ :=
      hflow T t₀ ht Φ ρ hs
    refine ⟨g, φ, hf, hg, ?_⟩
    intro D S
    refine ⟨hsol, ?_⟩
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    intro μ
    obtain ⟨h, h₀', P, hp, k, hk, hprob, hlim⟩ := H
    refine ⟨h, h₀', P, hp, k, hk, ?_⟩
    intro ν
    refine ⟨hprob, ?_⟩
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    obtain ⟨hc, hn, hr, hjoint⟩ :=
      native_disc_marking_pointmarkedcurve g h T (ht.1.trans ht.2) h₀'
    exact ⟨hlim.1, hlim.2, hc, hn, hr, hjoint q _ hlim.1⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmarkedcurve))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Projective ratios through the original source embedding -/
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

/-- Projective ratios through the original source embedding. -/
def nativeDiscIsoMarkingPointpullratioContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} [IsIntegral X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β), ContinuousAt m x →
      nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε x b →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
        (ℬ : ℕ → τ) [GradedRing ℬ] {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj ℬ)
        {γ : Type*} [Fintype γ] [DecidableEq γ] (w : γ → B) (hw : ∀ l, w l ∈ ℬ 1)
        (a : γ), (p ≫ π ≫ i') (m x) ∈ Proj.basicOpen ℬ (w a) →
        let ρ := fun y (l : {l : γ // l ≠ a}) => nativeDiscPatchEval ℬ (p ≫ π ≫ i') m ε
          (w a) (Away.isLocalizationElem (hw a) (hw l)) y
        nativeDiscPointRatioGerm ψ ρ x

/-- Use the actual degree-zero fractions of the target embedding as
regular sections on the source. The tuple excludes the constant slot. -/
theorem native_disc_iso_marking_pointpullratio :
    nativeDiscIsoMarkingPointpullratioContract := by
  classical
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ p i _ β _ _ v hv ha E _ _ m ε _ x b hm hpatch ψ
    τ B _ _ _ ℬ _ X' π i' γ _ _ w hw a h ρ
  let U := Proj.basicOpen ℬ (w a)
  let k := π ≫ i'
  let s := fun l : {l : γ // l ≠ a} =>
    k.app U (Proj.awayToSection ℬ (w a) (Away.isLocalizationElem (hw a) (hw l)))
  have hx : p (m x) ∈ k ⁻¹ᵁ U := h
  obtain ⟨G, hg, he⟩ := native_disc_marking_pointpullratio 𝒜 p i v hv ha m ε x b hm
    hpatch (k ⁻¹ᵁ U) hx s
  refine ⟨G, hg, ?_⟩
  have ho : ∀ᶠ y in 𝓝 x, (p ≫ k) (m y) ∈ U :=
    ((p ≫ k).continuous.continuousAt.comp hm).eventually (U.isOpen.eventually_mem h)
  filter_upwards [he, ho] with y hy h₁
  refine hy.trans (funext fun l => ?_)
  have h₂ : p (m y) ∈ k ⁻¹ᵁ U := h₁
  have h₃ : (p ≫ π ≫ i') (m y) ∈ Proj.basicOpen ℬ (w a) := h₁
  simp only [ρ, nativeDiscPatchEval, dite_eq_left h₂, dite_eq_left h₃]
  rfl

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointpullratio))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # The proper background on the actual source chart -/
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

/-- The proper background on the actual source chart. -/
def nativeDiscIsoMarkingPointmixContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} [IsIntegral X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β), ContinuousAt m x →
      (∀ᶠ z in 𝓝 x, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε z b) →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
        (ℬ : ℕ → τ) [GradedRing ℬ] {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj ℬ)
        {γ : Type*} [Fintype γ] [DecidableEq γ] (w : γ → B) (hw : ∀ l, w l ∈ ℬ 1)
        (a : γ), (p ≫ π ≫ i') (m x) ∈ Proj.basicOpen ℬ (w a) →
        let ρ := fun y (l : {l : γ // l ≠ a}) => nativeDiscPatchEval ℬ (p ≫ π ≫ i') m ε
          (w a) (Away.isLocalizationElem (hw a) (hw l)) y
        ∀ (P : ({l : β // l ≠ b} → ℂ) → ℝ) (Q : ({l : γ // l ≠ a} → ℂ) → ℝ),
          (∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 P (ψ z) ∧
            (∀ v, v ≠ 0 → 0 < nativeDiscLevi P (ψ z) v) ∧
            ContDiffAt ℝ 2 Q (ρ z) ∧ ∀ v, 0 ≤ nativeDiscLevi Q (ρ z) v) →
          ∀ (T s : ℝ), s ∈ Ioo 0 T → nativeDiscPointMixedChart ψ ρ P Q x (s / T)

/-- At the proper clock the source coefficient is strictly positive.
Use the actual regular patch on a neighborhood of the center. -/
theorem native_disc_iso_marking_pointmix :
    nativeDiscIsoMarkingPointmixContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ p i _ β _ _ v hv ha E _ _ m ε _ x b hm hpatch ψ
    τ B _ _ _ ℬ _ X' π i' γ _ _ w hw a h ρ P Q hp T s hs
  have hr := (native_disc_iso_marking_pointpullratio.{0, 0, _, _, _, _, _}).2
    𝒜 p i v hv ha m ε x b hm hpatch.self_of_nhds ℬ π i' w hw a h
  refine native_disc_marking_pointmix ψ ρ P Q x hr ?_ (s / T)
    ⟨div_pos hs.1 (hs.1.trans hs.2), (div_lt_one (hs.1.trans hs.2)).mpr hs.2⟩
  filter_upwards [hpatch, hp] with z hz hpot
  refine ⟨contDiffAt_pi.mpr fun l => ?_, hpot⟩
  exact (hz.2.2 l.val).of_le (by simp)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmix))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Proper backgrounds and all open restrictions -/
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

/-- Proper backgrounds and all open restrictions. -/
def nativeDiscIsoMarkingPointmixformContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
      (𝒞 : ℕ → κ) [GradedRing 𝒞] {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
      {γ : Type*} [Fintype γ] [DecidableEq γ] (v' : γ → A') (hv' : ∀ l, v' l ∈ 𝒞 1)
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (c : Y → OpenPartialHomeomorph Y E)
      (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
      (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ),
      nativeDiscPointSections E m ε →
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
      let ψ := fun p z (l : {l : β // l ≠ a p}) =>
        nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v (a p))
          (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε a P →
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ →
      ∀ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      ∀ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U (fun p => P p ∘ ψ p) C₀ →
      nativeDiscPointBackground c U (fun p => P₁ p ∘ ρ p) C₁ →
      ∀ (T s : ℝ), s ∈ Ioo 0 T → nativeDiscPointBlend c U ψ P C₀ C₁ (s / T)

/-- Apply the projective ratio and Levi results in the actual charts, then
restrict the same closed forms to every nonempty open locus. -/
theorem native_disc_iso_marking_pointmixform :
    nativeDiscIsoMarkingPointmixformContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ p₀ i _ β _ _ v hv had κ A' _ _ _ 𝒞 _ X' π i'
    γ _ _ v' hv' E _ _ _ Y _ _ _ _ _ m ε _ c a P o P₁ hs hc₀ ψ ρ hP hP₁ U hU
    C₀ C₁ h₀ h₁ T s ht
  obtain ⟨V₀, ho₀, hv₀, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  obtain ⟨V₁, ho₁, hv₁, _⟩ :=
    native_disc_marking_pointambient 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ c hs hc₀ hP₁
  refine native_disc_marking_pointmixform c U ψ ρ P P₁ C₀ C₁ (s / T)
    (fun p => (hU p).1.mem_nhds (hU p).2.2) h₀ h₁ ?_
  intro p
  have h₀' := (ho₀ p).1.mem_nhds (ho₀ p).2.2
  have h₁' := (ho₁ p).1.mem_nhds (ho₁ p).2.2
  refine (native_disc_iso_marking_pointmix.{0, 0, _, _, _, _, _}).2
    𝒜 p₀ i v hv had (m ∘ (c p).symm) (fun y => ε ((c p).symm y)) (c p p) (a p)
    (hs.1.1.continuousAt.comp ((c p).continuousAt_symm ((ho₀ p).2.1 (ho₀ p).2.2))) ?_
    𝒞 π i' v' hv' (o p) (hv₁ p _ (ho₁ p).2.2).1 (P p) (P₁ p) ?_ T s ht
  · filter_upwards [h₀'] with z hz
    exact (native_disc_marking_pointpatch 𝒜 (p₀ ≫ i) v hv E m ε hs (c p) (hc₀ p).1
      z ((ho₀ p).2.1 hz) (a p) (hv₀ p z hz).1).1
  filter_upwards [h₀', h₁'] with z hz hy
  refine ⟨(hv₀ p z hz).2.1.of_le (by simp), (hv₀ p z hz).2.2.1,
    (hv₁ p z hy).2.1.of_le (by simp), ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw, nativeDiscLevi]
  exact ((hv₁ p z hy).2.2.1 w hw).le

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmixform))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # The same projective scalar solution at an earlier horizon -/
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

/-- The same projective scalar solution at an earlier horizon. -/
def nativeDiscIsoMarkingPointshortContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {M X : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [IsIntegral X]
    (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
      (𝒞 : ℕ → κ) [GradedRing 𝒞] {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
      {γ : Type*} [Fintype γ] [DecidableEq γ] (v' : γ → A') (hv' : ∀ l, v' l ∈ 𝒞 1)
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (c : Y → OpenPartialHomeomorph Y E)
      (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
      (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ),
      nativeDiscPointSections E m ε →
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
      let ψ := fun p z (l : {l : β // l ≠ a p}) =>
        nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v (a p))
          (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε a P →
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ →
      ∀ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      ∀ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U (fun p => P p ∘ ψ p) C₀ →
      nativeDiscPointBackground c U (fun p => P₁ p ∘ ρ p) C₁ →
      ∀ (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
        (Ω : TopologicalSpace.Opens Y) (T : ℝ) (χ₀ A₀ : Form E Ω 2)
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
        nativeDiscPointSlice p₀ m ε n D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ →
        ∀ s ∈ Ioo 0 T, nativeDiscPointBlend c U ψ P C₀ C₁ (s / T) ∧
          nativeDiscPointSlice p₀ m ε n D₀ α Ω C₀ ((1 - s / T) • C₀ + (s / T) • C₁)
            s χ₀ A₀ g f₀ ν₀

/-- The proper reference forms come from the original projective maps.
The stopped path uses the original resolution, metric, potential and speed. -/
theorem native_disc_iso_marking_pointshort :
    nativeDiscIsoMarkingPointshortContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ _ _ p₀ i _ β _ _ v hv had κ A' _ _ _ 𝒞 _ X' π i'
    γ _ _ v' hv' E _ _ _ Y _ _ _ _ _ m ε _ c a P o P₁ hs hc₀ ψ ρ hP hP₁ U hU
    C₀ C₁ h₀ h₁ n δ _ D₀ α Ω T χ₀ A₀ g f₀ ν₀ h s ht
  exact ⟨(native_disc_iso_marking_pointmixform.{0, 0, _, _, _, _, _, _}).2
    𝒜 p₀ i v hv had 𝒞 π i' v' hv' m ε c a P o P₁ hs hc₀ hP hP₁ U hU C₀ C₁ h₀ h₁ T s ht,
    native_disc_marking_pointshort p₀ m ε n D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ h s ht⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointshort))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Proper completion with its unique source marking -/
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

/-- Proper completion with its unique source marking. -/
def nativeDiscIsoMarkingPointstopContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
    ∀ {Y : Type uResolution} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y],
      ∀ {X' : Scheme.{0}} [IsIntegral X'] (π : X ⟶ X')
        (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s'] [LocallyOfFiniteType s']
        [LocallyOfFiniteType (π ≫ s')] [IsSeparated (π ≫ s')],
      let b' := nativeDiscPointScalars s'
      let p' := p₀ ≫ π
      ∀ [IsProper (p' ≫ s')],
      letI := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
      let _b := π.appTop.hom.comp b'
      ∀ (pts : Y ≃ {f : Spec (CommRingCat.of ℂ) ⟶ M // f ≫ p' ≫ s' = 𝟙 _}),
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
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (c p p) (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε a P →
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ →
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∀ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      ∀ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ → nativeDiscPointBackground c U H₁ C₁ →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) →
      ∀ (T : ℝ) (χ₀ A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      nativeDiscPointSlice p₀ m ε (n + 2) D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ →
      nativeDiscJointMetric g T →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f₀ t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ConnectedSpace Y → (∀ l, -1 < α l) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Sℂ ⟶ X // f ≫ π ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀ π s']; exact (pts y).property⟩
      Continuous q → (∀ y, IsPreconnected {b | q b = y}) →
      ∀ [PreconnectedSpace Ω], ∀ s ∈ Ioo 0 T, nativeDiscPointStop (g s) (fun x => q x.val)

/-- The identity contraction keeps the original source and changes only
the reference endpoint. The terminal theorem supplies the marking, and the
solution beyond the stopping time identifies the metric. -/
theorem native_disc_iso_marking_pointstop :
    nativeDiscIsoMarkingPointstopContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' hnorm κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c a k P o P₁
    hc₀ hW Z D ψ ρ hP hP₁ H₀ H₁ U hU C₀ C₁ h₀ h₁ B₀ B₁ resLift hrank
    T χ₀ A₀ g f₀ ν₀ hslice hjoint μ hμ u K₀ hu₀ hlim hcy hα N _ _ tar q hcont hpre _ s ht
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  let := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hs : nativeDiscPointSections E m ε :=
    native_disc_marking_pointsections ℬ j w hw hbw E m ε fun p =>
      ⟨c p, k p, (hc₀ p).1, (hc₀ p).2, hW p⟩
  obtain ⟨⟨V, R, hV, hR, hc, hR'⟩, hshort⟩ :=
    (native_disc_iso_marking_pointshort.{0, 0, _, _, _, _, _, _, _}).2
      𝒜 p₀ i v hv had 𝒞 π i'₀ v' hv' m ε c a P o P₁ hs hc₀ hP hP₁ U hU C₀ C₁ h₀ h₁
      (n + 2) D₀ α Ω T χ₀ A₀ g f₀ ν₀ hslice s ht
  obtain ⟨hA, hend, hdet, hf, hd, hb, hg⟩ := hshort
  obtain ⟨V₀, ho₀, hv₀, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  choose V₂ hV₂ ho₂ hx₂ using fun p => mem_nhds_iff.mp (hW p).1
  let U' := fun p => V₀ p ∩ V₂ p ∩ V p
  have hu' (p) : IsOpen (U' p) ∧ U' p ⊆ (c p).target ∧ c p p ∈ U' p :=
    ⟨((ho₀ p).1.inter (ho₂ p)).inter (hV p).1, fun _ h => (ho₀ p).2.1 h.1.1,
      ⟨(ho₀ p).2.2, hx₂ p⟩, (hV p).2.2⟩
  let sX := π ≫ s'
  have : LocallyOfFiniteType (𝟙 X ≫ sX) := by rw [Category.id_comp]; infer_instance
  have : IsProper ((p₀ ≫ 𝟙 X) ≫ sX) := by
    rw [Category.comp_id, show p₀ ≫ sX = p' ≫ s' from (Category.assoc _ _ _).symm]
    infer_instance
  let pts' : Y ≃ {f : Sℂ ⟶ M // f ≫ (p₀ ≫ 𝟙 X) ≫ sX = 𝟙 _} :=
    pts.trans (Equiv.subtypeEquivRight fun f => by simp [p', sX])
  let C := (1 - s / T) • C₀ + (s / T) • C₁
  have hpot (p) (z) (h : z ∈ U' p) :
      (p₀ ≫ i) (m ((c p).symm z)) ∈ Proj.basicOpen 𝒜 (v (a p)) ∧
      ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (R p) (ψ p z) ∧
      ∀ v, 0 ≤ nativeDiscLevi (R p) (ψ p z) v := by
    refine ⟨(hv₀ p z h.1.1).1, (hv₀ p z h.1.1).2.1.of_le (by simp), (hR p z h.2).1, ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv, nativeDiscLevi]
    exact ((hR p z h.2).2 v hv).le
  obtain ⟨_, _, _, step⟩ := native_disc_iso_marking_pointdet 𝒜 ℬ v hv w hw had hbw
    p₀ i j bX hbX (𝟙 X) sX pts' α D₀ hD n hn' C₀ C hc.1 hR'.1 hnorm
    𝒜 v hv i c U' a k P a R (fun _ => Module.finBasis ℝ E) (fun _ => 1)
    (fun p => ⟨(hc₀ p).1, one_pos⟩) (fun p => ⟨(hc₀ p).2, hu' p⟩)
    (fun p z h => (hv₀ p z h.1.1).1) (fun p _ h => hV₂ p h.1.2) hW
    (by simp only [Category.id_comp]; exact hpot)
    (fun p => (hv₀ p _ (ho₀ p).2.2).2.2.1) hrank
  have hq : (fun y => tar.symm ⟨(pts' y).val ≫ p₀ ≫ 𝟙 X, by
      rw [Category.assoc]; exact (pts' y).property⟩) = q := by
    funext y
    apply congrArg tar.symm
    apply Subtype.ext
    exact congrArg ((pts' y).val ≫ ·) (Category.comp_id p₀)
  have H := @step s (s / 2) ⟨half_pos ht.1, half_lt_self ht.1⟩ χ₀ A₀ g f₀ ν₀ hA hend hdet
    μ hμ u K₀ hu₀ hlim hf hd hb hg
    (by
      simp only [Category.id_comp]
      exact fun hn p z hz => ⟨hc.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩,
        hR'.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩⟩)
    hcy hα inferInstance had ⟨⊤, ⟨⟨Classical.arbitrary X, by simp⟩⟩, by infer_instance⟩
    (by simp only [Category.id_comp]; exact fun p => (hR p _ (hV p).2.2).2)
    N _ _ tar (by rw [hq]; exact hcont)
  obtain ⟨_, _, H⟩ := H.2.2.2
  obtain ⟨_, _, H⟩ := H.2.2.2.2
  obtain ⟨_, H⟩ := H.2.2.2
  obtain ⟨_, _, H⟩ := H.2.2.2
  obtain ⟨_, H⟩ := H.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, -, _, H⟩ := H.2.2.2.2
  obtain ⟨_, H⟩ := H.2.2.2
  obtain ⟨_, -, W, hne, hmem, _, H⟩ := H.2.2
  have onto : Function.Surjective (Subtype.val : W → Ω) :=
    fun x => ⟨⟨x, (hmem x).2 ⟨⊤, by simp, by infer_instance⟩⟩, rfl⟩
  obtain ⟨_, _, _, _, hiso⟩ := H.2.2.1 (g s)
  obtain ⟨k', _, H⟩ := H.2.2.2.2.2
  have htend : nativeDiscPointMetricLimit g s W k' := H.2.2.2.2.1
  obtain ⟨hΩ, hW', H⟩ := H.2.2.2.2.2.2.2
  obtain ⟨_, -, _, _, _, hmark⟩ := (@H hΩ hW').2.2
  have hq' (y) := congrFun hq y
  obtain ⟨e, he, _⟩ := hmark (by simpa only [hq'] using hpre)
  obtain ⟨j₀, hj, _⟩ := @hiso hΩ hW'
  have core := @native_disc_marking_pointstop _ _ _ _ _ _ _ _ _ _ _ g T s hjoint ht
  exact (@core W hW' k' N _ _ (fun x => q x.val) onto htend
    ⟨j₀, hj⟩ ⟨e, fun x => (he x).trans (hq' _)⟩).2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointstop))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end
