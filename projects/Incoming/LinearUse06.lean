/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import LinearUse05
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltframe
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointzerodim
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdistortion
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdistmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarked

/-! # One local frame for the original scalar equation -/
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

/-- One local frame for the original scalar equation. -/
def nativeDiscIsoMarkingPointkltframeContract : Prop :=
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
              nativeDiscPointFull π rV Z₁ Q h₀' T G) ∧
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
            nativeDiscPointRetained (fun y => π (m y)) q h T G

/-- Use the original resolution to recover the source height. The scalar
law requires one realized coefficient and no testing on the target. -/
theorem native_disc_iso_marking_pointkltframe :
    nativeDiscIsoMarkingPointkltframeContract := by
  obtain ⟨hfull, hcurve⟩ := native_disc_iso_marking_pointdualgap
  refine ⟨?_, hcurve⟩
  · intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
      M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
    obtain ⟨hn, hnx, H⟩ := hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
    refine ⟨hn, hnx, ?_⟩
    as_aux_lemma =>
      intro Y Xc N
      let := τ (p' ≫ s')
      let := τ (π ≫ s')
      let := τ s'
      obtain ⟨cY, tY, tX, cX, tN, cN, H⟩ := H
      refine ⟨cY, tY, tX, cX, tN, cN, ?_⟩
      intro _ pts m δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar hα hπ htar
      have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
      have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
      have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
      have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
      have hd' : Order.krullDim X = ↑(n + 2) := by simpa using hd
      have hdim := (native_disc_marking_pointstalks p₀ (p' ≫ s') (π ≫ s')
        (Category.assoc _ _ _).symm z₀ D₀ (n + 2) hd' hd₀ hD hpar).2.1
      have hdV : nativeDiscPointHeight (π ≫ s') (Module.finrank ℂ E) := hn'.symm ▸ hdim
      obtain ⟨CY, hy, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar hα hπ htar
      refine ⟨CY, hy, ?_⟩
      intro hnorm aX PX aY PY hx hy'
      obtain ⟨e, he, H⟩ := H hnorm aX PX aY PY hx hy'
      refine ⟨e, he, ?_⟩
      intro V
      obtain ⟨ho, cV, hmV, H⟩ := H
      refine ⟨ho, cV, hmV, ?_⟩
      intro rV z ev hr
      obtain ⟨hreg, hjet, hc, hs₂, hcon, iV, hiV, hfor, H⟩ := H
      refine ⟨hreg, hjet, hc, hs₂, hcon, iV, hiV, hfor, ?_⟩
      as_aux_lemma =>
        intro Wx Wy HX HY
        obtain ⟨AV, BV, hA, hB, H⟩ := H
        refine ⟨AV, BV, hA, hB, ?_⟩
        intro T t₀ ht χV φ Aₓ Bₓ hpr u hu
        have hf := (native_disc_marking_pointkltframe d i p₀ e E z₀ α (π ≫ s')
          rV χV T HX HY φ Aₓ Bₓ inferInstance hnorm hr (fun v => v.property)
          hdV hreg hjet).mp hpr
        exact H T t₀ ht φ Aₓ Bₓ hf u hu

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointkltframe))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # The singleton incoming case and its physical heat rows -/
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

/-- The singleton incoming case and its physical heat rows. -/
def nativeDiscIsoMarkingPointzerodimContract : Prop :=
  nativeDiscIsoMarkingPointkltframeContract.{uChart, uResolution} ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
  ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X')
    (s' : X' ⟶ Sℂ) [IsProper s'] [IsProper (π ≫ s')],
    Order.krullDim X = 0 → nativeDiscPointBirational π →
    IsIso π ∧ Order.krullDim X' = 0 ∧
    let Y := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (π ≫ s')
    letI := τ s'
    let q := fun x : Y => (⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩ : N)
    Nonempty Y ∧ Subsingleton Y ∧ Nonempty N ∧ Subsingleton N ∧
      nativeDiscPointZeroDim.{_, _, uChart} q

open private generic_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphField

/-- Specialization orders collapse on the source. Properness makes the
dense image surjective, so the nonempty isomorphism open covers the target. -/
theorem native_disc_iso_marking_pointzerodim :
    nativeDiscIsoMarkingPointzerodimContract := by
  refine ⟨native_disc_iso_marking_pointkltframe, ?_⟩
  intro τ X X' _ _ π s' _ _ hd hb
  have he (x : X) : x = genericPoint X := by
    have hx := Scheme.le_iff_specializes.mpr (genericPoint_specializes x)
    have h := Scheme.le_iff_specializes.mp
      (Order.krullDim_nonpos_iff_forall_isMax.mp hd.le x hx)
    exact (h.antisymm (genericPoint_specializes x)).eq
  have : Subsingleton X := ⟨fun x y => (he x).trans (he y).symm⟩
  obtain ⟨V, hV, hi⟩ :=
    ((native_disc_marking_pointbirational π).2.1 (IsSeparated.of_comp π s')).2.mp hb
  have : UniversallyClosed π := UniversallyClosed.of_comp_of_isSeparated π s'
  have hs : Function.Surjective π := fun x =>
    (genericPoint_specializes x).mem_closed π.isClosedMap.isClosed_range
      ⟨_, (generic_transport π V).1⟩
  have : Subsingleton X' := hs.subsingleton
  have hiπ : IsIso π := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
    intro y
    obtain ⟨v⟩ := hV
    exact ⟨V, (Subsingleton.elim v.val y) ▸ v.property, hi⟩
  have hsingle {Z : Scheme.{0}} [IsIntegral Z] [Subsingleton Z]
      (s : Z ⟶ Sℂ) [IsProper s] : Nonempty (ptsℂ s) ∧ Subsingleton (ptsℂ s) := by
    let e := pointEquivClosedPoint s
    have hclosed : IsClosed ({genericPoint Z} : Set Z) := by
      rw [eq_univ_of_forall fun z => Set.mem_singleton_iff.mpr (Subsingleton.elim z _)]
      exact isClosed_univ
    exact ⟨⟨e.symm ⟨_, hclosed⟩⟩, ⟨fun x y => e.injective
      (Subtype.ext (Subsingleton.elim _ _))⟩⟩
  obtain ⟨hy, hy'⟩ := hsingle (π ≫ s')
  obtain ⟨hn, hn'⟩ := hsingle s'
  refine ⟨hiπ, Order.krullDim_eq_zero, ?_⟩
  intro Y N q
  let : TopologicalSpace Y := τ (π ≫ s')
  let : TopologicalSpace N := τ s'
  exact ⟨hy, hy', hn, hn', native_disc_marking_pointzerodim q⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointzerodim))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Uniform distortion on the proper completions -/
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

/-- Uniform distortion on the proper completions. -/
def nativeDiscIsoMarkingPointdistortionContract : Prop :=
  nativeDiscIsoMarkingPointzerodimContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
      ∀ O : X.Opens, Nonempty O → IsIso (p₀ ∣_ O) →
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {δ : Type*} [Fintype δ] (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
      (D₀ : δ → M.Opens), nativeDiscLocalValues m ε →
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y l, r y l ≤ 1) →
      (∀ y l, ∃ (V : M.Opens) (s : Γ(M, V)) (u : Y → ℝ),
        m y ∈ V ∧ ContinuousAt u y ∧ 0 < u y ∧
        (∀ t ∈ V, t ∈ D₀ l ↔ t ∈ M.basicOpen s) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ V,
          r x l = u x * ‖ε x (M.presheaf.germ V (m x) hx s)‖ ^ 2) →
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) [SigmaCompactSpace Ω],
      ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y), CanonicalKahlerPotential.IsKahler h →
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y l)) →
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
      (∀ p, ∃ b : OpenPartialHomeomorph Y (Model (n + 2)),
        p ∈ b.source ∧ b p = 0 ∧
        ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ b b.source ∧
        ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ b.symm b.target ∧
        ∃ (J₀ : Finset δ) (k : δ → Fin (n + 2)),
          Set.InjOn k (J₀ : Set δ) ∧ nativeDiscAxisGerms r p b J₀ k) →
      ∀ b : ℂ →+* Γ(X, ⊤),
      (∀ y a, ε y (M.presheaf.germ (p₀ ⁻¹ᵁ ⊤) (m y) (by simp) (p₀.app ⊤ (b a))) = a) →
      (∀ l : β, let V := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v l)
        Nonempty V → IsNoetherianRing Γ(X, V) ∧ IsIntegrallyClosed Γ(X, V) ∧
        ∃ _ : Algebra ℂ Γ(X, V), (∀ a, algebraMap ℂ Γ(X, V) a =
          X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) ∧
          Algebra.trdeg ℂ Γ(X, V) ≤ ↑(n + 2)) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (χ : Form E Ω 2) (W₀ : Y → ℝ)
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      B₀ + T • χ = B₁ → Continuous W₀ → (∀ y, 0 < W₀ y) →
      let W := fun x : Ω => W₀ x * ∏ i, r x i ^ (α i)
      let L := fun x z => logDensityE (h.restrictOpen Ω) x z +
        Real.log (W ((extChartAt 𝓘(ℝ, E) x).symm z))
      (∀ (x : Ω) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = 2 * modelDdc (L x) (extChartAt 𝓘(ℝ, E) x x) u w) →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
        ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x /
          (W₀ x * ∏ i, r x i ^ (α i)))) →
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ)
        (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ 0 < Z₀ p) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (a p)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      (∀ p, ∀ z ∈ U p,
        (p₀ ≫ π ≫ i') (m ((c p).symm z)) ∈ Proj.basicOpen 𝒞 (v' (o p)) ∧
        ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (P₁ p) (ρ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P₁ p) (ρ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      (∀ p, ∀ z ∈ U p, ∃ (V : M.Opens) (hV : m ((c p).symm z) ∈ V)
        (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
        let t := fun y => (c p).symm y
        let ξ := fun y (hy : m (t y) ∈ V) l =>
          ε (t y) (M.presheaf.germ V (m (t y)) hy (u l))
        DifferentiableAt ℂ F (ξ z hV) ∧
          ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, F (ξ y hy) = y) →
      let S := fun p => (c p).subtypeRestr hn
      let R := fun p z =>
        let x := (c p).symm z
        let H := pullbackMetricCoefficients h (c p).symm z
        let D' := Matrix.of (fun i j => H (e p i) (e p j))
        Z₀ p * Real.sqrt D'.det * (W₀ x * ∏ i, r x i ^ (α i))
      (∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
        let L := fun y => 2 * Real.log (R p y)
        ContDiffAt ℝ 2 L z ∧
        (∀ w, nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (P₁ p ∘ ρ p) z w = B₁ x ![d w, J x (d w)]) ∧
        (∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi L z w)) →
      ∀ (hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒞 (p₀ ≫ π ≫ i') v' hv' (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (o p)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      IsSolutionOn flow ∧
      ∃ F : Y → γ → γ → ℂ,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, γ → γ → ℂ) ∞ F ∧
        (∀ y b, (F y b b ≠ 0 ↔ (p₀ ≫ π ≫ i') (m y) ∈ Proj.basicOpen 𝒞 (v' b)) ∧
          ∀ h : (p₀ ≫ π ≫ i') (m y) ∈ Proj.basicOpen 𝒞 (v' b), ∀ j,
            F y j b / F y b b =
              nativeDiscProjValue 𝒞 (p₀ ≫ π ≫ i') (m y) (ε y) (hv' b) h (hv' j)) ∧
      ∃ L : ℝ, 0 < L ∧
      (∀ t ∈ Ico t₀ T, ∀ x y : Ω,
        edist (F x.val) (F y.val) ≤ ENNReal.ofReal L * riemannianEDistOf (g t) x y) ∧
      (∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ Ω ∧ Dense V ∧ ∀ y ∈ V, PosAt C₁ y) ∧
      letI : MeasurableSpace Y := borel Y
      letI : BorelSpace Y := ⟨rfl⟩
      ∃ φ : Ω → ℝ, (∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x)) ∧
        Tendsto (fun t => (T - t) * ν t x) (𝓝[<] T) (𝓝 0)) ∧
      ∃ P : ℝ → ℝ → (Ω →ᵇ ℝ) → Ω →ᵇ ℝ,
        (∀ s ∈ Ioo 0 T, ∀ f : Ω →ᵇ ℝ,
          nativeContinuousHeat flow s T (fun t x => P s t f x) ∧ P s s f = f ∧
          ∀ V, nativeContinuousHeat flow s T V → V s = f →
            ∀ t ∈ Ico s T, ∀ x, P s t f x = V t x) ∧
        ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
          letI : Nonempty W := hW
          (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
          Dense (Set.range fun x : W => (x.val : Y)) ∧
          (∀ x ∈ W, Function.Injective (fderiv ℂ (ρ x) (c x x))) ∧
          (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
            ∀ᵐ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω g', y ∈ W) ∧
          (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
            letI : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
              (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
            let μ := riemannianVolumeMeasure 𝓘(ℝ, E) W (g'.restrictOpen W)
            let ν := riemannianVolumeMeasure 𝓘(ℝ, E) Ω g'
            (∀ x y : W, riemannianEDistOf (g'.restrictOpen W) x y = riemannianEDistOf g' x y) ∧
            MeasurePreserving (Subtype.val : W → Ω) μ ν ∧
            ∃ R : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ,
              (∀ k, (R k : W → ℝ) =ᵐ[μ] (fun x => k x.val) ∧
                (nativeRowMeasure μ (R k)).map Subtype.val = nativeRowMeasure ν k) ∧
              ∀ [PreconnectedSpace Ω] [PreconnectedSpace W],
                let : LocallyCompactSpace Ω :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : LocallyCompactSpace W :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace W := (g'.restrictOpen W).toPseudoMetricSpace
                let Z := UniformSpace.Completion W
                letI : MeasurableSpace Z := borel Z
                let : PseudoMetricSpace Ω := g'.toPseudoMetricSpace
                let C := UniformSpace.Completion Ω
                letI : MeasurableSpace C := borel C
                ∃ e : Z ≃ᵢ C, (∀ x : W, e (x : Z) = (x.val : C)) ∧
                  ∀ k : Lp ℝ 2 ν,
                    ((nativeRowMeasure μ (R k)).map (fun x : W => (x : Z))).map e =
                      (nativeRowMeasure ν k).map (fun x : Ω => (x : C))) ∧
          let ψ := φ ∘ (Subtype.val : W → Ω)
          ∃ (hT : SmoothRiemannianMetric 𝓘(ℝ, E) W) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ),
            CanonicalKahlerPotential.IsKahler hT ∧
            canonicalFundamentalForm hT =
              DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val B₁ +
                manifoldDdc J ψ hψ ∧
            nativeTerminalMetricLimit flow T W hT ∧
              PreconnectedSpace Ω ∧ PreconnectedSpace W ∧
              ∀ [PreconnectedSpace Ω] [PreconnectedSpace W],
              let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace W := hT.toPseudoMetricSpace
              let X := UniformSpace.Completion W
              let ι : W → X := fun x => x
              let G := Set.range ι
              let m := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g r)
              ∃ hX : CompactSpace X, let : CompactSpace X := hX
              ∃ mark : X → γ → γ → ℂ, LipschitzWith L.toNNReal mark ∧
              (∀ x : W, mark (ι x) = F x.val.val) ∧ Set.range mark = Set.range F ∧
              ((let : ConnectedSpace Y := hcon
               let : LocallyCompactSpace Y :=
                 Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
               let : PseudoMetricSpace Y := h.toPseudoMetricSpace
               let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
               let j := fun x : W => x.val.val
               let ρ := (riemannianVolumeMeasure 𝓘(ℝ, E) Y h).comap j
               (∀ y, nativeMarkedGraphCharts F y) ∧
               (∀ y, IsPreconnected {b | F b = y}) ∧
               (∀ y, nativeMetricAtlas hT j ρ {b | F b = y})) →
              ∃ e : X ≃ₜ Set.range F, (∀ x, (e x).val = mark x) ∧
              let : ConnectedSpace Ω :=
                { toNonempty := hn, toPreconnectedSpace := inferInstance }
              let : Nonempty X := Nonempty.map ι hW
              nativeDiscPointDistortion g T (fun x : Ω => e.symm ⟨F x.val, x.val, rfl⟩))

open private chart_sampling_data from OriginalChartErrorSources
open private atlas_averages from OriginalChartDistanceSources

/-- Use the same terminal metric for the marking and the regular nets.
The projection on the proper open is the given projective coordinate map. -/
theorem native_disc_iso_marking_pointdistortion :
    nativeDiscIsoMarkingPointdistortionContract := by
  refine ⟨native_disc_iso_marking_pointzerodim, ?_⟩
  intro σ A _ _ _ 𝒜 _ τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq hconn hα hi' had' hiso hR hpa' I flow
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hsol, F, hF, hratio, L', hL, hbound, hdense, φ, hφ, P₀, hp, hform⟩ :=
    native_disc_iso_marking_end 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  obtain ⟨W', hnW, hw', hd', hr', hfull, hrest, hT, hψ, hk, hi, hmT, hpc, hpw, hterm⟩ := hform
  refine ⟨hsol, F, hF, hratio, L', hL, hbound, hdense, φ, hφ, P₀, hp, W', hnW, hw',
    hd', hr', hfull, hrest, hT, hψ, hk, hi, hmT, hpc, hpw, ?_⟩
  intro pc pw lo pm Z' ι G vol
  obtain ⟨hcmp, ⟨mark, ⟨hl, htr, hrange⟩, _⟩, _, hdist, _⟩ := hterm
  let : CompactSpace (UniformSpace.Completion W') := hcmp
  refine ⟨hcmp, mark, hl, htr, hrange, ?_⟩
  intro hgeom
  have hmass :=
    native_disc_iso_marking_mass 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  let : SigmaCompactSpace W' := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W'.isOpen)
  let i₀ := fun x : W' => x.val.val
  let ν' := riemannianVolumeMeasure 𝓘(ℝ, E) W' hT
  let η := riemannianVolumeMeasure 𝓘(ℝ, E) Y h
  let ρ' := η.comap i₀
  obtain ⟨hj, hρ, hν, D', θ, b', hD', hθ, hb', hev, hball⟩ :=
    hmass.2 W' hT hnW hw' hmT
  let : IsFiniteMeasure ρ' := hρ
  let : IsFiniteMeasure ν' := hν
  have hsamp : Metric.ScalarMarking.Sampling i₀ F ν' mark L'.toNNReal b'
      (2 * Module.finrank ℝ E) := by
    let : ConnectedSpace Y := hconn
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
    obtain ⟨hgraph, hcon, hatlas⟩ := hgeom
    have hdata := chart_sampling_data i₀ F ν' ρ' mark L'.toNNReal D' θ hj.measurable
      hF.continuous hD' hθ hev hgraph hcon
      (fun z => atlas_averages hT i₀ ρ' _ hj.measurable (hatlas (mark z)) z)
    exact native_geometric_sampling i₀ F ν' mark L'.toNNReal hdata b' _ hb'
  obtain ⟨e', he', _⟩ :=
    native_disc_marking_iso i₀ F ν' mark L'.toNNReal b' _ hl htr hrange hball hsamp
  refine ⟨e', he', ?_⟩
  intro conn nx
  obtain ⟨J', _, hchar, _⟩ := native_disc_end_locus p₀ π hiso
  let V := p₀ ⁻¹ᵁ (π ⁻¹ᵁ J')
  have hV (x : Ω) : x ∈ W' ↔ m x.val ∈ V := (hw' x).trans (hchar _).symm
  obtain ⟨_, _, _, _, _, hcontrol, _⟩ :=
    native_disc_iso_end_nets 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  obtain ⟨_, _, _, _, _, _, hterm'⟩ := hcontrol t₀ ht
  obtain ⟨_, _, _, _, hrest'⟩ := (hterm' W' hT hmT).2 V hnW hV
  obtain ⟨_, _, _, ⟨hG, ⟨l', htr', _, he, hnet⟩, _⟩, _⟩ := hrest'
  let Q := fun x : Ω => (⟨F x.val, x.val, rfl⟩ : Set.range F)
  refine native_disc_marking_pointdistortion flow G (fun z => (l' z).val) T L' e' Q
    hG hnet ?_ ?_ ?_
  · intro z
    apply Subtype.ext
    exact (htr _).symm.trans ((congrArg mark (htr' z)).trans (he' z.val).symm)
  · filter_upwards [Ico_mem_nhdsLT ht.2] with t ht'
    exact hbound t ht'
  intro x y
  have hpair := hdist (l' x) (l' y)
  rw [he x y] at hpair
  exact hpair

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointdistortion))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Prescribed marking on the full regular carrier -/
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

universe uS uB uI uY uD uE uC uJ

/-- Prescribed marking on the full regular carrier. -/
def nativeDiscIsoMarkingPointdistmoveContract : Prop :=
  nativeDiscIsoMarkingPointdistortionContract.{uChart, uResolution, uS, uB, uI, uY,
    uD, uE, uC, uJ} ∧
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
        [LocallyOfFiniteType (π ≫ s')],
      let b' := nativeDiscPointScalars s'
      let p' := p₀ ≫ π
      ∀ [IsProper (p' ≫ s')],
      letI := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
      let b := π.appTop.hom.comp b'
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
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ)
        (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ 0 < Z₀ p) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, (p₀ ≫ i) (m ((c p).symm z)) ∈ Proj.basicOpen 𝒜 (v (a p))) →
      (∀ p, ∀ z ∈ U p, j (m ((c p).symm z)) ∈ Proj.basicOpen ℬ (w (k p))) →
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
      (∀ p, ∀ z ∈ U p,
        (p₀ ≫ π ≫ i') (m ((c p).symm z)) ∈ Proj.basicOpen 𝒞 (v' (o p)) ∧
        ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (P₁ p) (ρ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P₁ p) (ρ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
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
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (χ₀ : Form E Ω 2)
        (A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      nativeDiscPointEquivalent Ω A₀ B₀ →
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ →
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f₀ t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f₀ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f₀ u x) (ν₀ t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f₀ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = A₀ + t • χ₀ + manifoldDdc J (f₀ t) (f₀ t).contMDiff) →
      (∀ hn : Nonempty Ω, let S := fun p => (c p).subtypeRestr hn
       ∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
        (∀ w, nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (P₁ p ∘ ρ p) z w = B₁ x ![d w, J x (d w)])) →
      ∀ (hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      Continuous q →
      ∃ _ : ConnectedSpace Ω, nativeDiscPointProperCompact g T ∧
      ∀ [CompactSpace N] (W : TopologicalSpace.Opens Ω) [Nonempty W] [PreconnectedSpace W],
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) →
        nativeDiscPointDistLift.{_, _, _, uPt} g W T (fun x => q x.val)

/-- Use the projective representation already identified by the determinant
construction. Both the convergence theorem and the nets use this exact open. -/
theorem native_disc_iso_marking_pointdistmove :
    nativeDiscIsoMarkingPointdistmoveContract := by
  refine ⟨native_disc_iso_marking_pointdistortion, ?_⟩
  intro σ A _ _ _ 𝒜 _ τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' C₀ C₁ h₀ h₁ hnorm
    B₀ B₁ κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c U a k P o P₁
    e Z₀ hc hu hX hY hW Z D ψ ρ hpot hpa resLift hrank resUnit
  obtain ⟨h, hh, huni, step⟩ := native_disc_iso_marking_pointdet 𝒜 ℬ v hv w hw had hbw
    p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀ h₁ hnorm
    𝒞 v' hv' i'₀ c U a k P o P₁ e Z₀ hc hu hX hY hW hpot hpa hrank
  refine ⟨h, hh, huni, ?_⟩
  intro T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ _ u K₀ hu₀ hlim hf hd hb hg
    hq hconn hα hi' had' hiso hpa' N _ _ tar q hcont
  have H := step T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ u K₀ hu₀ hlim hf hd hb hg
    hq hconn hα hi' had' hiso hpa' tar hcont
  have := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  let W' := fun x => Real.exp (-(ν₀ t₀ x / 2)) *
    riemannianVolumeDensity (h.restrictOpen Ω) (g t₀) x
  obtain ⟨hcan, _, _, σ₀, σ₁, _, hterm, _, _, f, ν, hf', _, hsol, H⟩ := H
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hX', hV, hpar, hpatch, hsec, _, _, P₀,
    _, _, _, _, H₀, hproj₀, L₀, _, hbound, _⟩ := H
  let χ := χ₀ + nativeDiscPointShift Ω σ₁
  let W := fun x : Ω => Real.exp (σ₁ x.val / 2) * W' x
  have hshift := (native_disc_marking_pointshift h m ε (n + 2) D₀ α Ω W' χ₀ p₀ σ₁).mp hcan
  obtain ⟨hf₁, hd₁, hb₁, hg₁⟩ := hsol
  have hlim' : Tendsto (fun t =>
      eLpNorm ((fun x : Ω => f t x + σ₀ x.val + t * σ₁ x.val) - u) 1 μ) (𝓝[>] 0) (𝓝 0) := by
    have hid (t : ℝ) : (fun x : Ω => f t x + σ₀ x.val + t * σ₁ x.val) =
        fun x => f₀ t x := by
      funext x
      rw [hf']
      ring
    simp_rw [hid]
    exact hlim
  let : SecondCountableTopology Ω := ChartedSpace.secondCountable_of_sigmaCompact E Ω
  let F := fun t (x : Ω) => f t x + σ₀ x.val + t * σ₁ x.val
  have hF (t : ℝ) : Continuous (F t) := ((f t).contMDiff.continuous.add
    (σ₀.contMDiff.continuous.comp continuous_subtype_val)).add
      (continuous_const.mul (σ₁.contMDiff.continuous.comp continuous_subtype_val))
  obtain ⟨ξ, _, hξ, hu', _, H⟩ := native_disc_marking_pointtrace μ F u K₀ hF hu₀ hlim'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn σ₀.contMDiff.continuous.continuousOn
  obtain ⟨B', hB⟩ :=
    isCompact_univ.exists_bound_of_continuousOn σ₁.contMDiff.continuous.continuousOn
  let u' := u - fun x : Ω => σ₀ x.val
  have hlo : ∀ᵐ x ∂ξ, -(K₀ + C) ≤ u' x := by
    filter_upwards [hu'] with x hx
    have hm := hC x.val (mem_univ _)
    rw [Real.norm_eq_abs] at hm
    change _ ≤ u x - σ₀ x.val
    linarith only [hx, (abs_le.mp hm).2]
  have he := H (fun x => σ₀ x.val) (fun x => σ₁ x.val)
    (σ₁.contMDiff.continuous.comp continuous_subtype_val)
    ⟨B', fun x => by simpa only [Real.norm_eq_abs] using hB x.val (mem_univ _)⟩
  have hid (t : ℝ) : (fun x : Ω => F t x - σ₀ x.val - t * σ₁ x.val) = fun x => f t x := by
    funext x
    dsimp [F]
    ring
  simp_rw [hid] at he
  have htrace := he
  have := LocallyOfFiniteType.jacobsonSpace (p' ≫ s')
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hcl : ∀ t : M, IsClosed {t} → t ∈ Set.range m := by
    intro t ht'
    obtain ⟨y, he⟩ := (pts.trans (pointEquivClosedPoint (p' ≫ s'))).surjective ⟨t, ht'⟩
    exact ⟨y, congrArg Subtype.val he⟩
  have hpr : ∃ z : δ → M,
      ∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ := by
    obtain ⟨_, z, _, _, _, -, -, hz, -⟩ := hshift
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hpr
  obtain ⟨hn, ⟨O, hO, hiO⟩, hΩ, _⟩ :=
    native_disc_marking_pointdomain p₀ m hsec.1.1 hcl D₀ z hz hD
  obtain ⟨r, hr, hb', hcurv⟩ :=
    native_disc_marking_pointradii h m ε (n + 2) D₀ α Ω W χ p₀ hD hcl hsec hshift
  have hcap (y : Y) (i : δ) : r y i ≤ 1 :=
    (hb' y i).2.1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨hframe, hχ⟩ := native_disc_marking_pointcurvature h m ε (n + 2) D₀ r α Ω W p₀ O χ
    hO hiO hnorm hD hΩ hsec hcurv
  have hframe := native_disc_marking_pointvolume h m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointunits m ε (n + 2) D₀ r α Ω W p₀ hsec hframe
  have hframe := native_disc_marking_pointparameters m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointshrink m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointdivisor m ε (n + 2) D₀ r α Ω W p₀ O hO hiO hframe
  have hframe := native_disc_marking_pointcartier m ε (n + 2) D₀ r α Ω W p₀ hnorm hD hframe
  have hframe := native_disc_marking_pointrational m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointvaluation m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointframe m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointorder m ε (n + 2) D₀ r α Ω W
    (fun y hy => (hD (m y)).mpr ((hΩ y).mp hy)) hframe
  have hbase (y : Y) :=
    (native_disc_marking_pointevaluation p' s' (pts y).val (pts y).property).2.1
  obtain ⟨hlocal, hprime, hloc⟩ := native_disc_marking_pointstalk
    m ε (n + 2) D₀ r α Ω W hn' hsec
    (fun p => hpar _ (IsManifold.chart_mem_maximalAtlas p) _
      ((chartAt E p).map_source (mem_chart_source E p)))
    (fun a => ⟨p'.appTop (b' a), fun y => hbase y a⟩) hframe
  obtain ⟨_, haxis⟩ := native_disc_marking_pointaxes (E := E) r n hn' hlocal
  have hframes := native_disc_marking_pointprime m ε r α Ω W hsec hprime
  obtain ⟨hunit, hopen, _⟩ := native_disc_divisor_locus 𝒜 v hv had p₀ i m ε r Ω D₀
    hsec.1.1 hD hΩ hcap hloc
  have hp (x : Ω) (l) : 0 < r x l := by
    exact lt_of_le_of_ne (hunit x l).1
      ((Finset.prod_ne_zero_iff (f := r x)).mp ((hopen x).mp x.property).ne' l
        (Finset.mem_univ l)).symm
  obtain ⟨hdense, _⟩ := native_disc_crossing_connected (E := E) r Ω hopen
    (fun l => (hr l).continuous) n (by
      intro y
      obtain ⟨ψ, hp, hz, _, _, I, j, _, ha⟩ := haxis y
      exact ⟨ψ, hp, hz, I, j, ha⟩)
  obtain ⟨W₀, hs, hpos, he, _⟩ := native_disc_marking_pointdensity
    (F := E) r α Ω W hdense hp hframes
  have heq : W = fun x : Ω => W₀ x * ∏ i, r x i ^ (α i) := funext he
  change ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
    ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x / W x)
    at hg₁
  rw [heq] at hχ hg₁
  let S := fun p => (c p).subtypeRestr hn
  let R := fun p z =>
    let x := (c p).symm z
    let H := pullbackMetricCoefficients h (c p).symm z
    let D' := Matrix.of (fun i j => H (e p i) (e p j))
    Z₀ p * Real.sqrt D'.det * (W₀ x * ∏ i, r x i ^ (α i))
  let W₁ := fun x : Ω => W₀ x * ∏ i, r x i ^ (α i)
  have hp' (x : Ω) : 0 < W₁ x :=
    mul_pos (hpos _) (Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (hp x l) _)
  have hall (p) (z) (hz : z ∈ (S p).target) :
      let x := (S p).symm z
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
      let L' := fun y => 2 * Real.log (R p y)
      ContDiffAt ℝ 2 L' z ∧ ∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi L' z w := by
    intro x d L'
    obtain ⟨hs, _, hframe, _⟩ := native_disc_restricted_frames h Ω hn (c p) (hc p).1
    obtain ⟨hs', he⟩ := native_disc_marking_pointgauge (h.restrictOpen Ω) (g t₀)
      W₁ (ν t₀) χ hp' (hg₁ t₀ ht).2.2 hχ (S p) hs (e p) (Z₀ p) (hc p).2 z hz
    have ha : L' =ᶠ[𝓝 z] nativeDiscPointLog (h.restrictOpen Ω) W₁ (S p) (e p) (Z₀ p) := by
      filter_upwards [(S p).open_target.mem_nhds hz] with y hy
      have hfr : pullbackMetricCoefficients (h.restrictOpen Ω) (S p).symm y =
          pullbackMetricCoefficients h (c p).symm y := hframe hy
      have hv : ((S p).symm y).val = (c p).symm y := (c p).subtypeRestr_symm_apply hn hy
      simp only [nativeDiscPointLog, L', R, W₁, hfr, hv]
    refine ⟨hs'.congr_of_eventuallyEq ha, fun v => (he v).trans ?_⟩
    unfold nativeDiscLevi
    rw [(ha.fderiv (𝕜 := ℝ)).fderiv_eq]
  have hproj (l : β) := hV _ ((Proj.isAffineOpen_basicOpen 𝒜 (v l) (hv l)
    Nat.one_pos).preimage i)
  obtain ⟨_, _, _, _, _, _, W', hnW, hw', _, _, _, _, kT, _, _, _, hmT, hpre, hpw, hterm'⟩ :=
    native_disc_iso_open_transport 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hsec.1 hD hΩ hcap hloc hn h hh.1 hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hterm hs.continuous hpos hχ ξ u' (K₀ + C) hlo htrace hf₁ hd₁ hb₁ hg₁
      𝒞 v' hv' π i'₀ c U a k P o P₁ e Z₀ hc hu (fun p z hz => (hpatch p z hz).1.1)
      (fun p z hz => (hpatch p z hz).2.1.1) hpot hpa
      (fun p z hz => hpar (c p) (hc p).1 z ((hu p).2.2.1 hz))
      (fun p z hz => ⟨(hall p z hz.2).1, (hq hn p z hz).1, (hq hn p z hz).2,
        (hall p z hz.2).2⟩) hconn hα hi' had' hiso
      (fun p z hz => (hpatch p z hz).2.2.1) hpa'
  have hconn' : ConnectedSpace Ω := { toNonempty := hn, toPreconnectedSpace := hpre }
  refine ⟨hconn', ?_, ?_⟩
  · obtain ⟨h', hh', _, hproper⟩ :=
      (native_disc_iso_marking_pointpropercompact 𝒜).2 ℬ v hv w hw had hbw
        p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀ h₁ hnorm
        𝒞 v' hv' i'₀ c U a k P o P₁ e Z₀ hc hu hX hY hW hpot hpa hrank
    exact (hproper T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ u K₀ hu₀ hlim hf hd hb hg
      hq hconn hα hi' had' hiso hpa' tar hcont).2
  intro _ B' _ _ hB'
  have hEq : B' = W' := SetLike.ext fun x => (hB' x).trans (hw' x).symm
  subst B'
  let : SigmaCompactSpace W' := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W'.isOpen)
  obtain ⟨J', _, hchar, _⟩ := native_disc_end_locus p₀ π hiso
  let V := p₀ ⁻¹ᵁ (π ⁻¹ᵁ J')
  have hmem (x : Ω) : x ∈ W' ↔ m x.val ∈ V := (hw' x).trans (hchar _).symm
  obtain ⟨_, _, _, _, _, hcontrol, _⟩ :=
    native_disc_iso_end_nets 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hsec.1 hD hΩ hcap hloc hn h hh.1 hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hterm hs.continuous hpos hχ ξ u' (K₀ + C) hlo htrace hf₁ hd₁ hb₁ hg₁
      𝒞 v' hv' π i'₀ c U a k P o P₁ e Z₀ hc hu (fun p z hz => (hpatch p z hz).1.1)
      (fun p z hz => (hpatch p z hz).2.1.1) hpot hpa
      (fun p z hz => hpar (c p) (hc p).1 z ((hu p).2.2.1 hz))
      (fun p z hz => ⟨(hall p z hz.2).1, (hq hn p z hz).1, (hq hn p z hz).2,
        (hall p z hz.2).2⟩) hconn hα hi' had' hiso
      (fun p z hz => (hpatch p z hz).2.2.1) hpa'
  obtain ⟨_, _, _, _, _, _, hterm⟩ := hcontrol t₀ ht
  obtain ⟨_, _, _, _, hrest⟩ := (hterm W' kT hmT).2 V hnW hmem
  let : LocallyCompactSpace W' := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let : PseudoMetricSpace W' := kT.toPseudoMetricSpace
  obtain ⟨_, _, _, ⟨_, ⟨l', hl, _, _, hnet⟩, _⟩, _⟩ := hrest
  obtain ⟨hcmp, _, hdist, _⟩ := hterm'
  let I := RealTimeInterval.openInterval 0 T t₀ ht
  let A : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
  let Q := fun x : Ω => (⟨P₀ x.val, x.val, rfl⟩ : Set.range P₀)
  refine @native_disc_marking_pointdistmove E _ _ _ Ω _ _ _ _ _ hconn' I A W' hnW hpw
    kT T L₀ (Set.range P₀) N _ _ _ H₀ Q (fun x : Ω => q x.val)
    (ht.1.trans ht.2) hmT (fun x => hproj₀ x.val) ?_ hdist hcmp l' hl hnet
  filter_upwards [Ico_mem_nhdsLT ht.2] with t ht'
  exact hbound t ht'

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointdistmove))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Proper completions and heat on the original marked target -/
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

/-- Proper completions and heat on the original marked target. -/
def nativeDiscIsoMarkingPointmarkedContract : Prop :=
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
            nativeDiscPointRetained (fun y => π (m y)) q h T G

open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow

open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

private lemma marked_slice :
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
        [LocallyOfFiniteType (π ≫ s')],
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
      ∀ (T t₀ : ℝ) (_ht : t₀ ∈ Ioo 0 T) (χ₀ : Form E Ω 2)
        (A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      nativeDiscPointEquivalent Ω A₀ B₀ →
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ →
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f₀ t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f₀ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f₀ u x) (ν₀ t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f₀ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = A₀ + t • χ₀ + manifoldDdc J (f₀ t) (f₀ t).contMDiff) →
      ∀ (_hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      Continuous q →
      ∃ _ : ConnectedSpace Ω, nativeDiscPointProperCompact g T ∧
      ∀ [CompactSpace N] (W : TopologicalSpace.Opens Ω) [Nonempty W] [PreconnectedSpace W],
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) →
        nativeDiscPointDistLift.{_, _, _, 0} g W T (fun x => q x.val) := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' hnorm κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c a k P o P₁
    hc₀ hW Z D ψ ρ hP hP₁ H₀ H₁ U hU C₀ C₁ h₀ h₁ B₀ B₁ resLift hrank
    T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ _ u K₀ hu₀ hlim hf hd hl hg
    hcy hα hi' had' hiso N _ _ tar q hcont
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hs : nativeDiscPointSections E m ε :=
    native_disc_marking_pointsections ℬ j w hw hbw E m ε fun p =>
      ⟨c p, k p, (hc₀ p).1, (hc₀ p).2, hW p⟩
  obtain ⟨V₀, ho₀, hv₀, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  obtain ⟨V₁, ho₁, hv₁, _⟩ :=
    native_disc_marking_pointambient 𝒞 (p₀ ≫ π ≫ i'₀) v' hv' m ε o P₁ c hs hc₀ hP₁
  choose V₂ hV₂ ho₂ hx₂ using fun p => mem_nhds_iff.mp (hW p).1
  let U' := fun p => V₀ p ∩ V₁ p ∩ V₂ p ∩ U p
  have hu' (p) : IsOpen (U' p) ∧ U' p ⊆ (c p).target ∧ c p p ∈ U' p :=
    ⟨(((ho₀ p).1.inter (ho₁ p).1).inter (ho₂ p)).inter (hU p).1,
      fun _ h => (hU p).2.1 h.2,
      ⟨⟨(ho₀ p).2.2, (ho₁ p).2.2⟩, hx₂ p⟩, (hU p).2.2⟩
  obtain ⟨_, _, _, proper⟩ :=
    (native_disc_iso_marking_pointdistmove.{uChart, uResolution, 0, 0, 0, 0, 0,
      0, 0, 0, 0, _, _, _, _, _, _, _}).2 𝒜 ℬ v hv w hw had hbw
      p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀.1 h₁.1 hnorm
      𝒞 v' hv' i'₀ c U' a k P o P₁ (fun _ => Module.finBasis ℝ E) (fun _ => 1)
      (fun p => ⟨(hc₀ p).1, one_pos⟩) (fun p => ⟨(hc₀ p).2, hu' p⟩)
      (fun p z h => (hv₀ p z h.1.1.1).1) (fun p _ h => hV₂ p h.1.2) hW
      (fun p z h => ⟨(hv₁ p z h.1.1.2).1, (hv₀ p z h.1.1.1).2.1.of_le (by simp),
        (hv₁ p z h.1.1.2).2.1.of_le (by simp), fun w => by
          by_cases hw : w = 0
          · simp [hw, nativeDiscLevi]
          exact ((hv₁ p z h.1.1.2).2.2.1 w hw).le⟩)
      (fun p => (hv₀ p _ (ho₀ p).2.2).2.2.1) hrank
  exact proper T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ u K₀ hu₀ hlim hf hd hl hg
    (fun hn p z hz => ⟨h₀.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩, h₁.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩⟩)
    hcy hα hi' had' hiso (fun p => (hv₁ p _ (ho₁ p).2.2).2.2.1) tar hcont

/-- Apply the proper lift and the physical heat law with one terminal
marking, one full regular metric and the original point map. -/
theorem native_disc_iso_marking_pointmarked :
    nativeDiscIsoMarkingPointmarkedContract := by
  have hfull := (native_disc_iso_marking_pointkltprimitives (gradeℂ 0) :
    nativeDiscIsoMarkingPointkltprimitivesContract.{_, 0, 0, 0, 0, 0, _} (gradeℂ 0)).2
  refine ⟨?_, (native_disc_iso_marking_pointkltframe.{_, 0}).2⟩
  · intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
      M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
    obtain ⟨hs', hsX, hsY, _, _, _, _, hn, hnx, H⟩ :=
      hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
    refine ⟨hn, hnx, ?_⟩
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, _, _, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, ?_⟩
    intro _ pts m δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar hα hπ htar
    have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
    have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
    have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
    have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
    have hd' : Order.krullDim X = ↑(n + 2) := by simpa using hd
    have hdim := (native_disc_marking_pointstalks p₀ (p' ≫ s') (π ≫ s')
      (Category.assoc _ _ _).symm z₀ D₀ (n + 2) hd' hd₀ hD hpar).2.1
    have hdV : nativeDiscPointHeight (π ≫ s') (Module.finrank ℂ E) := hn'.symm ▸ hdim
    obtain ⟨_, _, _, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨CY, hy, ?_⟩
    let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
    intro hnorm aX PX aY PY hx hy'
    obtain ⟨hc₀, hW₀, hP, hP₁, U, hU, C₀, C₁, h₀, h₁, _, _, hrank, _, _, _, _, _, e, he,
      _, _, _, hcy, _, H⟩ := H hnorm aX PX aY PY hx hy'
    let ε := fun y => nativeDiscPointEvaluation (pts y).val
    let c := fun p : Y => chartAt E p
    let a := fun y => aX ((pts y).val ≫ p₀)
    let P := fun y => PX ((pts y).val ≫ p₀)
    let o := fun y => aY ((pts y).val ≫ p')
    let P₁ := fun y => PY ((pts y).val ≫ p')
    have cx := native_disc_marking_pointgrading d
    have cm := native_disc_marking_pointgrading r
    have cy := native_disc_marking_pointgrading t
    have hj₀ : j ≫ baseℂ r = p₀ ≫ π ≫ s' := hj.trans (Category.assoc _ _ _)
    obtain ⟨_, _, ⟨bX, hb, -, hbX⟩, _⟩ := cm.2.2.2.2.2 j p₀ (π ≫ s') hj₀
    have : ∀ y, IsLocalHom (ε y) := fun y =>
      Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
    have hW (p : Y) :=
      (native_disc_marking_pointconstants r j (p' ≫ s') hj
        (fun y => (pts ((c p).symm y)).val) (fun y => (pts ((c p).symm y)).property)
        (c p p) (k p)).2.mp (hW₀ p)
    have proper := marked_slice 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
      p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
      𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
    refine ⟨e, he, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨himm, _, _, hc, hs₂, hjet, _, hcon, iV, hiV, _, hreach, hfor, _, H⟩ := H
    have hpc : ConnectedSpace Ω := hreach.2.1
    have hprin : nativeDiscPrincipalRange E (range iV) := by
      let O : X.Opens := ⟨{x | ∃ D : X.Opens, x ∈ D ∧ IsIso (p₀ ∣_ D)}, by
        apply isOpen_iff_mem_nhds.mpr
        rintro x ⟨D, hx, hd⟩
        exact mem_of_superset (D.isOpen.mem_nhds hx) fun _ hy => ⟨D, hy, hd⟩⟩
      have : ∀ v, IsLocalHom (ev v) := fun v => Scheme.isLocalHom_stalkClosedPointTo' (rV v)
      rw [show range iV = z ⁻¹' (O : Set X) from Set.ext hreach.2.2.2.2]
      exact retain_principal z ev hjet.1 O
    have hreg := native_disc_marking_pointcompatible d i E rV himm
    refine ⟨hreg, hjet.2, hc, hs₂, hcon, iV, hiV, hfor, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, _, _, H⟩ := H
      refine ⟨AV, BV, hA, hB, ?_⟩
      intro T t₀ ht χV φ Aₓ Bₓ hframe u hu
      have hpr := (native_disc_marking_pointkltframe d i p₀ e E z₀ α (π ≫ s')
        rV χV T HX HY φ Aₓ Bₓ inferInstance hnorm hr (fun v => v.property)
        hdV hreg hjet.2).mp hframe
      let : MeasurableSpace V := borel V
      have : BorelSpace V := ⟨rfl⟩
      have hcφ : ∀ᶠ s in 𝓝[>] 0, Continuous (φ s) := by
        filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with s hs
        exact hpr.1.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩
      obtain ⟨hm, hch, c, hlow, _⟩ :=
        (native_disc_marking_pointkltinitial (F := E) (V := V)).2 φ u hcφ hu
      obtain ⟨⟨_, _, L, _, _, heq, htr⟩, _, _, _, _, _, _, h, f, ν, hf, hp, _, _, g, hg, _,
        _, _, _, _, hpath, step⟩ := (H T t₀ ht).2 φ Aₓ Bₓ hpr
      obtain ⟨hm', hl', hch'⟩ := htr u c hm hlow hch
      obtain ⟨_, _, heA, heB, _, _, _, _, _, _, _, _, hdet, hstart⟩ := step
      obtain ⟨_, _, _, μ, _, _, _, _, _, hm₀, _, _, hu₀, hl⟩ := hstart _ _ hm' hl' hch'
      have H₁ := hl hα hπ
      have htarget := H₁.2.2 htar
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let f₀ := fun t => (⟨(f t) ∘ iV, (f t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      obtain ⟨_, hcomp, hlift⟩ := proper T t₀ ht _ _ g f₀ _ heA heB hdet (μ.comap iV) _ _
        hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
        hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1.1
      have hmove := native_disc_marking_pointpropermove iV g h T hfor hprin hg hcomp
      refine ⟨h, ⟨hpc, g, hg, hcomp, hmove⟩, ?_, ?_⟩
      · intro s hs x v w
        let Φ := fun s y => φ s y - Aₓ (rV y) - s * Bₓ (rV y)
        have he :
            (fun y => (1 - s / T) * (HX x y - Aₓ (rV y)) +
              s / T * (HY x y - (Aₓ (rV y) + T * Bₓ (rV y))) + φ s y) =
            fun y => (1 - s / T) * HX x y + s / T * HY x y + Φ s y :=
          funext (heq s x)
        have hf' : ⇑(f s) = Φ s := hf s hs
        rw [he]
        obtain ⟨hk, ha⟩ := hp.2.2.2 s hs
        have hz := congrArg (fun D : Form E V 2 => D x ![v, J x w]) ha
        rw [canonicalFundamentalForm_apply _ hk.1, hk.1] at hz
        refine hz.trans ?_
        rw [levi_pair T s HX HY AV BV hA hB (Φ s)
          (by rw [← hf']; exact (f s).contMDiff)]
        change AV x ![v, J x w] + s * χV x ![v, J x w] +
          manifoldDdc J (f s) (f s).contMDiff x ![v, J x w] = _
        rw [manifoldDdc_eq_localDdc, hf']
      as_aux_lemma =>
        intro tar q πC
        obtain ⟨hcπ, hcq, hqm, hcN, W, hW, hmem, hdW, hwc, H⟩ := htarget
        refine ⟨hcπ, hcq, hqm, hcN, ?_⟩
        intro I
        refine ⟨W, hW, hmem, hdW, hwc, ?_⟩
        intro ν A q₀ j₀
        obtain ⟨hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, hdlim⟩ := H
        refine ⟨hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, ?_, ?_⟩
        · intro Q hQ s hS
          let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
          let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
          obtain ⟨_, _, hslice⟩ := hmove.1 s hS
          have : CompactSpace (UniformSpace.Completion V) := (hslice s ⟨le_rfl, hS.2⟩).2.1
          have hdq : DenseRange q₀ := hqm.surjective.denseRange.comp hdW hcq.1
          have prob := native_disc_marking_pointprobability (ν s) q₀ j₀ T (Q s) (ρ s) hdq
            ((hρ Q hQ).1 s hS).1
          exact ⟨prob, native_disc_marking_pointdualgap (ν s) q₀ j₀ T (Q s) (ρ s) prob⟩
        let : PreconnectedSpace Z := e₀.surjective.denseRange.preconnectedSpace e₀.continuous
        let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
        let : PseudoMetricSpace Z := g₀.toPseudoMetricSpace
        obtain ⟨htrace, hfull⟩ := hdlim
        refine ⟨htrace, hfull, ?_⟩
        let X₁ := UniformSpace.Completion Z
        have hcx : CompactSpace X₁ := hfull.1.choose.symm.compactSpace
        have hnx : Nonempty X₁ := Nonempty.map (fun x : W => (e₀ x : X₁)) hW
        refine ⟨hcx, hnx, native_disc_marking_pointmarked (fun z : Z => (z : X₁))
          _ h T (fun x : V => πC x.val) _ hfull.1 ?_⟩
        intro mark hmark
        exact hlift W hmem iV h Z e₀ g₀ (fun x : V => πC x.val) hs hg hmove hj₀ ht₀
          (hcπ.1.comp continuous_subtype_val) (fun x => Subtype.ext (by
            change rV (iV x) ≫ π = _
            exact (congrArg (fun f => f ≫ π) (hiV x)).trans
              (Category.assoc (pts x.val).val p₀ π))) mark
          (fun x => (hmark (e₀ x)).trans (htrace x))

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmarked))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end
