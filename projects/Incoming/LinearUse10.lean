/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import LinearUse09
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmaximal

/-! # Exact terminal form and full regular metric comparison -/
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

/-- Exact terminal form and full regular metric comparison. -/
def nativeDiscIsoMarkingPointtargetformContract : Prop :=
  nativeDiscIsoMarkingPointhorizontalContract.{uChart, uResolution, 0, 0, 0, 0, 0, 0, 0} ∧
  ∀ {M X X' : Scheme.{0}} (p₀ : M ⟶ X) (π : X ⟶ X') (n : ℕ)
    (i : X' ⟶ Proj (gradeℂ n))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F Y]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ Y] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space Y] [T2Space V] [SigmaCompactSpace V] (Ω : TopologicalSpace.Opens Y)
    [SigmaCompactSpace Ω] (j : Ω → V) (hj : nativeDiscPointForward F j),
    DenseRange j →
  ∀ (u : Y → (Sℂ ⟶ M)) (r : V → (Sℂ ⟶ X)), (∀ x : Ω, r (j x) = u x.val ≫ p₀) →
  ∀ (a : (Sℂ ⟶ X') → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ),
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hw : ∀ l, w l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    let m := fun y => u y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (u y)
    let z := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ev := fun y => nativeDiscPointEvaluation (r y)
    let H := fun y x => P (r y ≫ π) fun l => nativeDiscPatchEval (gradeℂ n) (π ≫ i) z ev
      (w (a (r y ≫ π))) (Away.isLocalizationElem (hw (a (r y ≫ π))) (hw l)) x
    let o := fun p => a (u p ≫ p₀ ≫ π)
    let K := fun p x => P (u p ≫ p₀ ≫ π) fun l =>
      nativeDiscPatchEval (gradeℂ n) (p₀ ≫ π ≫ i) m ε
        (w (o p)) (Away.isLocalizationElem (hw (o p)) (hw l)) x
    ∀ (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F) (B : Form F V 2) (C : Form F Y 2),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, c p p ∈ U p) → nativeDiscPointModel H B →
      nativeDiscPointBackground c U (fun p => K p ∘ (c p).symm) C →
      nativeDiscPointTargetForm Ω j hj.1 B C ∧
    ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Ω)
      (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
      (ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (T τ N : ℝ) (D : V → ℝ) (ht : τ ∈ Ioo 0 T),
      0 < N → (∀ y, 0 < D y) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
      (∀ t ∈ Ioo 0 T, ∀ y, ν t y = 2 * Real.log (N * chartDensity (h t) y y / D y)) →
      nativeDiscJointMetric h T → nativeDiscPointTransport j h g →
      let ν₀ := fun t => (⟨(ν t) ∘ j, (ν t).contMDiff.comp
        (SchwarzPotential.contMDiff_real_of_complex hj.1)⟩ : C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯)
      let R := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C
      let I := RealTimeInterval.openInterval 0 T τ ht
      let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Ω) I := { base := { metric := g } }
      let A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) I := { base := { metric := h } }
      IsSolutionOn S → nativeDiscPointHorizontal g ν₀ R T →
      IsSolutionOn A ∧ nativeDiscPointLocalOrder h B T τ

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
open DifferentialGeometry.Topology.Manifold

/-- The two projective evaluations agree before taking derivatives. Thus
the original horizontal tensor controls the full regular evolution. -/
theorem native_disc_iso_marking_pointtargetform :
    nativeDiscIsoMarkingPointtargetformContract := by
  refine ⟨native_disc_iso_marking_pointhorizontal, ?_⟩
  intro M X X' p₀ π n i F _ _ _ Y V _ _ _ _ _ _ _ _ _ Ω _ j hj hd u r hi a P w hw m ε z ev
    H o K c U B C hc hu hb hC
  have hmatch (x : Ω) : H (j x) ∘ j = K x.val ∘ (Subtype.val : Ω → Y) := by
    let R := fun (t : Sℂ ⟶ X') (g : Sℂ ⟶ X) => P t fun l =>
      nativeDiscPatchEval (gradeℂ n) (π ≫ i)
        (fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ))
        (fun g => nativeDiscPointEvaluation g) (w (a t))
        (Away.isLocalizationElem (hw (a t)) (hw l)) g
    funext y
    change R (r (j x) ≫ π) (r (j y)) = K x.val y.val
    rw [hi, hi, Category.assoc]
    exact congrArg (P (u x.val ≫ p₀ ≫ π)) (funext fun l =>
      (atlas_patch (gradeℂ n) p₀ (π ≫ i) (u y.val) _
        (Away.isLocalizationElem (hw (o x.val)) (hw l))).symm)
  have he := native_disc_marking_pointtargetform Ω j hj.1 c U H K B C hc hu hb hC hmatch
  refine ⟨he, ?_⟩
  intro g h ν T τ N D ht hN hD hk hν hjoint hg ν₀ R I S A hS hhor
  obtain ⟨b, W, hw', hv, hbounds⟩ := hhor
  obtain ⟨O, f, _, hf⟩ := hj.2
  let e : Ω ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ O :=
    ⟨f.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff⟩
  have hj' : j = (Subtype.val : O → V) ∘ e := (funext hf).symm
  have hl : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ j := by
    rw [hj']
    intro x
    exact (e.isLocalDiffeomorph x).comp 𝓘(ℝ, F) V (isLocalDiffeomorph_subtype_val O (e x))
  refine ⟨native_disc_marking_heatflow T τ ht g h j hl hd (fun t _ => hg t) hS hjoint, ?_⟩
  apply (native_disc_iso_marking_pointlocalorder.{0, 0, 0, 0, 0, _, _, _}).2
    h B ν T τ N D ht hN hD hk hν j hj hd g b W hg hw' hv
  unfold nativeDiscPointTargetForm at he
  rw [he]
  exact hbounds

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointtargetform))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Maximal regular terminal open with the original incoming data -/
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

/-- Maximal regular terminal open with the original incoming data. -/
def nativeDiscIsoMarkingPointmaximalContract : Prop :=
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
      nativeDiscPointSource h T Subtype.val πC ∧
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
          IsSolutionOn A ∧ nativeDiscPointLocalOrder h BV T t₀ ∧
          nativeDiscPointPropagation A T ∧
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
              nativeDiscPointGapOrder (fun z : Z₁ => (z : UniformSpace.Completion Z₁)) Q T G ∧
              nativeDiscPointIntersection p₀ π z Z₁ ∧
              (∃ O : TopologicalSpace.Opens V,
                (∀ x, x ∈ O ↔ ∃ D : X'.Opens, π (z x) ∈ D ∧ IsIso (π ∣_ D)) ∧
                Z₁ ≤ O ∧ Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ k,
                  nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T ∧
                  (∀ k', nativeDiscPointMetricLimit h T O k' → k' = k) ∧
                  nativeDiscPointFull π rV O (fun x => πC x.val.val) k T G ∧
                  nativeDiscPointEnlarge O k (fun x => πC x.val.val) T G) ∧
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
          nativeDiscPointSource g T id q ∧ IsSolutionOn S ∧ nativeDiscPointPropagation S T ∧
          letI : MeasurableSpace Y := borel Y
          letI : BorelSpace Y := ⟨rfl⟩
          let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
          ∃ h, nativeDiscPointLimit g h T ∧
          ∃ P, nativeDiscPointHeat S T P ∧
          ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
            let ν := fun s y => nativeRowMeasure (μ s) (k s y)
            nativeDiscPointCurveOrder S q T μ k ∧
            (∀ R, nativeDiscHeatEvolution S T R → ∀ s ∈ Ioo 0 T,
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscPointProbability (μ s) q id T (R s) (k s) ∧
              nativeDiscPointDualGap (μ s) (k s)) ∧
            let G := fun s y z =>
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscCompletedGap (ν s y) (ν s z)
            let : PseudoMetricSpace Y := h.toPseudoMetricSpace
            nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
            nativeDiscPointGapOrder (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
            nativeDiscPointRetained (fun y => π (m y)) q h T G ∧
            let X₁ := UniformSpace.Completion Y
            ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
              nativeDiscPointRate g T (fun x : Y => (x : X₁)) ∧
              ∃ e₁ : X₁ ≃ₜ N, (∀ x : Y, e₁ x = q x) ∧
                (∀ u : X₁ → N, Continuous u → (∀ x : Y, u x = q x) → u = e₁) ∧
                nativeDiscPointJoint g T q e₁ G

private lemma horizontal_slice :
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
      let I := RealTimeInterval.openInterval 0 T t₀ _ht
      let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      IsSolutionOn S ∧ nativeDiscPointHorizontal g ν₀ B₁ T := by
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
    native_disc_iso_marking_pointhorizontal.2 𝒜 ℬ v hv w hw had hbw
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

open private paired_slice enlarged_sharp from LinearUse08
open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

set_option maxHeartbeats 400000 in
-- Checking both nested completions against one scalar witness exceeds the default limit.
/-- Start with the original scalar data, retain the same metric and row
family, and restore points where just the resolving map fails to be an isomorphism. -/
theorem native_disc_iso_marking_pointmaximal :
    nativeDiscIsoMarkingPointmaximalContract.{uChart, uResolution} := by
  have hfull := (native_disc_iso_marking_pointkltprimitives (gradeℂ 0) :
    nativeDiscIsoMarkingPointkltprimitivesContract.{_, 0, 0, 0, 0, 0, _} (gradeℂ 0)).2
  refine ⟨?_, ?_⟩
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
      _, _, hcP, hcy, _, H⟩ := H hnorm aX PX aY PY hx hy'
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
    have proper := paired_slice 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
      p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
      𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
    have delayed := horizontal_slice 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
      p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
      𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
    have stop :=
      (native_disc_iso_marking_pointstop.{uChart, 0, 0, 0, 0, _, 0, 0, 0}).2
        𝒢 ℬ v hv w hw cx.2.1 cm.2.1 p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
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
      obtain ⟨hm, hch, lower, hlow, _⟩ :=
        (native_disc_marking_pointkltinitial (F := E) (V := V)).2 φ u hcφ hu
      obtain ⟨⟨_, _, L, _, _, heq, htr⟩, _, _, _, hDpos, _, _, h, f, ν, hf, hp, hν, _, g, hg, _,
        _, _, hjointV, hjoint, hpath, step⟩ := (H T t₀ ht).2 φ Aₓ Bₓ hpr
      obtain ⟨hm', hl', hch'⟩ := htr u lower hm hlow hch
      obtain ⟨_, _, heA, heB, _, _, _, _, _, _, _, _, hdet, hstart⟩ := step
      obtain ⟨_, _, _, μ, _, _, _, _, _, hm₀, _, _, hu₀, hl⟩ := hstart _ _ hm' hl' hch'
      have H₁ := hl hα hπ
      have htarget := H₁.2.2 htar
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let f₀ := fun t => (⟨(f t) ∘ iV, (f t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      obtain ⟨_, hcomp, hunit, hlift⟩ := proper T t₀ ht _ _ g f₀ _ heA heB hdet (μ.comap iV) _ _
        hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
        hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1.1
      obtain ⟨hflow, hhor⟩ := delayed T t₀ ht _ _ g f₀ _ heA heB hdet (μ.comap iV) _ _
        hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
        hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1.1
      have hk := fun t ht => (hp.2.2.2 t ht).1
      have hcompV := (native_disc_iso_marking_pointtargetform.{uChart, 0, uChart, 0, 0}).2
        p₀ π t i'₀ Ω iV hfor hreach.2.2.1 (fun y => (pts y).val) rV hiV aY PY
        c U BV C₁ hc₀ (fun y => (hU y).2.2) hB h₁
      obtain ⟨hAflow, hlocal⟩ := hcompV.2 g h ν T t₀ ((n + 2).factorial : ℝ) _ ht
        (by positivity) hDpos hk hν hjointV hg hflow hhor
      as_aux_lemma =>
        have hmove := native_disc_marking_pointpropermove iV g h T hfor hprin hg hcomp
        have hstop := stop T _ _ g f₀ _ ⟨heA, heB, hdet, hpath⟩ hjoint (μ.comap iV) _ _
          hu₀.1 hu₀.2 hcy hα (Equiv.refl Xc) hcP.1 (fun y => (hcP.2 y).isPreconnected)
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
          refine ⟨?_, hcπ, hcq, hqm, hcN, ?_⟩
          · apply (native_disc_marking_pointsource.{_, _, _, _, _, 0} h T).1 iV g
              Subtype.val πC hmove continuous_subtype_val hcπ
            have heq : (Subtype.val : V → Xc) ∘ iV =
                fun x => (⟨(pts x.val).val ≫ p₀, by
                  rw [Category.assoc, ← Category.assoc p₀]; exact (pts x.val).property⟩ : Xc) :=
              funext fun x => Subtype.ext (hiV x)
            rw [heq]
            exact hstop
          intro I
          refine ⟨W, hW, hmem, hdW, hwc, ?_⟩
          intro ν A q₀ j₀
          obtain ⟨hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, hdlim⟩ := H
          have hsharp : nativeDiscPointPropagation A T :=
            enlarged_sharp g h T t₀ ht iV hfor hg hmove hunit
          have hdual : ∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscPointProbability (ν s) q₀ j₀ T (Q s) (ρ s) ∧
              nativeDiscPointDualGap (ν s) (ρ s) := by
            intro Q hQ s hS
            let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
            obtain ⟨_, _, hslice⟩ := hmove.1 s hS
            have : CompactSpace (UniformSpace.Completion V) := (hslice s ⟨le_rfl, hS.2⟩).2.1
            have hdq : DenseRange q₀ := hqm.surjective.denseRange.comp hdW hcq.1
            have prob := native_disc_marking_pointprobability (ν s) q₀ j₀ T (Q s) (ρ s) hdq
              ((hρ Q hQ).1 s hS).1
            exact ⟨prob, native_disc_marking_pointdualgap (ν s) q₀ j₀ T (Q s) (ρ s) prob⟩
          refine ⟨hAflow, hlocal, hsharp, hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, hdual, ?_⟩
          let : PreconnectedSpace Z := e₀.surjective.denseRange.preconnectedSpace e₀.continuous
          let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
          let : PseudoMetricSpace Z := g₀.toPseudoMetricSpace
          obtain ⟨htrace, hfull⟩ := hdlim
          have hint := native_disc_marking_pointmaximal p₀ π (fun x : Ω => m x.val) z iV
            W Z (fun x => congrArg (fun a : Sℂ ⟶ X => a (IsLocalRing.closedPoint ℂ)) (hiV x))
            hreach.2.2.2.2 hmem e₀ e₀.surjective hj₀
          obtain ⟨R, hR⟩ := hex
          have hgap := native_disc_marking_pointgaporder A T (ht.1.trans ht.2) hsharp hmove.1
            ν ρ R hR (hρ R hR).2 (fun s hs' => (hdual R hR s hs').2)
            (fun z : Z => (z : UniformSpace.Completion Z)) _ hfull.1
          refine ⟨htrace, hfull, hgap, hint, ?_, ?_⟩
          · let O : X.Opens := ⟨{x | ∃ D : X.Opens, x ∈ D ∧ IsIso (p₀ ∣_ D)}, by
              apply isOpen_iff_mem_nhds.mpr
              rintro x ⟨D, hx, hd⟩
              exact mem_of_superset (D.isOpen.mem_nhds hx) fun _ hy => ⟨D, hy, hd⟩⟩
            have hinj : Function.Injective rV := fun _ _ h => Subtype.ext (Subtype.ext h)
            have : Nonempty Z := hW.map e₀
            obtain ⟨O', hopen, hsub, hdens, hpre, hsig, k, hjet', hu, hm, hret⟩ :=
              (native_disc_iso_marking_pointisopositive.{uChart, 0, uChart, 0, 0}).2
                d t π i i'₀ s' hi hi' rV hinj hr hreg aY PY hy' BV hB O Z hint
                h T t₀ ht hAflow hk hlocal g₀ (fun x : V => πC x.val) _
                (hcπ.1.comp continuous_subtype_val) ht₀ ⟨hfull.1, hgap⟩
            exact ⟨O', hopen, hsub, hdens, hpre, k, hjet', hu, ⟨hm.1, hret⟩, hm⟩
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
  exact (native_disc_iso_marking_pointcurveorder.{uChart, uResolution}).2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmaximal))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end
