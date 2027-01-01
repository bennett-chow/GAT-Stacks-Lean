/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointisopositive
import OriginalDiscMarkingPointlocalorderSources

/-! # Positivity and restoration on the full regular isomorphism locus -/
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

/-- Positivity and restoration on the full regular isomorphism locus. -/
def nativeDiscIsoMarkingPointisopositiveContract : Prop :=
  nativeDiscIsoMarkingPointlocalorderContract.{uChart, uResolution, uChart, 0, 0, uChart, 0, 0} ∧
  ∀ {X Y : Scheme.{0}} [IsIntegral X] (d n : ℕ)
    (p : X ⟶ Y) (i : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion i]
    (j : Y ⟶ Proj (gradeℂ n)) [IsClosedImmersion j] (s : Y ⟶ Sℂ),
    i ≫ baseℂ d = p ≫ s → j ≫ baseℂ n = s →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V] (r : V → (Sℂ ⟶ X)),
      Function.Injective r → (∀ y, r y ≫ p ≫ s = 𝟙 _) → nativeDiscPointCompatible d i F r →
    ∀ (a : (Sℂ ⟶ Y) → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ),
      let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
      let hw : ∀ l, w l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
      let m := fun y => r y (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (r y)
      let H := fun y z => P (r y ≫ p) fun l => nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε
        (w (a (r y ≫ p))) (Away.isLocalizationElem (hw (a (r y ≫ p))) (hw l)) z
      nativeDiscPointAtlas (gradeℂ n) s j w hw a P →
      ∀ B : Form F V 2, nativeDiscPointModel H B →
      ∀ (U : X.Opens) (Z : TopologicalSpace.Opens V) [Nonempty Z] [PreconnectedSpace Z],
        (∀ x, x ∈ Z ↔ m x ∈ U ∧ ∃ D : Y.Opens, p (m x) ∈ D ∧ IsIso (p ∣_ D)) →
      ∀ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T τ : ℝ) (ht : τ ∈ Ioo 0 T),
        let D := RealTimeInterval.openInterval 0 T τ ht
        let S : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D := { base := { metric := h } }
        IsSolutionOn S → (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
        nativeDiscPointLocalOrder h B T τ →
        ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, F) Z) {N : Type*} [TopologicalSpace N] [T2Space N]
          (q : V → N) (G : ℝ → N → N → ℝ), Continuous q → nativeDiscPointMetricLimit h T Z g →
          nativeDiscPointEnlarge Z g (fun z => q z.val) T G →
          ∃ O : TopologicalSpace.Opens V,
            (∀ x, x ∈ O ↔ ∃ D : Y.Opens, p (m x) ∈ D ∧ IsIso (p ∣_ D)) ∧
            Z ≤ O ∧ Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ _ : SigmaCompactSpace O,
            ∃ k, nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T ∧
              (∀ k', nativeDiscPointMetricLimit h T O k' → k' = k) ∧
              nativeDiscPointEnlarge O k (fun y => q y.val) T G ∧
              nativeDiscPointRetained (fun y : O => p (m y.val)) (fun y => q y.val) k T G

open private reach_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
open private full_sections from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

/-- Restore precisely the isomorphism open of the contraction inside the
given regular source, retaining the same terminal heat distances. -/
theorem native_disc_iso_marking_pointisopositive :
    nativeDiscIsoMarkingPointisopositiveContract := by
  refine ⟨native_disc_iso_marking_pointlocalorder, ?_⟩
  intro X Y _ d n p i _ j _ s hi hj F _ _ _ V _ _ _ _ _ _ r hin hr hc a P w hw m ε H
    ha B hb U Z hne _ hZ h T τ ht D S hS hk hlocal g N _ _ q G hq hg hm
  have hpos := native_disc_marking_pointisopositive d n p i j s hi hj r hin hr hc a P ha B hb
  let A : X.Opens := ⟨{x | ∃ D : Y.Opens, p x ∈ D ∧ IsIso (p ∣_ D)}, by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨W, hx, hd⟩
    exact mem_of_superset ((p ⁻¹ᵁ W).isOpen.mem_nhds hx) fun _ hy => ⟨W, hy, hd⟩⟩
  let O : TopologicalSpace.Opens V := ⟨m ⁻¹' (A : Set X), A.isOpen.preimage hc.1.1.1⟩
  have hle : Z ≤ O := fun x hx => ((hZ x).mp hx).2
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (r y)
  let z : Z := Classical.choice hne
  have hreach := reach_open A m ε hc.1 ⟨z.val, hle z.property⟩
  have hcon : ConnectedSpace O :=
    isConnected_iff_connectedSpace.mp ⟨⟨z.val, hle z.property⟩, hreach.2⟩
  have : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  have hsig : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) O.isOpen)
  refine ⟨O, fun _ => Iff.rfl, hle, hreach.1, inferInstance, hsig, ?_⟩
  have hs := full_sections m ε hc.1 O
  have : ∀ y : O, IsLocalHom (ε y.val) := fun y => Scheme.isLocalHom_stalkClosedPointTo' _
  let e : Z → O := TopologicalSpace.Opens.inclusion hle
  have hrange : Set.range e = (fun y : O => m y.val) ⁻¹' (U : Set X) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ((hZ x.val).mp x.property).1
    · intro hy
      exact ⟨⟨y.val, (hZ y.val).mpr ⟨hy, y.property⟩⟩, rfl⟩
  have hpr : nativeDiscPrincipalRange F (Set.range e) := by
    rw [hrange]
    exact retain_principal _ _ hs U
  obtain ⟨k, hlim, hu, hmarked⟩ :=
    (native_disc_iso_marking_pointenlarge.{0, 0, _, _, _}).2 h T τ ht hS hk Z O hle g q G
      hq hpr hg hm (h τ) (fun t ht K hK hKO =>
        hlocal t ht K hK (fun x hx => hpos x (hKO hx)))
  exact ⟨k, hlim, hu, hmarked, native_disc_marking_pointretain p (fun y : O => m y.val)
    (fun y => ε y.val) (fun y => q y.val) k T G hs (ht.1.trans ht.2) hmarked.1⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointisopositive))

end DifferentialGeometry.PDE.RicciFlow
end
