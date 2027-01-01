/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain
import OriginalDiscMarkingPointnormalcurveSources

/-! # The original curve limit on the specified common open -/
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

open FCapacityCanonicalApproximation
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution

/-- The original curve limit on the specified common open. -/
def nativeDiscIsoMarkingPointretainContract : Prop :=
  ∀ {l : ℕ} (w : Fin l → A) (hw : ∀ i, w i ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range w) = ⊤ →
    ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X') [IsSeparated π]
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [IsProper s'] [IsProper (π ≫ s')]
      (b : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (𝒜 0))) [IsIso b]
      (j : X ⟶ Proj 𝒜) [IsClosedImmersion j],
      π ≫ s' ≫ b = j ≫ Proj.toSpecZero 𝒜 →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      nativeDiscPointNormalCurve X →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      IsIso π ∧
      ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
        (pts : Y ≃ {g : Spec (CommRingCat.of ℂ) ⟶ X // g ≫ π ≫ s' = 𝟙 _}),
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {g : Spec (CommRingCat.of ℂ) ⟶ X' // g ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm
        ⟨(pts y).val ≫ π, by rw [Category.assoc, (pts y).property]⟩
      Continuous q → ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
        (∀ a : N, {y | q y = a} = {e.symm a}) ∧
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
          [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [PreconnectedSpace Y]
          (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
          (A₀ χ B₀ B₁ : Form F Y 2) (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
          Module.finrank ℂ F = 1 → nativeDiscPointPotential g A₀ χ B₀ B₁ φ T →
          let ε := fun y => nativeDiscPointEvaluation (pts y).val
          ∀ k : Y → Fin l,
          (∀ p, nativeDiscRegularPatch 𝒜 j w hw (m ∘ (chartAt F p).symm)
            (fun t => ε ((chartAt F p).symm t)) (chartAt F p p) (k p)) →
          (∀ p, Function.Injective (fderiv ℂ (fun z b =>
            nativeDiscPatchEval 𝒜 j (m ∘ (chartAt F p).symm)
              (fun t => ε ((chartAt F p).symm t)) (w (k p))
              (Away.isLocalizationElem (hw (k p)) (hw b)) z) (chartAt F p p))) →
          nativeDiscPointAmbient 𝒜 j w hw m ε B₀ →
          ∀ {σ₁ : Type*} {R₁ : Type} [CommRing R₁] [SetLike σ₁ R₁] [AddSubgroupClass σ₁ R₁]
            (𝒞 : ℕ → σ₁) [GradedRing 𝒞] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
            {l₁ : ℕ} (v₁ : Fin l₁ → R₁) (h₁ : ∀ b, v₁ b ∈ 𝒞 1),
          Algebra.adjoin (𝒞 0) (Set.range v₁) = ⊤ →
          nativeDiscPointAmbient 𝒞 (π ≫ i') v₁ h₁ m ε B₁ →
          ∃ (a b : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (u v : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
          let ξ := χ + manifoldDdc J b b.contMDiff
          A₀ + manifoldDdc J a a.contMDiff = B₀ ∧ B₀ + T • ξ = B₁ ∧
          (∀ t x, u t x = φ t x - a x - t * b x) ∧
          (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => φ r x) (v t x + b x) t) ∧
          nativeDiscPointBarrier (g t₀) g B₀ ξ (fun x => Real.exp (-(v t₀ x) / 2)) u v T ∧
          let D := RealTimeInterval.openInterval 0 T t₀ ht
          let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
          IsSolutionOn S ∧
          (∀ s ∈ Ioo 0 T, ∃ C : ℝ, ∀ t ∈ Ico s T, ∀ x, |v t x| ≤ C) ∧
          (∀ t ∈ Ioo 0 T, nativeDiscPointFactor (g t₀) (g t)) ∧
          letI : MeasurableSpace Y := borel Y
          letI : BorelSpace Y := ⟨rfl⟩
          let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
          let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
          ∃ h, nativeDiscPointLimit g h T ∧
          nativeDiscPointLength d (fun x y => (riemannianEDistOf h x y).toReal) T ∧
          nativeBumpGeometry S T univ ∧
          (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) ∧
          nativeDiscHeatControl S T ∧
          ∃ P, nativeDiscPointHeat S T P ∧ nativeDiscPointCaloric d T P ∧
          nativeDiscPointPeak μ (Module.finrank ℝ F) T P ∧
          ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
            let ν := fun s y => nativeRowMeasure (μ s) (k s y)
            nativeDiscPointFocus S q T ν ∧ nativeDiscPointSpread q d ν T ∧
            let G := fun s y z =>
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscCompletedGap (ν s y) (ν s z)
            let : PseudoMetricSpace Y := h.toPseudoMetricSpace
            nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
            nativeDiscPointRetained (fun y => π (m y)) q h T G

/-- Retain the common Zariski open after fixing all of the physical rows. -/
theorem native_disc_iso_marking_pointretain :
    nativeDiscIsoMarkingPointretainContract 𝒜 := by
  intro l w hw hgen X X' _ _ π _ s' _ _ b _ j _ he hV hn hn'
  obtain ⟨hi, H⟩ := native_disc_iso_marking_pointnormalcurve 𝒜 w hw hgen π s' b j he hV hn hn'
  refine ⟨hi, ?_⟩
  intro Y _ _ pts m N _ _ tar q hq
  obtain ⟨e, heq, hf, hstep⟩ := H pts tar hq
  refine ⟨e, heq, hf, ?_⟩
  intro F _ _ _ _ _ _ _ T t₀ ht g A₀ χ B₀ B₁ φ hr hp ε k hk hR hB
    σ₁ R₁ _ _ _ 𝒞 _ i' _ l₁ v₁ h₁ ha₁ hb₁
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hs := native_disc_marking_pointsections 𝒜 j w hw hgen F m ε fun p =>
    ⟨chartAt F p, k p, IsManifold.chart_mem_maximalAtlas p, mem_chart_source F p, hk p⟩
  obtain ⟨a, d, u, v, ha, hd, hu, hv, hb, hS, hv', hfac, h, hh, hlen, hbm, hslab,
    hctrl, P, hP, hcal, hpeak, K, hK, hfocus, hspread, hlim⟩ :=
    hstep T t₀ ht g A₀ χ B₀ B₁ φ hr hp k hk hR hB 𝒞 i' v₁ h₁ ha₁ hb₁
  refine ⟨a, d, u, v, ha, hd, hu, hv, hb, hS, hv', hfac, h, hh, hlen, hbm, hslab,
    hctrl, P, hP, hcal, hpeak, K, hK, hfocus, hspread, hlim, ?_⟩
  exact native_disc_marking_pointretain π m ε q h T _ hs (ht.1.trans ht.2) hlim

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointretain))

end DifferentialGeometry.PDE.RicciFlow
end
