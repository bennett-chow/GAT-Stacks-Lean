/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltpath
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcharttrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointminors
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalkjets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Global affine primitives on the singular source -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Smooth ambient germs for both reference changes on the entire
source, in the same projective charts as the Hermitian weights. -/
def nativeDiscPointKltPrimitives {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (φ : ℝ → V → ℝ)
    (A₀ B₀ : (Sℂ ⟶ X) → ℝ) : Prop :=
  let A := A₀ ∘ rV
  let B := B₀ ∘ rV
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |φ t x| ≤ C) ∧
  let f := fun t x y => (1 - t / T) * (H x y - A y) +
    t / T * (K x y - (A y + T * B y)) + φ t y
  (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, F) x, u ≠ 0 →
    0 < localDdc (f t x) x u (J x u)) ∧
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let zX := fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let Y₀ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hY : ∀ k, Y₀ k ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun a g l => nativeDiscPatchEval (gradeℂ n) i zX
    (fun g => nativeDiscPointEvaluation g) (Y₀ a)
    (Away.isLocalizationElem (hY a) (hY l)) g
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (a : X → Fin (n + 1)) (S : X → (Sℂ ⟶ X) → ℝ),
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    0 < C ∧
    (∀ j, U j ≤ i ⁻¹ᵁ Proj.basicOpen (gradeℂ n) (Y₀ (a j)) ∧
      ∀ g, g ≫ sX = 𝟙 _ → zX g ∈ U j → 0 < S j g ∧
        ∃ h g₀ f : (Fin (n + 1) → ℂ) → ℝ, ∀ᶠ w in 𝓝 (Z (a j) g),
          ContDiffAt ℝ ∞ h w ∧ ContDiffAt ℝ ∞ g₀ w ∧ ContDiffAt ℝ ∞ f w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → zX g' ∈ U j → Z (a j) g' = w →
            h w = S j g' ∧ g₀ w = A₀ g' ∧ f w = B₀ g') ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ v, ∃ j, zV v ∈ U j ∧
      ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w +
          localDdc B v u w) ∧
    (∀ j v, zV v ∈ U j →
      ∃ a : X.presheaf.stalk (zV v), IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk (zV v)) X.functionField a * d (zV v) ∧
        S (zV v) (rV v) = ‖nativeDiscPointEvaluation (rV v) a‖ ^ 2 * S j (rV v)) ∧
    (∀ v b, ∀ hb : zV v ∈ i ⁻¹ᵁ Proj.basicOpen (gradeℂ n) (Y₀ b), ∀ k : I → Fin (n + 1),
      let W := Proj.basicOpen (gradeℂ n) (Y₀ b)
      let s := fun l => i.app W (Proj.awayToSection (gradeℂ n) (Y₀ b)
        (Away.isLocalizationElem (hY b) (hY (k l))))
      let g := fun l => X.presheaf.germ (i ⁻¹ᵁ W) (zV v) hb (s l)
      let ψ := fun y : V => fun l => Z b (rV y) (k l)
      let A := (Pi.basisFun ℂ I).det.compLinearMap
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
      let t := fun l => algebraMap (X.presheaf.stalk (zV v)) X.functionField (g l)
      A E ≠ 0 → ∀ u : X.presheaf.stalk (zV v), IsUnit u →
        algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d (zV v) →
        let σ := nativeDiscPointEvaluation (rV v) u
        let μ := C * (‖σ * A E ^ ℓ‖ ^ 2 / S (zV v) (rV v)) ^ (1 / (ℓ : ℝ))
        let eR := complexRealBasis E
        ∀ r ∈ Ioo 0 T,
          let G := Matrix.of fun i j => localDdc (f r v) v (eR i) (J v (eR j))
          ∃ w : ℝ, HasDerivAt (fun t => φ t v) w r ∧
            μ * Real.exp (w / 2) =
              ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt G.det) ∧
    (∀ x : X, Order.coheight x = 1 →
      let A := X.presheaf.stalk x
      let δx := fun u : I → A => Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (algebraMap A X.functionField (u l))
      ∃ g : X.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord (X := X) g⁻¹ x = (Scheme.ord (X := X) (d x) x : ℝ)) ∧
  ∀ x : M, Order.coheight x = 1 →
    let A := M.presheaf.stalk x
    let δx := fun u : I → A => e (Q.det fun l => KaehlerDifferential.D ℂ X.functionField
      (e.symm (algebraMap A M.functionField (u l))))
    ∃ g : M.functionField, g ≠ 0 ∧
      Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
      (ℓ : ℝ) * Scheme.ord (X := M) g⁻¹ x =
        (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
          ℓ * ∑ j, Set.indicator {z j} (fun _ => α j) x

/-- Restrict the global smooth corrections to the regular locus, and
control them everywhere by passing to a compact surjective cover. -/
def nativeDiscMarkingPointkltprimitivesContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (φ : ℝ → V → ℝ)
    (A₀ B₀ : (Sℂ ⟶ X) → ℝ),
    (∀ v, rV v ≫ sX = 𝟙 _) →
    nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
      (P : Y → (Sℂ ⟶ X)), (∀ y, P y ≫ sX = 𝟙 _) →
    (∀ g, g ≫ sX = 𝟙 _ → ∃ y, P y = g) →
    nativeDiscPointSections F (fun y => P y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y)) →
    nativeDiscPointKltPrimitives n i p₀ e F z α sX rV χ T H K φ A₀ B₀ →
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (A₀ ∘ P) ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (B₀ ∘ P) ∧
    ∃ L : ℝ, 0 ≤ L ∧ (∀ g, g ≫ sX = 𝟙 _ → |A₀ g| ≤ L ∧ |B₀ g| ≤ L) ∧
      nativeDiscPointKltPath n i p₀ e F z α sX rV χ T H K φ (A₀ ∘ rV) (B₀ ∘ rV) L

private lemma primitive_pullback {X : Scheme.{0}} (n : ℕ)
    (i : X ⟶ Proj (gradeℂ n)) (sX : X ⟶ Sℂ) (A : (Sℂ ⟶ X) → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] (P : Y → (Sℂ ⟶ X))
    (hr : ∀ y, P y ≫ sX = 𝟙 _)
    (hs : nativeDiscPointSections F (fun y => P y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y))) :
    let z := fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ)
    let b : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hb : ∀ l, b l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    let Z := fun j g l => nativeDiscPatchEval (gradeℂ n) i z
      (fun g => nativeDiscPointEvaluation g) (b j) (Away.isLocalizationElem (hb j) (hb l)) g
    (∀ g, g ≫ sX = 𝟙 _ → ∃ (U : X.Opens) (j : Fin (n + 1)) (f : (Fin (n + 1) → ℂ) → ℝ),
      z g ∈ U ∧ U ≤ i ⁻¹ᵁ Proj.basicOpen (gradeℂ n) (b j) ∧
        ∀ᶠ w in 𝓝 (Z j g), ContDiffAt ℝ ∞ f w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → z g' ∈ U → Z j g' = w → f w = A g') →
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (A ∘ P) := by
  intro z b hb Z h y
  obtain ⟨U, j, f, hy, hj, hf⟩ := h (P y) (hr y)
  let W := Proj.basicOpen (gradeℂ n) (b j)
  have ht : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ (Z j ∘ P) y := by
    apply contMDiffAt_pi_space.mpr
    intro l
    let q := Away.isLocalizationElem (hb j) (hb l)
    apply hs.2 (i ⁻¹ᵁ W) y (hj hy) (i.app W (Proj.awayToSection (gradeℂ n) (b j) q))
    exact Eventually.of_forall fun _ h' => dite_eq_left h'
  have ht' : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (Z j ∘ P) y := by
    rw [contMDiffAt_iff] at ht ⊢
    refine ⟨ht.1, ?_⟩
    simpa only [mfld_simps] using ht.2.restrict_scalars ℝ
  apply (hf.self_of_nhds.1.contMDiffAt.comp y ht').congr_of_eventuallyEq
  filter_upwards [hs.1.1.continuousAt.eventually (U.isOpen.eventually_mem hy),
    ht.continuousAt.eventually hf] with w hw hw'
  exact (hw'.2 _ (hr w) hw rfl).symm

/-- Both corrections are smooth along the regular locus and on the compact
cover. The latter supplies a single bound even at the missing points. -/
theorem native_disc_marking_pointkltprimitives :
    nativeDiscMarkingPointkltprimitivesContract := by
  classical
  intro M _ _ X _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K φ A B hr hs
    Y _ _ _ P hp hsurj hy h
  obtain ⟨hφ, hslab, hpos, Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht,
    hχ, hu, hμ, hX, hdiv⟩ := h
  let m := fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let b : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hb : ∀ l, b l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun j g l => nativeDiscPatchEval (gradeℂ n) i m
    (fun g => nativeDiscPointEvaluation g) (b j) (Away.isLocalizationElem (hb j) (hb l)) g
  let germ := fun D : (Sℂ ⟶ X) → ℝ =>
    ∀ g, g ≫ sX = 𝟙 _ → ∃ (U : X.Opens) (j : Fin (n + 1)) (f : (Fin (n + 1) → ℂ) → ℝ),
      m g ∈ U ∧ U ≤ i ⁻¹ᵁ Proj.basicOpen (gradeℂ n) (b j) ∧
        ∀ᶠ w in 𝓝 (Z j g), ContDiffAt ℝ ∞ f w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → m g' ∈ U → Z j g' = w → f w = D g'
  have hA : germ A := by
    intro g hg
    obtain ⟨-, f₀, f, f₁, hf⟩ := (hl (m g)).2 g hg (hd _).1
    refine ⟨U (m g), a (m g), f, (hd _).1, (hl _).1, ?_⟩
    exact hf.mono fun _ hw => ⟨hw.2.1, fun g' ha hb he => (hw.2.2.2 g' ha hb he).2.1⟩
  have hB : germ B := by
    intro g hg
    obtain ⟨-, f₀, f₁, f, hf⟩ := (hl (m g)).2 g hg (hd _).1
    refine ⟨U (m g), a (m g), f, (hd _).1, (hl _).1, ?_⟩
    exact hf.mono fun _ hw => ⟨hw.2.2.1, fun g' ha hb he => (hw.2.2.2 g' ha hb he).2.2⟩
  have ha := primitive_pullback n i sX A P hp hy hA
  have hb' := primitive_pullback n i sX B P hp hy hB
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image
    (ha.continuous.abs.max hb'.continuous.abs).continuousOn
  have hbound (g) (hg : g ≫ sX = 𝟙 _) : |A g| ≤ max L 0 ∧ |B g| ≤ max L 0 := by
    obtain ⟨y, rfl⟩ := hsurj g hg
    exact max_le_iff.mp ((hL (mem_image_of_mem _ (mem_univ y))).trans (le_max_left _ _))
  refine ⟨ha, hb', max L 0, le_max_right _ _, hbound,
    primitive_pullback n i sX A rV hr hs hA, primitive_pullback n i sX B rV hr hs hB,
    le_max_right _ _, fun v => hbound _ (hr v), hφ, hslab, hpos, Q, E, ℓ, U, d, C, a, S,
    B, rfl, hc, ?_, hℓ, hd, ht, hχ, hu, hμ, hX, hdiv⟩
  intro j
  refine ⟨(hl j).1, ?_⟩
  intro g hg hj
  obtain ⟨hpos, f, f₀, f₁, hf⟩ := (hl j).2 g hg hj
  refine ⟨hpos, f, f₁, ?_⟩
  filter_upwards [hf] with w hw
  refine ⟨hw.1, hw.2.2.1, ?_⟩
  intro g' ha hb he
  obtain ⟨h₀, -, h₁⟩ := hw.2.2.2 g' ha hb he
  exact ⟨h₀, h₁⟩

end DifferentialGeometry.PDE.RicciFlow
end
