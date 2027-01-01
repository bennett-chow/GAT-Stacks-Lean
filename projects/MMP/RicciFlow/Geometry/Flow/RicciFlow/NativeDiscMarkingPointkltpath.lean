/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltbc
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

/-! # The original potential before the affine reference change -/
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

/-- The prescribed equation before replacing the references. The corrections
A and B change the two endpoints by A and A + T B. The old potential
and its own time derivative occur in the scalar law. -/
def nativeDiscPointKltPath {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (φ : ℝ → V → ℝ)
    (A B : V → ℝ) (L : ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ A ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ B ∧
  0 ≤ L ∧ (∀ x, |A x| ≤ L ∧ |B x| ≤ L) ∧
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
      (C : ℝ) (a : X → Fin (n + 1)) (S : X → (Sℂ ⟶ X) → ℝ) (P : (Sℂ ⟶ X) → ℝ),
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    P ∘ rV = B ∧ 0 < C ∧
    (∀ j, U j ≤ i ⁻¹ᵁ Proj.basicOpen (gradeℂ n) (Y₀ (a j)) ∧
      ∀ g, g ≫ sX = 𝟙 _ → zX g ∈ U j → 0 < S j g ∧
        ∃ h B : (Fin (n + 1) → ℂ) → ℝ, ∀ᶠ w in 𝓝 (Z (a j) g),
          ContDiffAt ℝ ∞ h w ∧ ContDiffAt ℝ ∞ B w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → zX g' ∈ U j → Z (a j) g' = w → h w = S j g' ∧ B w = P g') ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ v, ∃ j, zV v ∈ U j ∧
      ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w +
          localDdc (P ∘ rV) v u w) ∧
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

/-- Transfer the supplied flow to the affine gauge including the actual
initial trace on the same charts and the exact equality of local potentials. -/
def nativeDiscMarkingPointkltpathContract : Prop :=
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
    (A B : V → ℝ) (L : ℝ), 0 < T →
    nativeDiscPointKltPath n i p₀ e F z α sX rV χ T H K φ A B L →
    let Φ := fun t y => φ t y - A y - t * B y
    (∀ t x y, (1 - t / T) * (H x y - A y) + t / T * (K x y - (A y + T * B y)) + φ t y =
      (1 - t / T) * H x y + t / T * K x y + Φ t y) ∧
    (letI : MeasurableSpace V := borel V
     ∀ (u : V → ℝ) (c : ℝ), Measurable u → (∀ x, -c ≤ u x) →
      nativeDiscPointChartTrace F φ u →
      Measurable (u - A) ∧ (∀ x, -(c + L) ≤ (u - A) x) ∧ nativeDiscPointChartTrace F Φ (u - A)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) ∧
    (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, F) x, u ≠ 0 →
      0 < localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y) x u (J x u)) ∧
    nativeDiscPointKltBC n i p₀ e F z α sX rV χ T H K Φ

open scoped ENNReal

private local instance {F : Type*} [NormedAddCommGroup F] : MeasurableSpace F := borel F
private local instance {F : Type*} [NormedAddCommGroup F] : BorelSpace F := ⟨rfl⟩

private lemma trace_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (φ : ℝ → V → ℝ) (A B u : V → ℝ) (L : ℝ) (hB : ∀ y, |B y| ≤ L)
    (ht : nativeDiscPointChartTrace F φ u) :
    nativeDiscPointChartTrace F (fun t y => φ t y - A y - t * B y) (u - A) := by
  intro x
  obtain ⟨K, hk, hK, hs, hlim⟩ := ht x
  refine ⟨K, hk, hK, hs, ?_⟩
  let c := extChartAt 𝓘(ℝ, F) x
  let ν := modelHaar (E := F)
  have hsrc : K ⊆ c.source := by
    unfold c
    rwa [extChartAt_source_eq_chartAt_source]
  have hfin : ν (c '' K) ≠ ⊤ :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hsrc)).measure_lt_top.ne
  have hl : Tendsto (fun t : ℝ => ‖t * L‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h.mul_const L).enorm
  have herr := ENNReal.Tendsto.mul_const hl (Or.inr hfin)
  rw [zero_mul] at herr
  have hsum := hlim.add herr
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
  intro t
  change _ ≤ (∫⁻ z in c '' K, ‖φ t (c.symm z) - u (c.symm z)‖ₑ ∂ν) + ‖t * L‖ₑ * ν (c '' K)
  rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
  apply lintegral_mono
  intro z
  let y := c.symm z
  change ‖φ t y - A y - t * B y - (u y - A y)‖ₑ ≤ ‖φ t y - u y‖ₑ + ‖t * L‖ₑ
  rw [show φ t y - A y - t * B y - (u y - A y) = φ t y - u y + -(t * B y) by ring]
  apply (enorm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [enorm_neg, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((hB y).trans (le_abs_self L)) (abs_nonneg t))

private lemma reference_sum (T t H K A B f : ℝ) (hT : 0 < T) :
    (1 - t / T) * (H - A) + t / T * (K - (A + T * B)) + f =
      (1 - t / T) * H + t / T * K + (f - A - t * B) := by
  field_simp
  ring

/-- Changing references leaves the local total potential fixed. The old
speed is recovered by adding the slope back to the new derivative. -/
theorem native_disc_marking_pointkltpath : nativeDiscMarkingPointkltpathContract := by
  classical
  intro M _ _ X _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K φ A B L hT h Φ
  obtain ⟨ha, hb, hL, hbound, hφ, hslab, hpos, Q, E, ℓ, U, d, C, a, S, P, hP, hc, hl,
    hℓ, hd, ht, hχ, hp, hμ, hX, hdiv⟩ := h
  have hsum (t : ℝ) (x : V) :
      (fun y => (1 - t / T) * (H x y - A y) + t / T * (K x y - (A y + T * B y)) + φ t y) =
        fun y => (1 - t / T) * H x y + t / T * K x y + Φ t y :=
    funext fun y => reference_sum T t _ _ _ _ _ hT
  refine ⟨fun t x y => congrFun (hsum t x) y, ?_, ?_, ?_, ?_,
    Q, E, ℓ, U, d, C, a, S, P, hc, hl, hℓ, hd, ht, hχ, hp, ?_, hX, hdiv⟩
  · intro u c hu hu' htrace
    let : MeasurableSpace V := borel V
    have : BorelSpace V := ⟨rfl⟩
    refine ⟨hu.sub ha.continuous.measurable, fun x => ?_,
      trace_change φ A B u L (fun y => (hbound y).2) htrace⟩
    change -(c + L) ≤ u x - A x
    linarith only [hu' x, (le_abs_self _).trans (hbound x).1]
  · exact (hφ.sub (ha.comp contMDiff_snd).contMDiffOn).sub
      (contMDiff_fst.mul (hb.comp contMDiff_snd)).contMDiffOn
  · intro a b ha' hab hb'
    obtain ⟨R, hR⟩ := hslab a b ha' hab hb'
    refine ⟨R + L + b * L, fun t ht' x => ?_⟩
    apply (abs_sub _ _).trans
    apply add_le_add ((abs_sub _ _).trans (add_le_add (hR _ ht' _) (hbound x).1))
    rw [abs_mul, abs_of_pos (ha'.trans_le ht'.1)]
    exact mul_le_mul ht'.2 (hbound x).2 (abs_nonneg _) (ha'.trans_le hab).le
  · intro t hr x u hu
    rw [← hsum]
    exact hpos t hr x u hu
  intro v b hb' k _ _ _ _ _ _ hnon u hu heq
  dsimp only
  intro r hr
  obtain ⟨w, hw, he⟩ := hμ v b hb' k hnon u hu heq r hr
  refine ⟨w - B v, ?_, ?_⟩
  · have hder := (hw.sub_const (A v)).sub ((hasDerivAt_id' r).mul_const (B v))
    rw [one_mul] at hder
    exact hder
  rw [show P (rV v) = B v from congrFun hP v, sub_add_cancel, ← hsum]
  exact he

end DifferentialGeometry.PDE.RicciFlow
end
