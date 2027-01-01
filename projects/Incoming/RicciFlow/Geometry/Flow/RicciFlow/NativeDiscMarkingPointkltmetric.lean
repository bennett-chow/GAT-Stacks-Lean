/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltminors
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

/-! # Curvature of the given Hermitian metric on every Cartier patch -/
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

/-- Test curvature in just one Cartier frame at each regular point.
The Hermitian transition relates each weight to the centered one. -/
def nativeDiscPointKltMetric {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ) : Prop :=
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
        ∃ h : (Fin (n + 1) → ℂ) → ℝ, ∀ᶠ w in 𝓝 (Z (a j) g),
          ContDiffAt ℝ ∞ h w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → zX g' ∈ U j → Z (a j) g' = w → h w = S j g') ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ v, ∃ j, zV v ∈ U j ∧
      ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w) ∧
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
          let f := fun y => (1 - r / T) * H v y + r / T * K v y + Φ r y
          let G := Matrix.of fun i j => localDdc f v (eR i) (J v (eR j))
          ∃ w : ℝ, HasDerivAt (fun t => Φ t v) w r ∧
            μ * Real.exp (w / 2) = ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt G.det) ∧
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

/-- A change of frame by a regular unit has zero logarithmic curvature. -/
def nativeDiscMarkingPointkltmetricContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ),
    (∀ v, rV v ≫ sX = 𝟙 _) →
    nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    (nativeDiscPointKltMetric n i p₀ e F z α sX rV χ T H K Φ ↔
      nativeDiscPointKltMinors n i p₀ e F z α sX rV χ T H K Φ)

open private remove_log_unit from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature

variable {X : Scheme.{0}} [IsIntegral X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "IC" => 𝓘(ℂ, F)
local notation "II" => 𝓘(ℝ, F)

private lemma compare_weight {R K : Type} [CommRing R] [Field K]
    (ι : R →+* K) (hi : Function.Injective ι) (ε : R →+* ℂ)
    {d p q : K} (hd : d ≠ 0) {a b u : R} (hb : IsUnit b)
    (ha' : p = ι a * d) (hb' : q = ι b * d) (hu : p = ι u * q)
    {A B G : ℝ} (he : G = ‖ε a‖ ^ 2 * A) (he' : G = ‖ε b‖ ^ 2 * B) :
    B = ‖ε u‖ ^ 2 * A := by
  have h : a = b * u := by
    apply hi
    apply mul_right_cancel₀ hd
    rw [← ha', hu, hb', map_mul]
    ring
  rw [h, map_mul, norm_mul, mul_pow, mul_assoc] at he
  exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hb.map ε).ne_zero))
    (he'.symm.trans he)

omit [FiniteDimensional ℂ F] [IsManifold IC ∞ V] in
private lemma frame_ratio (z : V → X) (ε : ∀ y, X.presheaf.stalk (z y) →+* ℂ)
    (hs : nativeDiscPointSections F z ε)
    (U : X → X.Opens) (d : X → X.functionField) (S : X → V → ℝ)
    (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j v, z v ∈ U j → ∃ a : X.presheaf.stalk (z v), IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk (z v)) X.functionField a * d (z v) ∧
      S (z v) v = ‖ε v a‖ ^ 2 * S j v)
    (v : V) (j k : X) (hj : z v ∈ U j) (hk : z v ∈ U k) :
    ∃ f : V → ℂ, ContMDiffAt IC 𝓘(ℂ) ∞ f v ∧ f v ≠ 0 ∧
      ∀ᶠ y in 𝓝 v, S k y = ‖f y‖ ^ 2 * S j y := by
  obtain ⟨a, ha, ha', -⟩ := ht j v hj
  obtain ⟨b, hb, hb', -⟩ := ht k v hk
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  let u := a * c
  have hu : IsUnit u := ha.mul (isUnit_iff_exists_inv'.mpr ⟨_, hc⟩)
  have he : d j = algebraMap (X.presheaf.stalk (z v)) X.functionField u * d k := by
    rw [ha', hb', ← mul_assoc, ← map_mul, show u * b = a by
      rw [show u = a * c from rfl, mul_assoc, mul_comm c, hc, mul_one]]
  obtain ⟨W, hw, r, hr⟩ := X.presheaf.exists_germ_eq u
  have : Nonempty W := ⟨⟨z v, hw⟩⟩
  obtain ⟨g, -, hg⟩ := hs.1.2 W v hw
  let f := fun y => g y r
  have hf : ContMDiffAt IC 𝓘(ℂ) ∞ f v :=
    hs.2 W v hw r f (Eventually.of_forall fun y hy => hg y hy r)
  have he' : d j = X.germToFunctionField W r * d k := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hw, hr, he]
  refine ⟨f, hf, ?_, ?_⟩
  · change g v r ≠ 0
    rw [hg v hw, hr]
    exact (hu.map (ε v)).ne_zero
  filter_upwards [hs.1.1.continuousAt.eventually (W.isOpen.eventually_mem hw),
    hs.1.1.continuousAt.eventually ((U j).isOpen.eventually_mem hj),
    hs.1.1.continuousAt.eventually ((U k).isOpen.eventually_mem hk)] with y hy hyj hyk
  obtain ⟨a', _, hh, hS⟩ := ht j y hyj
  obtain ⟨b', hunit, hh', hS'⟩ := ht k y hyk
  rw [← X.algebraMap_germ_eq_germToFunctionField hy] at he'
  unfold f
  rw [hg y hy]
  exact compare_weight _ (IsFractionRing.injective _ _) (ε y) (hd _) hunit hh hh' he' hS hS'

private lemma overlap_ddc (v : V) (A B : V → ℝ) (f : V → ℂ)
    (hf : ContMDiffAt IC 𝓘(ℂ) ∞ f v) (hn : f v ≠ 0)
    (hA : ∀ᶠ y in 𝓝 v, 0 < A y)
    (hg : ContDiffAt ℝ ∞ (A ∘ (chartAt F v).symm) (chartAt F v v))
    (he : ∀ᶠ y in 𝓝 v, B y = ‖f y‖ ^ 2 * A y) (u w : TangentSpace II v) :
    localDdc (fun y => Real.log (B y)) v u w = localDdc (fun y => Real.log (A y)) v u w := by
  let c := chartAt F v
  let x := c v
  have hv := mem_chart_source F v
  have hc : c.symm x = v := c.left_inv hv
  have ht : Tendsto c.symm (𝓝 x) (𝓝 v) := by
    simpa only [c.left_inv hv] using (c.continuousAt_symm (c.map_source hv)).tendsto
  have h₁ := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) v
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas h₁ (c.map_source hv)
  have hfc : ContMDiffAt IC 𝓘(ℂ) ∞ f (c.symm x) := hc.symm ▸ hf
  have hnc : (f ∘ c.symm) x ≠ 0 := by rw [Function.comp_apply, hc]; exact hn
  have hp : 0 < (A ∘ c.symm) x := (ht.eventually hA).self_of_nhds
  rw [localDdc_eq_modelDdc, localDdc_eq_modelDdc]
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  apply remove_log_unit (Real.log ∘ B ∘ c.symm) (Real.log ∘ A ∘ c.symm)
    (f ∘ c.symm) x 1 0 ((hg.log hp.ne').of_le (by simp)) (hfc.comp x h₂).contDiffAt hnc
  filter_upwards [ht.eventually he, ht.eventually hA,
    ht.eventually (hf.continuousAt.eventually_ne hn)] with y hy hy' hfy
  simp only [Function.comp_apply, hy, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfy))
    hy'.ne', one_mul, add_zero]
  exact add_comm _ _

/-- Compare the two weights on an actual open germ before differentiating.
The logarithm of the squared unit norm contributes zero in both slots. -/
theorem native_disc_marking_pointkltmetric : nativeDiscMarkingPointkltmetricContract := by
  classical
  intro M _ _ X _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K Φ hr hs
  constructor
  swap
  · rintro ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, hp, hμ, hX, hdiv⟩
    exact ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht,
      fun v => ⟨_, (hd _).1, (hp _ v (hd _).1).1⟩,
      fun j v h => (hp j v h).2, hμ, hX, hdiv⟩
  rintro ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, hχ, hp, hμ, hX, hdiv⟩
  refine ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, ?_, hμ, hX, hdiv⟩
  intro j v hj
  refine ⟨?_, hp j v hj⟩
  obtain ⟨k, hk, he⟩ := hχ v
  let m := fun y => rV y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (rV y)
  let A := fun j y => S j (rV y)
  obtain ⟨f, hf, hn, hw⟩ := frame_ratio m ε hs U d A (fun j => (hd j).2) hp v j k hj hk
  have hu : ∀ᶠ y in 𝓝 v, m y ∈ U j :=
    hs.1.1.continuousAt.eventually ((U j).isOpen.eventually_mem hj)
  have hpos : ∀ᶠ y in 𝓝 v, 0 < A j y :=
    hu.mono fun y hy => ((hl j).2 (rV y) (hr y) hy).1
  let b : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hb : ∀ l, b l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let B := Proj.basicOpen (gradeℂ n) (b (a j))
  let q := fun l => Away.isLocalizationElem (hb (a j)) (hb l)
  let Z := fun y l => nativeDiscPatchEval (gradeℂ n) i m ε (b (a j)) (q l) y
  have hZ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ Z v := by
    apply contMDiffAt_pi_space.mpr
    intro l
    apply hs.2 (i ⁻¹ᵁ B) v ((hl j).1 hj)
      (i.app B (Proj.awayToSection (gradeℂ n) (b (a j)) (q l)))
    exact Eventually.of_forall fun _ hy => dite_eq_left hy
  obtain ⟨g, hg⟩ := ((hl j).2 (rV v) (hr v) hj).2
  let c := chartAt F v
  have hv := mem_chart_source F v
  have hcv := c.left_inv hv
  have h₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) v
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas h₁ (c.map_source hv)
  have h₃ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ Z (c.symm (c v)) := by
    rw [hcv]
    exact hZ
  have h₄ : ContDiffAt ℝ ∞ (Z ∘ c.symm) (c v) :=
    (h₃.comp (c v) h₂).contDiffAt.restrict_scalars ℝ
  have h₅ : ContDiffAt ℝ ∞ g ((Z ∘ c.symm) (c v)) := by
    rw [Function.comp_apply, hcv]
    exact hg.self_of_nhds.1
  have h₆ : Tendsto c.symm (𝓝 (c v)) (𝓝 v) := by
    simpa only [hcv] using (c.continuousAt_symm (c.map_source hv)).tendsto
  have hA : ContDiffAt ℝ ∞ (A j ∘ c.symm) (c v) := by
    apply (h₅.comp (c v) h₄).congr_of_eventuallyEq
    have h₇ : Tendsto (Z ∘ c.symm) (𝓝 (c v)) (𝓝 (Z v)) := hZ.continuousAt.tendsto.comp h₆
    filter_upwards [h₆.eventually hu, h₇.eventually hg] with y hy hy'
    exact (hy'.2 _ (hr _) hy rfl).symm
  intro u w
  exact (he u w).trans (congrArg _ (overlap_ddc v (A j) (A k) f hf hn hpos hA hw u w))

end DifferentialGeometry.PDE.RicciFlow
end
