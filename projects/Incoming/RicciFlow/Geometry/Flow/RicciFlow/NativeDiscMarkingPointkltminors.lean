/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltcoordinates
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

/-! # The affine scalar equation on projective minors -/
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

/-- It suffices to test the given equation on the finitely many minors of the
fixed projective embedding, with the chosen Cartier equation at the point. -/
def nativeDiscPointKltMinors {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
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
    (∀ j v, zV v ∈ U j →
      (∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w) ∧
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

/-- The finite tests are equivalent to the local scalar equation.
Their nonsingular minors are supplied by the projective immersion itself. -/
def nativeDiscMarkingPointkltminorsContract : Prop :=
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
    IsProper sX → (∀ v, rV v ≫ sX = 𝟙 _) →
    (∀ v, IsRegularLocalRing (X.presheaf.stalk (rV v (IsLocalRing.closedPoint ℂ)))) →
    nativeDiscPointHeight sX (Module.finrank ℂ F) →
    let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
    let ev := fun v => nativeDiscPointEvaluation (rV v)
    let Y₀ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hY : ∀ k, Y₀ k ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    nativeDiscPointImmersion (gradeℂ n) i Y₀ hY F zV ev →
    nativeDiscPointSections F zV ev →
    nativeDiscPointJacRatio sX → nativeDiscPointStalkJets sX F rV →
    (nativeDiscPointKltMinors n i p₀ e F z α sX rV χ T H K Φ ↔
      nativeDiscPointKltCoordinates n i p₀ e F z α sX rV χ T H K Φ)

open private pick_rows from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointminors
open private frame_center from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointwedge
open private component_jet from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalkjets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "IC" => 𝓘(ℂ, F)
local notation "VC" m:arg => 𝓘(ℂ, Fin m → ℂ)

private lemma minor_at {m l : ℕ} (E : Module.Basis (Fin m) ℂ F) (v : V)
    (Z : V → Fin l → ℂ) (hd : ContMDiffAt IC (VC l) ∞ Z v)
    (hi : Function.Injective (fderiv ℂ (Z ∘ (chartAt F v).symm) (chartAt F v v))) :
    ∃ k : Fin m → Fin l, let ψ := fun y : V => fun i => Z y (k i)
      ((Pi.basisFun ℂ (Fin m)).det.compLinearMap
        (mfderiv IC (VC m) ψ v : F →L[ℂ] (Fin m → ℂ)).toLinearMap) E ≠ 0 := by
  let c := chartAt F v
  let L : F →ₗ[ℂ] (Fin l → ℂ) := (mfderiv IC (VC l) Z v : F →L[ℂ] (Fin l → ℂ)).toLinearMap
  have hp := mem_chart_source F v
  have he := c.left_inv hp
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) v
  have h₁ : ContMDiffAt IC (VC l) ∞ Z (c.symm (c v)) := by rw [he]; exact hd
  have h₂ := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hp))
  have hh := mfderiv_comp (c v) (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
  have hl : (mfderiv IC IC c.symm (c v) : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F :=
    frame_center v
  rw [mfderiv_eq_fderiv, hl, he] at hh
  have hL : Function.Injective L := by
    change Function.Injective (fderiv ℂ (Z ∘ c.symm) (c v)) at hi
    have hf (x : F) : fderiv ℂ (Z ∘ c.symm) (c v) x = L x := DFunLike.congr_fun hh x
    exact fun _ _ h => hi ((hf _).trans (h.trans (hf _).symm))
  let P := Pi.basisFun ℂ (Fin l)
  let A := LinearMap.toMatrix E P L
  have hr : A.rank = m := by
    rw [Matrix.rank_eq_finrank_range_toLin A P E, show Matrix.toLin E P A = L from
      Matrix.toLin_toMatrix E P L,
      LinearMap.finrank_range_of_inj hL, Module.finrank_eq_card_basis E, Fintype.card_fin]
  obtain ⟨k, hk⟩ := pick_rows A hr
  let ψ := fun y : V => fun i => Z y (k i)
  have hψ : ContMDiffAt IC (VC m) ∞ ψ v :=
    contMDiffAt_pi_space.mpr fun i => contMDiffAt_pi_space.mp hd (k i)
  let D := (mfderiv IC (VC m) ψ v : F →L[ℂ] (Fin m → ℂ))
  have heq : (Matrix.of fun j => D (E j)).transpose = A.submatrix k id := by
    ext i j
    change D (E j) i = A (k i) j
    rw [show A (k i) j = L (E j) (k i) by simp [A, P, LinearMap.toMatrix_apply]]
    exact (component_jet v ψ hψ i (E j)).symm.trans (component_jet v Z hd (k i) (E j))
  refine ⟨k, ?_⟩
  refine ne_of_eq_of_ne (Pi.basisFun_det_apply (fun j => D (E j))) ?_
  rw [← Matrix.det_transpose, heq, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hk

private lemma centered_factor {R K : Type} [CommRing R] [Field K]
    (ι : R →+* K) (ε : R →+* ℂ) {a u : R} (ha : IsUnit a) (hu : IsUnit u)
    {D₀ D₁ d : K} {J₀ J₁ : ℂ} (hD : D₁ = ι a * D₀) (hJ : J₁ = ε a * J₀)
    (ℓ : ℕ) (he : ι u = D₁⁻¹ ^ ℓ / d) :
    ∃ w : R, IsUnit w ∧ ι w = D₀⁻¹ ^ ℓ / d ∧ ε w * J₀ ^ ℓ = ε u * J₁ ^ ℓ := by
  refine ⟨a ^ ℓ * u, (ha.pow ℓ).mul hu, ?_, ?_⟩
  · rw [map_mul, map_pow, he, hD, mul_inv, mul_pow, inv_pow, ← mul_div_assoc,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ha.map ι).ne_zero), one_mul]
  rw [map_mul, map_pow, hJ, mul_pow]
  ring

/-- A full-rank tuple exists at each point. Conversely, every full-rank
projective tuple gives the same scalar density by the two Jacobian formulas. -/
theorem native_disc_marking_pointkltminors : nativeDiscMarkingPointkltminorsContract := by
  classical
  intro M _ _ X _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K Φ
    hx hr hreg hdim zV ev Y₀ hY himm hsec hj hjet
  let I := Fin (Module.finrank ℂ F)
  let W := fun b => Proj.basicOpen (gradeℂ n) (Y₀ b)
  let s := fun b l => i.app (W b) (Proj.awayToSection (gradeℂ n) (Y₀ b)
    (Away.isLocalizationElem (hY b) (hY l)))
  let Z := fun b y l => nativeDiscPatchEval (gradeℂ n) i zV ev (Y₀ b)
    (Away.isLocalizationElem (hY b) (hY l)) y
  have he (b l) (y : V) (hy : zV y ∈ i ⁻¹ᵁ W b) : Z b y l =
      ev y (X.presheaf.germ (i ⁻¹ᵁ W b) (zV y) hy (s b l)) := by
    change i (zV y) ∈ Proj.basicOpen (gradeℂ n) (Y₀ b) at hy
    exact dite_eq_left hy
  have hv (v : V) (b) (hb : zV v ∈ i ⁻¹ᵁ W b) (k : I → Fin (n + 1)) :
      ∀ᶠ y in 𝓝 v, ∃ hy : zV y ∈ i ⁻¹ᵁ W b, ∀ l, Z b y (k l) =
        ev y (X.presheaf.germ (i ⁻¹ᵁ W b) (zV y) hy (s b (k l))) := by
    filter_upwards [hsec.1.1.continuousAt.eventually ((i ⁻¹ᵁ W b).isOpen.eventually_mem hb)]
      with y hy
    exact ⟨hy, fun l => he b (k l) y hy⟩
  constructor
  · rintro ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, hp, hμ, hX, hdiv⟩
    refine ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, hp, ?_, hX, hdiv⟩
    intro v
    obtain ⟨b, hb, hi⟩ := himm v
    have h : zV v ∈ i ⁻¹ᵁ W b := by
      have h₀ : zV ((chartAt F v).symm (chartAt F v v)) ∈ i ⁻¹ᵁ W b := hb.1.self_of_nhds
      rwa [(chartAt F v).left_inv (mem_chart_source F v)] at h₀
    have hm : ContMDiffAt 𝓘(ℂ, F) (VC (n + 1)) ∞ (Z b) v :=
      contMDiffAt_pi_space.mpr fun l => hsec.2 _ v h (s b l) (fun y => Z b y l)
        (Eventually.of_forall (he b l))
    obtain ⟨k, hk⟩ := minor_at E v (Z b) hm hi
    exact ⟨i ⁻¹ᵁ W b, h, s b ∘ k, (fun y l => Z b y (k l)), hv v b h k, hk,
      zV v, (hd _).1, hμ v b h k hk⟩
  intro h
  have hku := native_disc_marking_pointkltcoordinates n i p₀ e F z α sX rV χ T H K Φ
    hx hr hreg hdim hsec.1 hj hjet h
  obtain ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, hp, hcenter, hX, hdiv⟩ := hku
  refine ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, hp, ?_, hX, hdiv⟩
  intro v b hb k _ _ _ _ _ _ hnon u hu heq
  let p : ptsℂ sX := ⟨rV v, hr v⟩
  let m := zV v
  let R := X.presheaf.stalk m
  let ε := ev v
  obtain ⟨W₀, hw, s₀, ψ, hmax, hψ, hμ⟩ := hcenter v
  obtain ⟨D, hsum, hmul, hcst, -, hcoll⟩ := hjet v
  let t : I → R := fun l => X.presheaf.germ W₀ m hw (s₀ l)
  let t' : I → R := fun l => X.presheaf.germ (i ⁻¹ᵁ W b) m hb (s b (k l))
  let f : I → R → ℂ := fun j r => D r (E j)
  obtain ⟨a', hD, htest⟩ := hj p (Module.finrank ℂ F) Q t hmax t'
  have hadd (j : I) (v w : R) : f j (v + w) = f j v + f j w :=
    DFunLike.congr_fun (hsum v w) (E j)
  have hprod (j : I) (v w : R) : f j (v * w) = ε v * f j w + ε w * f j v :=
    DFunLike.congr_fun (hmul v w) (E j)
  have ha := htest f hadd hprod (fun j z => DFunLike.congr_fun (hcst z) (E j))
  have hj₁ := hcoll _ W₀ hw s₀ ψ hψ E
  have hj₂ := hcoll _ (i ⁻¹ᵁ W b) hb (fun l => s b (k l)) (fun y l => Z b y (k l)) (hv v b hb k) E
  obtain ⟨ha', -, -⟩ := ha.2 (fun he => hnon (hj₂.trans he))
  obtain ⟨w, hw₁, hw₂, hdet⟩ := centered_factor (algebraMap R X.functionField) ε ha' hu
    hD ha.1 ℓ heq
  dsimp only [f, t, t'] at hdet
  rw [← hj₁, ← hj₂] at hdet
  dsimp only
  intro r hr'
  obtain ⟨v₀, hv₀, hv₁⟩ := hμ w hw₁ hw₂ r hr'
  refine ⟨v₀, hv₀, ?_⟩
  erw [← hdet]
  exact hv₁

end DifferentialGeometry.PDE.RicciFlow
end
