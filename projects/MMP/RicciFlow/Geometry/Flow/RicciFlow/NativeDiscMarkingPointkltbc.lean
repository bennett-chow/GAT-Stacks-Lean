/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltmetric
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

/-! # Absorbing the smooth Bott–Chern correction in real Ricci time -/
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

/-- Keep the original Hermitian metric and a smooth global correction
of its curvature. In the supplied affine potential, the old adapted
measure sees the speed plus that correction. -/
def nativeDiscPointKltBC {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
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
      (C : ℝ) (a : X → Fin (n + 1)) (S : X → (Sℂ ⟶ X) → ℝ) (P : (Sℂ ⟶ X) → ℝ),
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    0 < C ∧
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
          let f := fun y => (1 - r / T) * H v y + r / T * K v y + Φ r y
          let G := Matrix.of fun i j => localDdc f v (eR i) (J v (eR j))
          ∃ w : ℝ, HasDerivAt (fun t => Φ t v) w r ∧
            μ * Real.exp ((w + P (rV v)) / 2) =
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

/-- Absorb the global primitive into the squared norms and retain exactly
the unshifted potential and its derivative, in both directions. -/
def nativeDiscMarkingPointkltbcContract : Prop :=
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
    (nativeDiscPointKltBC n i p₀ e F z α sX rV χ T H K Φ ↔
      nativeDiscPointKltMetric n i p₀ e F z α sX rV χ T H K Φ)

open private levi_slots from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature

private lemma corrected_density (C N D P w L : ℝ) (hn : 0 ≤ N) (hd : 0 < D) (hl : 0 < L) :
    C * (N / (D * Real.exp (-L / 2 * P))) ^ (1 / L) * Real.exp (w / 2) =
      C * (N / D) ^ (1 / L) * Real.exp ((w + P) / 2) := by
  have he : -( -L / 2 * P) * (1 / L) = P / 2 := by field_simp
  rw [div_mul_eq_div_div, div_eq_mul_inv (N / D), ← Real.exp_neg,
    Real.mul_rpow (div_nonneg hn hd.le) (Real.exp_pos _).le, ← Real.exp_mul, he,
    add_div, Real.exp_add]
  ring

private lemma corrected_slots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f g : F → ℝ) (x u w : F) (L : ℝ) (hl : 0 < L)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    -2 / L * modelDdc (fun y => f y + -L / 2 * g y) x u w =
      -2 / L * modelDdc f x u w + modelDdc g x u w := by
  obtain ⟨hs, h⟩ := native_disc_affine_levi f g x (-L / 2) 0 hf hg
  simp only [add_zero] at hs h
  have ha : 2 * modelDdc (fun y => f y + -L / 2 * g y) x u w =
      2 * modelDdc f x u w + -L / 2 * (2 * modelDdc g x u w) := by
    rw [levi_slots _ x hs, levi_slots _ x hf, levi_slots _ x hg, h, h, h]
    ring
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [mul_left_comm, ha]
  field_simp
  ring

private lemma corrected_ddc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (v : V) (A B : V → ℝ) (L : ℝ) (hl : 0 < L)
    (hA : ∀ᶠ y in 𝓝 v, 0 < A y)
    (ha : ContDiffAt ℝ ∞ (A ∘ (chartAt F v).symm) (chartAt F v v))
    (hb : ContDiffAt ℝ ∞ (B ∘ (chartAt F v).symm) (chartAt F v v))
    (u w : TangentSpace 𝓘(ℝ, F) v) :
    -2 / L * localDdc (fun y => Real.log (A y * Real.exp (-L / 2 * B y))) v u w =
      -2 / L * localDdc (fun y => Real.log (A y)) v u w + localDdc B v u w := by
  have h : (fun y => Real.log (A y * Real.exp (-L / 2 * B y))) =ᶠ[𝓝 v]
      (fun y => Real.log (A y) + -L / 2 * B y) := by
    filter_upwards [hA] with y hy
    rw [Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp]
  let c := chartAt F v
  have hp : 0 < (A ∘ c.symm) (c v) := by
    rw [Function.comp_apply, c.left_inv (mem_chart_source F v)]
    exact hA.self_of_nhds
  rw [localDdc_congr h, localDdc_eq_modelDdc, localDdc_eq_modelDdc, localDdc_eq_modelDdc]
  exact corrected_slots (Real.log ∘ A ∘ c.symm) (B ∘ c.symm) (c v) u w L hl
    ((ha.log hp.ne').of_le (by simp)) (hb.of_le (by simp))

/-- The new squared norms have a common multiplier. Its negative logarithm
contributes the required exact form, while its reciprocal index power
contributes precisely the positive half-speed correction. -/
theorem native_disc_marking_pointkltbc : nativeDiscMarkingPointkltbcContract := by
  classical
  intro M _ _ X _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K Φ hr hs
  constructor
  swap
  · rintro ⟨Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht, hχ, hp, hμ, hX, hdiv⟩
    refine ⟨Q, E, ℓ, U, d, C, a, S, fun _ => 0, hc, ?_, hℓ, hd, ht, ?_, hp, ?_, hX, hdiv⟩
    · intro j
      refine ⟨(hl j).1, ?_⟩
      intro g hg hj
      obtain ⟨hS, h, hh⟩ := (hl j).2 g hg hj
      exact ⟨hS, h, fun _ => 0, hh.mono fun _ hw => ⟨hw.1, contDiffAt_const,
        fun g' ha hb he => ⟨hw.2 g' ha hb he, rfl⟩⟩⟩
    · intro v
      obtain ⟨j, hj, he⟩ := hχ v
      refine ⟨j, hj, fun u w => ?_⟩
      rw [he]
      exact (add_zero _).symm.trans
        (congrArg (fun t => _ + t) (localDdc_const (E := F) 0 v u w).symm)
    intro v b hb k
    simpa only [add_zero] using hμ v b hb k
  rintro ⟨Q, E, ℓ, U, d, C, a, S, P, hc, hl, hℓ, hd, ht, hχ, hp, hμ, hX, hdiv⟩
  let D := fun j g => S j g * Real.exp (-(ℓ : ℝ) / 2 * P g)
  have hL : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  refine ⟨Q, E, ℓ, U, d, C, a, D, hc, ?_, hℓ, hd, ht, ?_, ?_, ?_, hX, hdiv⟩
  · intro j
    refine ⟨(hl j).1, ?_⟩
    intro g hg hj
    obtain ⟨hS, h, B, hh⟩ := (hl j).2 g hg hj
    refine ⟨mul_pos hS (Real.exp_pos _), fun w => h w * Real.exp (-(ℓ : ℝ) / 2 * B w), ?_⟩
    filter_upwards [hh] with w hw
    refine ⟨hw.1.mul (contDiffAt_const.mul hw.2.1).exp, ?_⟩
    intro g' h₁ h₂ h₃
    obtain ⟨ha, hb⟩ := hw.2.2 g' h₁ h₂ h₃
    rw [ha, hb]
  · intro v
    obtain ⟨j, hj, he⟩ := hχ v
    refine ⟨j, hj, ?_⟩
    let m := fun y => rV y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (rV y)
    let A := fun j y => S j (rV y)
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
    obtain ⟨g, G, hg⟩ := ((hl j).2 (rV v) (hr v) hj).2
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
    have h₅ : ContDiffAt ℝ ∞ g ((Z ∘ c.symm) (c v)) ∧
        ContDiffAt ℝ ∞ G ((Z ∘ c.symm) (c v)) := by
      rw [Function.comp_apply, hcv]
      exact ⟨hg.self_of_nhds.1, hg.self_of_nhds.2.1⟩
    have h₆ : Tendsto c.symm (𝓝 (c v)) (𝓝 v) := by
      simpa only [hcv] using (c.continuousAt_symm (c.map_source hv)).tendsto
    have h₇ : Tendsto (Z ∘ c.symm) (𝓝 (c v)) (𝓝 (Z v)) := hZ.continuousAt.tendsto.comp h₆
    have hA : ContDiffAt ℝ ∞ (A j ∘ c.symm) (c v) := by
      apply (h₅.1.comp (c v) h₄).congr_of_eventuallyEq
      filter_upwards [h₆.eventually hu, h₇.eventually hg] with y hy hy'
      exact (hy'.2.2 _ (hr _) hy rfl).1.symm
    have hB : ContDiffAt ℝ ∞ ((P ∘ rV) ∘ c.symm) (c v) := by
      apply (h₅.2.comp (c v) h₄).congr_of_eventuallyEq
      filter_upwards [h₆.eventually hu, h₇.eventually hg] with y hy hy'
      exact (hy'.2.2 _ (hr _) hy rfl).2.symm
    intro u w
    exact (he u w).trans (corrected_ddc v (A j) (P ∘ rV) _ hL hpos hA hB u w).symm
  · intro j v hj
    obtain ⟨u, hu, he, hw⟩ := hp j v hj
    refine ⟨u, hu, he, ?_⟩
    unfold D
    rw [hw, mul_assoc]
  intro v b hb k _ _ _ _ _ _ hnon u hu heq
  dsimp only
  intro r hr'
  obtain ⟨w, hw, he⟩ := hμ v b hb k hnon u hu heq r hr'
  refine ⟨w, hw, ?_⟩
  have hS := ((hl _).2 (rV v) (hr v) (hd _).1).1
  exact (corrected_density _ _ _ _ _ _ (sq_nonneg _) hS hL).trans he

end DifferentialGeometry.PDE.RicciFlow
end
