/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfieldframe
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Ambient Hermitian norms and the common density normalization -/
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

open Classical in
/-- Positive squared norms of Cartier frames in regular functions on X.
Only the regular formula uses a differential. The constant C accommodates
the fixed normalization of the physical volume. -/
def nativeDiscPointHermitian {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (D : V → ℝ) : Prop :=
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (a : X.functionField) (e : X.functionField ≃+* M.functionField)
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (N : X → ℕ) (b : ∀ j, Fin (N j) → Γ(X, U j))
      (h : ∀ j, (Fin (N j) → ℂ) → ℝ),
    let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
    let q := fun j g (hg : x g ∈ U j) i =>
      nativeDiscPointEvaluation g (X.presheaf.germ (U j) (x g) hg (b j i))
    let S := fun j g => if hg : x g ∈ U j then h j (q j g hg) else 1
    let R := fun t : I → X.functionField =>
      a / Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i))
    0 < C ∧
    (∀ j g, g ≫ sX = 𝟙 _ → ∀ hg : x g ∈ U j,
      ContDiffAt ℝ ∞ (h j) (q j g hg) ∧ 0 < h j (q j g hg)) ∧
    a ≠ 0 ∧ 0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
    (∀ j v, zV v ∈ U j →
      (∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w) ∧
      ∀ (W : X.Opens) (hW : zV v ∈ W) (s : I → Γ(X, W)) (ψ : V → I → ℂ),
        (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
          nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) →
        let A := (Pi.basisFun ℂ I).det.compLinearMap
          (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
        A ≠ 0 →
        let t := fun i => algebraMap (X.presheaf.stalk (zV v)) X.functionField
          (X.presheaf.germ W (zV v) hW (s i))
        ∀ u : X.presheaf.stalk (zV v), IsUnit u →
          algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d j →
          let σ := nativeDiscPointEvaluation (rV v) u
          D v = C * (‖σ * A E ^ ℓ‖ ^ 2 / S j (rV v)) ^ (1 / (ℓ : ℝ))) ∧
  ∀ p : Y, ∃ (L : M.Opens) (j : X) (b : I → Γ(M, L)) (hp : m p ∈ L),
    let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField
      (M.presheaf.germ L (m p) hp (b i)))
    L ≤ p₀ ⁻¹ᵁ U j ∧ R t ≠ 0 ∧
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) =
      Ideal.span (Set.range fun i => M.presheaf.germ L (m p) hp (b i)) ∧
    ∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) (e (R t)) x = K x

/-- Recover the regular and resolution log weights from the same norm.
Smoothness of the metric is tested on ambient functions on the source. -/
def nativeDiscMarkingPointhermitianContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ),
    let m := fun y => P y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (P y)
    ∀ {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (χ : Form F V 2) (D : V → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ)),
    nativeDiscPointSections F m ε →
    (∀ y, P y ≫ p₀ ≫ sX = 𝟙 _) → (∀ v, rV v ≫ sX = 𝟙 _) →
    nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    nativeDiscPointHermitian p₀ F P z α sX rV χ D →
    nativeDiscPointFieldFrame p₀ F P z α sX rV χ D

variable {M X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

private lemma hermitian_pull (p : M ⟶ X) (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    (hs : nativeDiscPointSections F (fun y => P y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y))) :
    nativeDiscPointSections F (fun y => (P y ≫ p) (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y ≫ p)) := by
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  have h (U : X.Opens) (y : Y) (hy : p (m y) ∈ U) (s : Γ(X, U)) :
      nativeDiscPointEvaluation (P y ≫ p) (X.presheaf.germ U _ hy s) =
        nativeDiscPointEvaluation (P y) (M.presheaf.germ _ (m y) hy (p.app U s)) := by
    rw [← p.germ_stalkMap_apply U (m y) hy s]
    exact ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (P y) p) _
  refine ⟨⟨p.continuous.comp hs.1.1, ?_⟩, ?_⟩
  · intro U y hy
    obtain ⟨g, hg, he⟩ := hs.1.2 (p ⁻¹ᵁ U) y hy
    refine ⟨fun y => (g y).comp (p.app U).hom, fun s => hg (p.app U s), ?_⟩
    exact fun t ht s => (he t ht (p.app U s)).trans (h U t ht s).symm
  · intro U y hy s f hf
    refine hs.2 (p ⁻¹ᵁ U) y hy (p.app U s) f ?_
    filter_upwards [hf] with t ht ht'
    exact (ht ht').trans (h U t ht' s)

open Classical in
private lemma hermitian_norm (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ X)) (hp : ∀ y, P y ≫ sX = 𝟙 _)
    (hs : nativeDiscPointSections F (fun y => P y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y)))
    (U : X.Opens) {n : ℕ} (b : Fin n → Γ(X, U)) (h : (Fin n → ℂ) → ℝ)
    (c C : ℝ) :
    let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
    let q := fun g (hg : x g ∈ U) i =>
      nativeDiscPointEvaluation g (X.presheaf.germ U (x g) hg (b i))
    let S := fun g => if hg : x g ∈ U then h (q g hg) else 1
    (∀ g, g ≫ sX = 𝟙 _ → ∀ hg : x g ∈ U,
      ContDiffAt ℝ ∞ h (q g hg) ∧ 0 < h (q g hg)) →
    ∀ y, x (P y) ∈ U → 0 < S (P y) ∧
      ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun a => c * Real.log (S (P a)) + C) t := by
  intro x q S hh y hy
  have hn := hs.1.1.continuousAt.eventually (U.isOpen.eventually_mem hy)
  refine ⟨by simpa only [S, dite_eq_left hy] using (hh _ (hp y) hy).2, ?_⟩
  filter_upwards [hn] with t ht
  obtain ⟨g, -, hg⟩ := hs.1.2 U t ht
  let Z := fun w i => g w (b i)
  have hZ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) ∞ Z t :=
    contMDiffAt_pi_space.mpr fun i => hs.2 U t ht (b i) _
      (Eventually.of_forall fun w hw => hg w hw _)
  have hr : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℂ) ∞ Z t := by
    rw [contMDiffAt_iff] at hZ ⊢
    refine ⟨hZ.1, ?_⟩
    simpa only [mfld_simps] using hZ.2.restrict_scalars ℝ
  have hq (w) (hw : x (P w) ∈ U) : Z w = q (P w) hw := funext fun i => hg w hw (b i)
  have hs' : (fun w => S (P w)) =ᶠ[𝓝 t] h ∘ Z := by
    filter_upwards [hs.1.1.continuousAt.eventually (U.isOpen.eventually_mem ht)] with w hw
    change x (P w) ∈ U at hw
    simp only [S, dite_eq_left hw, Function.comp_apply, hq w hw]
  obtain ⟨hd, hpos⟩ := hh (P t) (hp t) ht
  rw [← hq t ht] at hd hpos
  have hlog := (Real.contDiffAt_log.mpr hpos.ne').contMDiffAt.comp t (hd.contMDiffAt.comp t hr)
  have hlog' : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun w => Real.log (S (P w))) t :=
    hlog.congr_of_eventuallyEq (hs'.fun_comp Real.log)
  exact (contMDiffAt_const.mul hlog').add contMDiffAt_const

private lemma hermitian_scale (C h a : ℝ) (z : ℂ) (hc : 0 < C) (hh : 0 < h) :
    C * (‖z‖ ^ 2 / h) ^ a = Real.exp (-a * Real.log h + Real.log C) * (‖z‖ ^ 2) ^ a := by
  rw [Real.div_rpow (sq_nonneg _) hh.le, Real.rpow_def_of_pos hh, Real.exp_add,
    Real.exp_log hc, neg_mul, Real.exp_neg, mul_comm (Real.log h) a]
  ring

/-- The norm is first evaluated through the scheme morphism. The logarithm
and the reciprocal power use the same positive value on both spaces. -/
theorem native_disc_marking_pointhermitian : nativeDiscMarkingPointhermitianContract := by
  classical
  intro M _ _ X _ p₀ F _ _ _ Y _ _ _ P δ _ z α m ε V _ _ _ rV χ D sX hs hP hr hV h
  obtain ⟨Q, a, e, E, ℓ, K, U, d, C, N, b, B, hc, hB, ha, hℓ, hu, ht, he,
    hdisc, hreg, hloc⟩ := h
  let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let q := fun j g (hg : x g ∈ U j) i =>
    nativeDiscPointEvaluation g (X.presheaf.germ (U j) (x g) hg (b j i))
  let S := fun j g => if hg : x g ∈ U j then B j (q j g hg) else 1
  let c := -(1 / (ℓ : ℝ))
  let H := fun j v => c * Real.log (S j (rV v)) + Real.log C
  refine ⟨Q, a, e, E, ℓ, K, U, d, H, ha, hℓ, hu, ht, he, hdisc, ?_, ?_⟩
  · intro j v hv
    obtain ⟨hpos, hsm⟩ := hermitian_norm sX rV hr hV (U j) (b j) (B j) c (Real.log C)
      (hB j) v hv
    obtain ⟨hχ, hD⟩ := hreg j v hv
    refine ⟨hsm, ?_, ?_⟩
    · intro u w
      rw [hχ]
      unfold H
      rw [localDdc_add_const, localDdc_const_mul]
      unfold c
      ring
    intro W hW s ψ hψ A hA t u hu' hratio σ
    exact (hD W hW s ψ hψ hA u hu' hratio).trans
      (hermitian_scale C (S j (rV v)) (1 / (ℓ : ℝ)) (σ * A E ^ ℓ) hc hpos)
  intro p
  obtain ⟨L, j, t, hl, hL, hn, hm, hk⟩ := hloc p
  let G := fun y => c * Real.log (S j (P y ≫ p₀)) + Real.log C
  refine ⟨L, j, G, t, hl, hL, hn, hm, hk, ?_⟩
  have hp (y) : (P y ≫ p₀) ≫ sX = 𝟙 _ := (Category.assoc _ _ _).trans (hP y)
  have hh := hermitian_norm sX (fun y => P y ≫ p₀) hp (hermitian_pull p₀ P hs) (U j)
    (b j) (B j) c (Real.log C) (hB j) p (hL hl)
  filter_upwards [hh.2] with y hy
  refine ⟨hy, fun v hv => ?_⟩
  unfold H G
  rw [hv]

end DifferentialGeometry.PDE.RicciFlow
end
