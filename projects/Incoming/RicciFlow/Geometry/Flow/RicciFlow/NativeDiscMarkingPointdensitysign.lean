/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Detection of a common density before the scalar evolution -/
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
/-- Use a single normalized pluricanonical ratio for the coordinate tests
at all proper clocks. There is no asserted stationarity of the input family. -/
def nativeDiscPointDensityTests {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (D : ℝ → V → ℝ) : Prop :=
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (N : X → ℕ) (b : ∀ j, Fin (N j) → Γ(X, U j))
      (h : ∀ j, (Fin (N j) → ℂ) → ℝ),
    let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
    let q := fun j g (hg : x g ∈ U j) i =>
      nativeDiscPointEvaluation g (X.presheaf.germ (U j) (x g) hg (b j i))
    let S := fun j g => if hg : x g ∈ U j then h j (q j g hg) else 1
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    0 < C ∧
    (∀ j g, g ≫ sX = 𝟙 _ → ∀ hg : x g ∈ U j,
      ContDiffAt ℝ ∞ (h j) (q j g hg) ∧ 0 < h j (q j g hg)) ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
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
          ∀ r ∈ Ioo 0 T, D r v = C * (‖σ * A E ^ ℓ‖ ^ 2 / S j (rV v)) ^ (1 / (ℓ : ℝ))) ∧
  ∀ p : Y, ∃ b : I → M.presheaf.stalk (m p),
    let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField (b i))
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range b) ∧
    R t ≠ 0 ∧ ∀ x : M, x ⤳ m p → Order.coheight x = 1 →
      (Scheme.ord (X := M) (e (R t ^ ℓ / d (p₀ (m p)))) x : ℝ) =
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x

/-- A genuine resolution forces the regular chart tests to determine the
density on its isomorphism locus, independently of an evolving metric. -/
def nativeDiscMarkingPointdensitysignContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [CompactSpace M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ) (D₀ : δ → M.Opens)
    (sX : X ⟶ Spec (CommRingCat.of ℂ)),
    let m := fun y => P y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (P y)
    let Ω := nativeDiscPointDomain p₀ m
    ∀ {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (iV : Ω → V),
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, ∃ y, x ⤳ m y) →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) →
    nativeDiscPointSections F m ε →
    (∀ p, nativeDiscPointParameters m ε (chartAt F p) (chartAt F p p)) →
    (∀ a : ℂ, ∃ c : Γ(M, ⊤), ∀ y, ε y (M.presheaf.germ ⊤ (m y) (by simp) c) = a) →
    (∀ p, P p ≫ p₀ ≫ sX = 𝟙 _) → (∀ v, rV v ≫ sX = 𝟙 _) →
    nativeDiscPointForward F iV → (∀ x, rV (iV x) = P x.val ≫ p₀) →
    nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    ∀ χ : Form F V 2,
    (∀ D, nativeDiscPointCanonicalField p₀ e F P z α sX rV χ D → ∀ x, 0 ≤ D (iV x)) ∧
    ∀ T D, nativeDiscPointDensityTests p₀ e F P z α sX rV χ T D →
      ∀ t ∈ Ioo 0 T, nativeDiscPointCanonicalField p₀ e F P z α sX rV χ (D t) ∧
        ∀ s ∈ Ioo 0 T, ∀ x, D t (iV x) = D s (iV x)

open private canonical_to_orders from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield

variable {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (χ : Form F V 2)

private lemma tested_density_at {T : ℝ} {D : ℝ → V → ℝ}
    (h : nativeDiscPointDensityTests p₀ e F P z α sX rV χ T D) (R : V → ℝ)
    (hR : ∀ (v : V) (d : ℝ), (∀ t ∈ Ioo 0 T, D t v = d) → R v = d) :
    nativeDiscPointCanonicalField p₀ e F P z α sX rV χ R := by
  classical
  obtain ⟨Q, E, ℓ, U, d, C, N, b, B, hc, hB, hℓ, hd, ht, hreg, hloc⟩ := h
  refine ⟨Q, E, ℓ, U, d, C, N, b, B, hc, hB, hℓ, hd, ht, ?_, hloc⟩
  intro j v hv
  refine ⟨(hreg j v hv).1, ?_⟩
  intro W hW s ψ hs A ha t u hu he
  exact hR v _ ((hreg j v hv).2 W hW s ψ hs ha u hu he)

private lemma tested_density_single {T : ℝ} {D : ℝ → V → ℝ}
    (h : nativeDiscPointDensityTests p₀ e F P z α sX rV χ T D) (v : V)
    (hpos : ∀ R, nativeDiscPointCanonicalField p₀ e F P z α sX rV χ R → 0 ≤ R v)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (s : ℝ) (hs : s ∈ Ioo 0 T) : D t v = D s v := by
  classical
  let R := fun w => if D t w = D s w then D t w else -1
  have hR := tested_density_at p₀ e F P z α sX rV χ h R fun w d hd => by
    dsimp only [R]
    rw [hd t ht, hd s hs, ite_eq_left rfl]
  by_contra hne
  have hp := hpos R hR
  dsimp only [R] at hp
  rw [ite_eq_right hne] at hp
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hp

/-- The coframe construction supplies an actual square at each point of the
isomorphism open. A negative test function at any disagreement is impossible. -/
theorem native_disc_marking_pointdensitysign : nativeDiscMarkingPointdensitysignContract := by
  intro M _ _ _ X _ p₀ e F _ _ _ Y _ _ _ P δ _ z α D₀ sX m ε Ω V _ _ _ rV iV
    he hm hnorm hD hd hs hp hc hP hr hfor hi hV χ
  have hpos (R : V → ℝ) (h : nativeDiscPointCanonicalField p₀ e F P z α sX rV χ R)
      (x : Ω) : 0 ≤ R (iV x) := by
    have ho := canonical_to_orders p₀ e F P z α sX rV χ R he h
    have ha := native_disc_marking_pointorders p₀ F P z α sX rV χ R hm ho
    have hb := native_disc_marking_pointhermitian p₀ F P z α rV χ R sX hs hP hr hV ha
    have hf := native_disc_marking_pointfieldframe p₀ F P z α rV iV χ R sX hs hp hc hfor hi hV hb
    have hg :=
      native_disc_marking_pointcoframe p₀ F P z α D₀ rV iV χ R hnorm hD hd hs hp hc hi hV hf
    obtain ⟨E, ℓ, K, U, d, -, -, -, hw⟩ :=
      native_disc_marking_pointgenerators p₀ F P z α Ω rV iV χ R hfor hi hV hg
    obtain ⟨-, hl⟩ := hw e.toRingHom he
    obtain ⟨L, f, j, G, H, S, B, -, -, -, -, -, -, -, -, hnear⟩ := hl x.val
    have hval := (hnear.self_of_nhds.2 x.property).2.1
    rw [hval]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (sq_nonneg _) _)
  refine ⟨hpos, ?_⟩
  intro T D h t ht
  refine ⟨tested_density_at p₀ e F P z α sX rV χ h (D t) (fun _ _ h' => h' t ht), ?_⟩
  intro s hs' x
  exact tested_density_single p₀ e F P z α sX rV χ h (iV x)
    (fun R hR => hpos R hR x) t ht s hs'

end DifferentialGeometry.PDE.RicciFlow
end
