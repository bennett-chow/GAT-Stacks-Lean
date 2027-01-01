/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointwedge
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Comparing rational generators through regular parameter sections -/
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

/-- In a parameter wedge the rational top coefficient is r. Only the two
regular ratios are evaluated. The parameter functions on the two spaces
represent sections and their scheme pullbacks independently. -/
def nativeDiscPointGenerators {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y)
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ) : Prop :=
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (P y)
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  ∃ (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) (ℓ : ℕ)
      (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
  ∀ e : X.functionField →+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
  ∀ p : Y, ∃ (L : M.Opens) (f : M.functionField) (j : X)
      (G : Y → ℝ) (H : V → ℝ)
      (B : Y → F [⋀^Fin (Module.finrank ℂ F)]→ₗ[ℂ] ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      B p ≠ 0 ∧
      (let c := chartAt F p
       let b := fun w => B (c.symm w) ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) c.symm w : F →L[ℂ] F) ∘ E)
       ∀ᶠ w in 𝓝 (c p), ContDiffAt ℂ ∞ b w) ∧
      (∀ hp : p ∈ Ω, let v := iV ⟨p, hp⟩
        (∀ᶠ y in 𝓝 v, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y) ∧
        ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] = 2 * localDdc H v u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ G y ∧
        ∀ hy' : y ∈ Ω, let x : Ω := ⟨y, hy'⟩
          H (iV x) = G y ∧
          ∃ (W : X.Opens) (s : I → Γ(X, W)) (ψ : V → I → ℂ) (φ : Ω → I → ℂ)
              (r : X.functionField) (u : X.presheaf.stalk (p₀ (m y)))
              (w : M.presheaf.stalk (m y)),
            algebraMap (X.presheaf.stalk (p₀ (m y))) X.functionField u = r ^ ℓ / d j ∧
            algebraMap (M.presheaf.stalk (m y)) M.functionField w = e r / f ∧
            (∀ᶠ v in 𝓝 (iV x), ∃ hv : zV v ∈ W, ∀ l, ψ v l =
              nativeDiscPointEvaluation (rV v) (X.presheaf.germ W (zV v) hv (s l))) ∧
            (∀ᶠ t in 𝓝 x, ∃ ht : m t.val ∈ p₀ ⁻¹ᵁ W, ∀ l, φ t l =
              ε t.val (M.presheaf.germ _ (m t.val) ht (p₀.app W (s l)))) ∧
            let A := (Pi.basisFun ℂ I).det.compLinearMap
              (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ (iV x) : F →L[ℂ] (I → ℂ)).toLinearMap
            let C := (Pi.basisFun ℂ I).det.compLinearMap
              (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) φ x : F →L[ℂ] (I → ℂ)).toLinearMap
            let σ := nativeDiscPointEvaluation (P y ≫ p₀) u
            D (iV x) = Real.exp (H (iV x)) * (‖σ * A E ^ ℓ‖ ^ 2) ^ (1 / (ℓ : ℝ)) ∧
              B y = (ε y w) • C

/-- Recover a single tensor presentation and the intrinsic pullback law
from regular ratios without evaluating the rational top form at a pole. -/
def nativeDiscMarkingPointgeneratorsContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ),
    nativeDiscPointForward F iV → (∀ x, rV (iV x) = P x.val ≫ p₀) →
    nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    nativeDiscPointGenerators p₀ F P z α Ω rV iV χ D →
    nativeDiscPointWedge p₀ F (fun y => P y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (P y)) z α Ω iV χ D

variable {M X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F V]

private lemma generator_ratio [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (P : Spec (CommRingCat.of ℂ) ⟶ M) (e : X.functionField →+* M.functionField)
    (he : ∀ x : M, ∀ a : X.presheaf.stalk (p x),
      e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a))
    (ℓ : ℕ) (r d : X.functionField) (f : M.functionField) (hf : f ≠ 0) :
    let y := P (IsLocalRing.closedPoint ℂ)
    ∀ (u : X.presheaf.stalk (p y)) (w a : M.presheaf.stalk y),
      algebraMap (X.presheaf.stalk (p y)) X.functionField u = r ^ ℓ / d →
      algebraMap (M.presheaf.stalk y) M.functionField w = e r / f →
      algebraMap (M.presheaf.stalk y) M.functionField a = f ^ ℓ / e d →
      nativeDiscPointEvaluation (P ≫ p) u =
        nativeDiscPointEvaluation P a * nativeDiscPointEvaluation P w ^ ℓ := by
  intro y u w a hu hw ha
  have h : p.stalkMap y u = a * w ^ ℓ := by
    apply IsFractionRing.injective (M.presheaf.stalk y) M.functionField
    rw [← he y u, hu, map_div₀, map_pow, map_mul, map_pow, ha, hw, div_pow,
      div_mul_div_comm, mul_comm (f ^ ℓ), mul_div_mul_right _ _ (pow_ne_zero ℓ hf)]
  calc
    _ = nativeDiscPointEvaluation P (p.stalkMap y u) :=
      ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp P p) u
    _ = _ := by rw [h, map_mul, map_pow]

private lemma generator_sections (p : M ⟶ X) (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {Ω : TopologicalSpace.Opens Y} (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (iV : Ω → V) (hi : Continuous iV) (he : ∀ x, rV (iV x) = P x.val ≫ p)
    (hs : nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)))
    {n : ℕ} (x : Ω) (W : X.Opens) (s : Fin n → Γ(X, W))
    (ψ : V → Fin n → ℂ) (φ : Ω → Fin n → ℂ) :
    let m := fun y => P y (IsLocalRing.closedPoint ℂ)
    let z := fun v => rV v (IsLocalRing.closedPoint ℂ)
    (∀ᶠ v in 𝓝 (iV x), ∃ hv : z v ∈ W, ∀ l, ψ v l =
      nativeDiscPointEvaluation (rV v) (X.presheaf.germ W (z v) hv (s l))) →
    (∀ᶠ t in 𝓝 x, ∃ ht : m t.val ∈ p ⁻¹ᵁ W, ∀ l, φ t l =
      nativeDiscPointEvaluation (P t.val) (M.presheaf.germ _ (m t.val) ht (p.app W (s l)))) →
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) ∞ ψ (iV x) ∧ φ =ᶠ[𝓝 x] ψ ∘ iV := by
  intro m z hψ hφ
  constructor
  · obtain ⟨hx, -⟩ := hψ.self_of_nhds
    refine contMDiffAt_pi_space.mpr fun l => hs.2 W _ hx (s l) _ ?_
    filter_upwards [hψ] with v hv _
    exact hv.choose_spec l
  filter_upwards [hi.continuousAt.eventually hψ, hφ] with t ht ht'
  obtain ⟨hv, hv'⟩ := ht
  obtain ⟨hy, hy'⟩ := ht'
  funext l
  rw [Function.comp_apply, hv' l, hy' l, ← p.germ_stalkMap_apply W (m t.val) hy (s l)]
  have aux (g : Spec (CommRingCat.of ℂ) ⟶ X) (hg : g = P t.val ≫ p)
      (h : g (IsLocalRing.closedPoint ℂ) ∈ W) :
      nativeDiscPointEvaluation (P t.val)
        (p.stalkMap (m t.val) (X.presheaf.germ W _ hy (s l))) =
        nativeDiscPointEvaluation g (X.presheaf.germ W _ h (s l)) := by
    subst g
    exact (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (P t.val) p) _).symm
  exact aux _ (he t) hv

private lemma generator_span {n ℓ : ℕ} (A : F [⋀^Fin n]→ₗ[ℂ] ℂ) (σ : ℂ) :
    (fun t => σ * A t ^ ℓ) ∈ Submodule.span ℂ
      (Set.range (fun Q : Fin ℓ → F [⋀^Fin n]→ₗ[ℂ] ℂ =>
        fun t : Fin n → F => ∏ l, Q l t)) := by
  apply Submodule.smul_mem _ σ
    (x := fun t => A t ^ ℓ)
  exact Submodule.subset_span ⟨fun _ => A, by funext t; simp⟩

/-- Compare the two regular ratios in the local ring before applying its
complex point. Use the same sections for the two alternating derivatives. -/
theorem native_disc_marking_pointgenerators : nativeDiscMarkingPointgeneratorsContract := by
  intro M _ _ X _ p₀ F _ _ _ Y _ _ _ P δ _ z α Ω V _ _ _ rV iV χ D hfor hi hs hp
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (P y)
  let I := Fin (Module.finrank ℂ F)
  have hinj : Function.Injective iV := by
    obtain ⟨O, g, -, hg⟩ := hfor.2
    exact fun x y h => g.injective (Subtype.ext ((hg x).trans (h.trans (hg y).symm)))
  obtain ⟨E, ℓ, K, U, d, hℓ, hu, ht, h⟩ := hp
  refine ⟨E, ℓ, K, U, d, hℓ, hu, ht, ?_⟩
  intro e he
  obtain ⟨hdisc, hframes⟩ := h e he
  refine ⟨hdisc, ?_⟩
  intro p
  obtain ⟨O, f, j, G, H, B, ho, hj, hf, hk, hn, hb, hc, hw⟩ := hframes p
  obtain ⟨T, hT, ht, hpT⟩ := _root_.mem_nhds_iff.mp hw
  let Z := {x : Ω // x.val ∈ T}
  let L := fun t : Z => iV t.val
  have hl : Function.Injective L := hinj.comp Subtype.val_injective
  have forms (b : Z) :
      ∃ (A : F [⋀^I]→ₗ[ℂ] ℂ) (σ : ℂ),
        D (L b) = Real.exp (H (L b)) * (‖σ * A E ^ ℓ‖ ^ 2) ^ (1 / (ℓ : ℝ)) ∧
        ∀ a : M.presheaf.stalk (m b.val.val),
          algebraMap _ M.functionField a = f ^ ℓ / e (d j) →
          ∀ t : I → F,
            σ * A ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) iV b.val : F →L[ℂ] F) ∘ t) ^ ℓ =
              ε b.val.val a * (B b.val.val t) ^ ℓ := by
    let x := b.val
    obtain ⟨W, s, ψ, φ, r, u, w, h₁, h₂, hψ, hφ, h⟩ := ((hT b.property).2 x.property).2
    obtain ⟨hsm, hv⟩ := generator_sections p₀ P rV iV hfor.1.continuous hi hs x W s ψ φ hψ hφ
    let A := (Pi.basisFun ℂ I).det.compLinearMap
      (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ (iV x) : F →L[ℂ] (I → ℂ)).toLinearMap
    let C := (Pi.basisFun ℂ I).det.compLinearMap
      (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) φ x : F →L[ℂ] (I → ℂ)).toLinearMap
    refine ⟨A, nativeDiscPointEvaluation (P x.val ≫ p₀) u, h.1, ?_⟩
    intro a ha t
    have ht' : C t = A ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) iV x : F →L[ℂ] F) ∘ t) := by
      have hh := hv.mfderiv_eq (I := 𝓘(ℂ, F)) (I' := 𝓘(ℂ, I → ℂ))
      rw [mfderiv_comp x (hsm.mdifferentiableAt (by simp))
        (hfor.1.mdifferentiableAt (by simp))] at hh
      unfold C
      rw [hh]
      rfl
    have hB : B b.val.val = ε b.val.val w • C := h.2
    have hσ := generator_ratio p₀ (P x.val) e he ℓ r (d j) f hf u w a h₁ h₂ ha
    have hBt : B b.val.val t = ε b.val.val w * C t := DFunLike.congr_fun hB t
    rw [hBt, ht', hσ, mul_pow, mul_assoc]
    rfl
  choose A σ hA using forms
  let A' := Function.extend L A (fun _ => 0)
  let σ' := Function.extend L σ (fun _ => 0)
  refine ⟨O, f, j, G, H, fun v t => σ' v * A' v t ^ ℓ, B, ho, hj, hf, hk,
    fun v => generator_span (A' v) (σ' v), hn, hb, hc, ?_⟩
  filter_upwards [ht.mem_nhds hpT] with y hy
  refine ⟨(hT hy).1, ?_⟩
  intro hΩ x
  let b : Z := ⟨x, hy⟩
  have ea : A' (iV x) = A b := hl.extend_apply A _ b
  have es : σ' (iV x) = σ b := hl.extend_apply σ _ b
  rw [ea, es]
  exact ⟨((hT hy).2 hΩ).1, hA b⟩

end DifferentialGeometry.PDE.RicciFlow
end
