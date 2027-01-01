/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSolution
import OriginalDiscClockEndpointSources

/-! # From the fixed gauge to pointwise terminal bounds -/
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

open FCapacityPotentialRicciFlow

/-- Construct the flow for the prescribed metric and retain
the terminal potential from the same physical family. -/
def nativeDiscIsoSolutionContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (_hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (_j : M ⟶ Proj ℬ),
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (Ω : TopologicalSpace.Opens Y), nativeDiscLocalValues m ε →
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) [SigmaCompactSpace Ω] (B₀ χ : Form E Ω 2) (T : ℝ),
      ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (h : SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (R : Ω → ℝ)
        (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => Real.log (R y)))
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      CanonicalKahlerPotential.IsKahler h → (∀ x, 0 < R x) →
      (∀ (x : Ω) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = -2 * (ricciFormAt h x u w -
          manifoldDdc J (fun y => Real.log (R y)) hR x ![u, w])) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × Ω => (⟨p.2, (g p.1).inner p.2⟩ :
          Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
        (Ioo 0 T ×ˢ (univ : Set Ω)) →
      (∀ Y ∈ ({f, ν} : Set (ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × Ω => Y p.1 p.2) (Ioo 0 T ×ˢ univ)) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
        ∀ x, ν t x = 2 * Real.log (riemannianVolumeDensity h (g t) x / R x)) →
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (a p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      (∀ p, ∀ z ∈ U p,
        (p₀ ≫ π ≫ i') (m ((c p).symm z)) ∈ Proj.basicOpen 𝒞 (v' (o p)) ∧
        ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (P₁ p) (ρ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P₁ p) (ρ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      let S := fun p => (c p).subtypeRestr hn
      (∀ p, ∀ z ∈ U p ∩ (S p).target, ∀ w,
        let x := (S p).symm z
        let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z w
        let e := ![u, J x u]
        nativeDiscLevi (P p ∘ ψ p) z w = B₀ x e ∧
        nativeDiscLevi (P₁ p ∘ ρ p) z w = B₀ x e + T * χ x e) →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      let d : ℝ := Module.finrank ℝ E
      IsSolutionOn flow ∧
      nativeDiscAffineClockPath h f g R B₀ χ T ∧
      (∀ x, ∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
        0 ≤ B₀ x e + T * χ x e) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, -(d / (2 * t)) ≤ flow.scalar t x) ∧
      (∀ s ∈ Ioo 0 T, nativeAffinePotentialPath flow s T f ν ∧
        ∀ t ∈ Ico s T, ∀ x, -(d / (2 * s)) ≤ flow.scalar t x) ∧
      ∃ φ : Ω → ℝ, ∀ x,
        Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x)) ∧
        Tendsto (fun t => (T - t) * ν t x) (𝓝[<] T) (𝓝 0) ∧
        ∀ t ∈ Ioo 0 T, 0 ≤ (T - t) * ν t x + f t x - φ x +
          d * (T * Real.log (T / t) - (T - t))

/-- Use the original metric at every interior clock. Only
the distinguished time in the interval record is chosen. -/
theorem native_disc_iso_solution : nativeDiscIsoSolutionContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ _ v hv w hw had hbw M X _ p₀ i _ j Y _ _ _ m ε _ Ω hm hΩ
    E _ _ _ _ _ hn _ B₀ χ T g h R hR f ν t₀ ht hh hp hχ hjoint hj hd hb hg
    κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a P o P₁ hc hu hZ Z D ψ ρ hpot hpa S hq I flow d
  have hsol : IsSolutionOn flow := native_disc_clock_solution h g B₀ χ R hR f ν T t₀ ht
    hh hp hχ hjoint (hj f (by simp)) hd hg
  refine ⟨hsol, ?_⟩
  exact native_disc_iso_restart 𝒜 ℬ v hv w hw had hbw p₀ i j m ε Ω hm hΩ hn B₀ χ T
    flow h R f ν hsol (fun _ h' => h') (ht.1.trans ht.2) hp hj hd hb hg
    𝒞 v' hv' π i' c U a P o P₁ hc hu hZ hpot hpa hq

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_solution))

end DifferentialGeometry.PDE.RicciFlow
end
