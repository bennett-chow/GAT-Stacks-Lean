/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineRestart
import OriginalDiscShiftedClockSources

/-! # The two metric estimates for the original physical clocks -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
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

/-- Proper-time metric comparison in the physical clock,
with the actual potential and speed as projection witnesses.
The projective inputs concern the original unshifted forms. -/
def nativeDiscPhysicalMetricContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ),
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {δ : Type*} [Fintype δ] (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y),
      nativeDiscLocalValues m ε → (∀ y, y ∈ Ω ↔ 0 < ∏ l, r y l) →
      (∀ l, Continuous (fun y => r y l)) → (∀ y l, r y l ∈ Icc (0 : ℝ) 1) →
      (∀ y, ∃ (b : β) (U : M.Opens) (_ : IsAffineOpen U)
        (_ : U ≤ (p₀ ≫ i) ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)) (e : Γ(M, U)) (u : Y → ℝ),
        m y ∈ U ∧ ContinuousAt u y ∧
        (∀ t : M, t ∈ M.basicOpen e → ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ U, 0 ≤ u x ∧
          (∏ l, r x l) = u x * ‖ε x (M.presheaf.germ U (m x) hx e)‖ ^ 2) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) [SigmaCompactSpace Ω],
      ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (B₀ χ : Form E Ω 2)
        (W₀ : Y → ℝ) (a₀ T s t₀ b C V : ℝ),
      Continuous W₀ → (∀ y, 0 < W₀ y) →
      a₀ < s → 0 < s → 0 < t₀ → t₀ ≤ b → s + b < T → 0 ≤ C → 0 ≤ V →
      ContinuousOn (fun p : ℝ × Ω => f p.1 p.2) (Ioo a₀ T ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Ω => ν p.1 p.2) (Ioo a₀ T ×ˢ univ) →
      (∀ t ∈ Ioo a₀ T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ t ∈ Icc s (s + b), ∀ x, |f t x| ≤ C ∧ |ν t x| ≤ V) →
      (∀ t ∈ Icc s (s + b), CanonicalKahler.Hermitian (g t) ∧
        canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
        ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x /
          (W₀ x * ∏ i, r x i ^ (α i)))) →
      ∀ (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → ι) (P Q : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ 0 < Z₀ p) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (a p)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let W := fun p z l => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (Q p) (ψ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P p) (ψ p z) w + T * nativeDiscLevi (Q p) (ψ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      (∀ p, ∀ z ∈ U p, ∀ u, u ≠ 0 →
        0 < nativeDiscLevi (fun y => Real.log (∑ l, ‖W p y l‖ ^ 2)) z u) →
      (∀ p l, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
        ∀ z ∈ U p, r ((c p).symm z) l = Real.exp (L z) * ‖D z‖ ^ 2) →
      let S := fun p => (c p).subtypeRestr hn
      let R := fun p z =>
        let x := (c p).symm z
        let H := pullbackMetricCoefficients h (c p).symm z
        let D' := Matrix.of (fun i j => H (e p i) (e p j))
        Z₀ p * Real.sqrt D'.det * (W₀ x * ∏ i, r x i ^ (α i))
      (∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
        let L := fun y => 2 * Real.log (R p y)
        ContDiffAt ℝ 2 L z ∧
        (∀ w, nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (Q p ∘ ψ p) z w = χ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (Q p ∘ ψ p) z w = nativeDiscLevi L z w)) →
      (∃ (l : Ω → ℝ) (K : Finset Y) (d : K → Y → ℝ), (∀ j, Continuous (d j)) ∧
        (∀ x, ∃ j, 0 < d j x) ∧ ∀ j, nativeDiscProjectionData (E := E) Ω
          (fun x => TangentSpace 𝓘(ℝ, E) x) r α (fun t => ⇑(f (s + t))) (fun t => ⇑(ν (s + t)))
          l (fun x => W₀ x) (Ioo (a₀ - s) (T - s)) t₀ b
          (fun x u => (h.restrictOpen Ω).inner x u u)
          (fun t x u => (g (s + t)).inner x u u) (d j)) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc (s + t₀) (s + b), ∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) x,
        let L := Real.exp (-(N : ℝ)) * (∏ i, r x i) ^ N
        L * (h.restrictOpen Ω).inner x u u ≤ (g t).inner x u u ∧
        L * (g t).inner x u u ≤ (h.restrictOpen Ω).inner x u u

/-- Use the unshifted physical equation and keep the original
functions on the resolution open in the projection bound. -/
theorem native_disc_physical_metric : nativeDiscPhysicalMetricContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ _ v hv w hw had hbw M X _ p₀ i _ j Y _ _ _ m ε _ δ _ r α Ω
    hm hΩ hcont hunit hloc E _ _ _ _ _ _ hn _ h g f ν B₀ χ W₀ a₀ T s t₀ b C V
    hW₀ hWpos ha₀ hs ht₀ htb hT hC hV hf hν hd hB hg c U a k P Q e Z₀ hc hu hZ hW
    Z W D ψ hpot hpa hpw hframe S R hq
  have hb := ht₀.le.trans htb
  have hsT : s < T := by linarith only [hb, hT]
  let P' := fun (p : Y) y => P p y + s * Q p y
  let A₀ := fun p => P' p ∘ ψ p
  let A₁ := fun p => Q p ∘ ψ p
  have hψ (p) (z) (hz : z ∈ U p) : ContDiffAt ℂ 2 (ψ p) z := by
    have h := native_disc_regular_lifts 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) (U p) (a p) (hu p).2.1 (hZ p)
    let L : (β → ℂ) →L[ℂ] ({j : β // j ≠ a p} → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.val
    have hD : ContDiffAt ℂ 2 (D p) (Z p z) := L.contDiff.contDiffAt
    exact hD.comp z (h.1 z hz).contDiffAt
  have hp p z (hz : z ∈ U p) :=
    native_disc_affine_restart (P p) (Q p) (ψ p) z s T hs.le hsT (hψ p z hz)
      (hpot p z hz).1 (hpot p z hz).2.1 (hpot p z hz).2.2
  have hr (x : Ω) (l) : 0 < r x l :=
    lt_of_le_of_ne (hunit x l).1
      ((Finset.prod_ne_zero_iff (f := r x)).mp ((hΩ x).mp x.property).ne' l
        (Finset.mem_univ l)).symm
  have hgauge := native_disc_physical_gauge h Ω hn g f ν B₀ χ a₀ T s b C V r α W₀
    ha₀ hb hT (fun x => ⟨hWpos _, hr x⟩) hf hν hd hB hg c U A₀ A₁ e Z₀
    (fun p => ⟨(hc p).1, (hu p).2.2.1, (hc p).2,
      fun z hz => (hp p z hz).2.1.contDiffWithinAt,
      fun z hz => (hp p z hz).2.2.1.contDiffWithinAt, (hu p).2.1⟩) (by
        intro p z hz x d L
        obtain ⟨hl, h₁, h₂, h₃⟩ := hq p z hz
        refine ⟨hl, ?_, h₂, h₃⟩
        intro u
        exact ((hp p z hz.1).2.2.2.1 u).trans (by rw [h₁, h₂]; rfl))
  obtain ⟨φ, v', he, hga, hvb, hdens, hmatch⟩ := hgauge
  let H := fun p => pullbackMetricCoefficients h (c p).symm
  let G := fun p t => pullbackMetricCoefficients (g (s + t)) (S p).symm
  have hH p := native_disc_pullback_metric h (c p) (hc p).1
  obtain ⟨hdata, N, hN, hbound⟩ := native_disc_resolution_metric 𝒜 ℬ v hv w hw had hbw
    p₀ i j m ε r α Ω hm hΩ hcont hunit hloc c U a k P' A₀ A₁ R Z₀ e G H φ v' W₀
    (Ioo (a₀ - s) (T - s)) C V t₀ b (T - s) (fun x => TangentSpace 𝓘(ℝ, E) x)
    (fun x u => (h.restrictOpen Ω).inner x u u) (fun t x u => (g (s + t)).inner x u u)
    hu (fun p q x hx hy => ((hH p).2.2.2 (c q) (hc q).1 x hx hy).1) hZ hW
    (fun p z hz => ⟨(hp p z hz).1, fun _ => rfl⟩)
    (fun p w hne => (hp p _ (hu p).2.2.2).2.2.2.2.2 w (hpa p w hne)) hpw hframe
    (fun p => ⟨(hH p).2.1.continuousOn.mono (hu p).2.2.1,
      fun z hz => (hH p).2.2.1 z ((hu p).2.2.1 hz)⟩) hW₀ hWpos hdens
    (fun p z hz => (hp p z hz).2.2.2.2.1) hga hC hV ht₀ htb (by linarith only [hT]) hvb
    (by
      intro p x hx _
      obtain ⟨l, hl⟩ := hmatch p x hx
      exact ⟨l, fun t _ u => ⟨(hl u).1, (hl u).2 t⟩⟩)
  constructor
  · have hφ : (fun t (x : Ω) => φ t x) = (fun t => ⇑(f (s + t))) :=
      funext fun t => funext fun x => (he t x).1
    have hv' : (fun t (x : Ω) => v' t x) = (fun t => ⇑(ν (s + t))) :=
      funext fun t => funext fun x => (he t x).2
    rw [← hφ, ← hv']
    exact hdata
  refine ⟨N, hN, ?_⟩
  intro t ht x u L
  have hw' := hbound (t - s) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩ x u
  dsimp only at hw'
  rw [show s + (t - s) = t by ring] at hw'
  exact hw'

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_physical_metric))

end DifferentialGeometry.PDE.RicciFlow
end
