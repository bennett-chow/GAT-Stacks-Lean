/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPowerComparison
import OriginalDiscAffineCoordinatesSources

/-! # Proper metric control from projective charts and the affine gauge -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- The two-sided metric estimate on the given isomorphism
open, together with the projection witnesses used for the slab
action. No strict pole, common lower comparison, projection
or bound for the moving metric is an input. -/
def nativeDiscResolutionMetricContract : Prop :=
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
      [FiniteDimensional ℂ E] (T : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
      (a : Y → β) (k : Y → ι) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
      (A₀ A₁ R : Y → E → ℝ) (J : Y → ℝ)
      (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (G : Y → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (h : Y → E → E →L[ℝ] E →L[ℝ] ℝ)
      (φ ν : ℝ → Y → ℝ) (W₀ : Y → ℝ) (I : Set ℝ) (C V t₀ b S : ℝ)
      (F : Ω → Type*) (h₀ : ∀ x, F x → ℝ) (g₀ : ℝ → ∀ x, F x → ℝ),
      (∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p) →
      (∀ p q, ∀ x ∈ (T p).source, x ∈ (T q).source →
        DifferentiableAt ℂ (T q ∘ (T p).symm) (T p x)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) z (a p)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch ℬ j w hw (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) z (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let W := fun p z l => nativeDiscPatchEval ℬ j (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (D p (Z p z)) ∧
        ∀ u, nativeDiscLevi (P p ∘ D p ∘ Z p) z u = nativeDiscLevi (A₀ p) z u) →
      (∀ p, ∀ u, u ≠ 0 → 0 < nativeDiscLevi (P p) (D p (Z p (T p p))) u) →
      (∀ p, ∀ z ∈ U p, ∀ u, u ≠ 0 →
        0 < nativeDiscLevi (fun y => Real.log (∑ l, ‖W p y l‖ ^ 2)) z u) →
      (∀ p l, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
        ∀ z ∈ U p, r ((T p).symm z) l = Real.exp (L z) * ‖D z‖ ^ 2) →
      (∀ p, ContinuousOn (h p) (U p) ∧ ∀ z ∈ U p,
        (∀ u v, h p z u v = h p z v u) ∧ ∀ u, u ≠ 0 → 0 < h p z u u) →
      Continuous W₀ → (∀ x, 0 < W₀ x) →
      (∀ p, ∀ x ∈ Ω, x ∈ (T p).source → T p x ∈ U p →
        let z := T p x
        let H := Matrix.of (fun l d => h p z (e p l) (e p d))
        R p z / (J p * Real.sqrt H.det) = W₀ x * ∏ l, r x l ^ (α l)) →
      (∀ p, ∀ z ∈ U p, ∀ u, 0 ≤ nativeDiscLevi (A₀ p) z u + S * nativeDiscLevi (A₁ p) z u) →
      nativeDiscGlobalGauge Ω T U I φ ν A₀ A₁ R J e G C b →
      0 ≤ C → 0 ≤ V → 0 < t₀ → t₀ ≤ b → b < S →
      (∀ t ∈ Ioc 0 b, ∀ x ∈ Ω, |ν t x| ≤ V) →
      (∀ p, ∀ x : Ω, (x : Y) ∈ (T p).source → T p x ∈ U p →
        ∃ z : F x → E, ∀ t ∈ Icc t₀ b, ∀ u,
          h p (T p x) (z u) (z u) = h₀ x u ∧ G p t (T p x) (z u) (z u) = g₀ t x u) →
      (∃ (l : Ω → ℝ) (J₀ : Finset Y) (d : J₀ → Y → ℝ), (∀ i, Continuous (d i)) ∧
        (∀ x, ∃ i, 0 < d i x) ∧ ∀ i, nativeDiscProjectionData (E := E) Ω F r α
          (fun t x => φ t x) (fun t x => ν t x) l (fun x => W₀ x) I t₀ b h₀ g₀ (d i)) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc t₀ b, ∀ x : Ω, ∀ u,
        let c := Real.exp (-(N : ℝ)) * (∏ l, r x l) ^ N
        c * h₀ x u ≤ g₀ t x u ∧ c * g₀ t x u ≤ h₀ x u

private lemma reindex_disc_gauge {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : TopologicalSpace.Opens Y} {T : Y → OpenPartialHomeomorph Y E}
    {U : Y → Set E} {I : Set ℝ} {φ ν : ℝ → Y → ℝ} {A₀ A₁ R : Y → E → ℝ} {J : Y → ℝ}
    {e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E}
    {G : Y → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ} {C b : ℝ}
    (hg : nativeDiscGlobalGauge Ω T U I φ ν A₀ A₁ R J e G C b) (d : Y → Y)
    (V : Y → Set E) (hs : ∀ p, V p ⊆ U (d p)) :
    nativeDiscGlobalGauge Ω (T ∘ d) V I φ ν (A₀ ∘ d) (A₁ ∘ d) (R ∘ d)
      (J ∘ d) (e ∘ d) (G ∘ d) C b := by
  obtain ⟨hI, ht, hφ, hν, hd, hm, hc, hh⟩ := hg
  refine ⟨hI, ht, hφ, hν, hd, hm, ?_, ?_⟩
  · intro p
    obtain ⟨hu, hj, h₀, h₁, h⟩ := hc (d p)
    refine ⟨(hs p).trans hu, hj, h₀.mono (hs p), h₁.mono (hs p), ?_⟩
    intro t hr W
    have hw : W ⊆ U (d p) ∩ (T (d p)).symm ⁻¹' (Ω : Set Y) :=
      fun _ hz => ⟨hs p hz.1, hz.2⟩
    exact ⟨(h t hr).1.mono hw, fun z hz => (h t hr).2 z (hw hz)⟩
  exact fun p q x hx hp hz hq hw => hh (d p) (d q) x hx hp (hs p hz) hq (hs q hw)

/-- Use the same refined charts for the strict pole, density
and moving quadratic forms. The original tangent test enters
only after the projection family is fixed. -/
theorem native_disc_resolution_metric : nativeDiscResolutionMetricContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ _ v hv w hw had hbw M X _ p₀ i _ j Y _ _ _ m ε _ δ _ r α Ω
    hm hΩ hcont hunit hloc E _ _ _ _ T U a k P A₀ A₁ R J e G h φ ν W₀ I C V t₀ b S F h₀ g₀
    hu ht hZ hW Z W D hp hpa hpw hframe hh hW₀ hWpos hdens hterm hg hC hV ht₀ htb hbs hvb hmatch
  have hb := ht₀.le.trans htb
  let R₀ := fun y => ∏ l, r y l
  obtain ⟨_, hrb, _⟩ := native_disc_divisor_product T U r hcont hunit hframe
  have hpos (x) (hx : x ∈ Ω) : 0 < R₀ x := (hΩ x).mp hx
  have hr (x) (hx : x ∈ Ω) (l) : r x l ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (hunit x l).1
      ((Finset.prod_ne_zero_iff (f := r x)).mp (hpos x hx).ne' l (Finset.mem_univ l)).symm,
      (hunit x l).2⟩
  obtain ⟨d, U', c₀, c₁, _, hc₀, hc₁, hsub, him, hbounds⟩ :=
    native_disc_paired_atlas 𝒜 ℬ v hv w hw (p₀ ≫ i) j m ε T U a k P A₀ h
      (fun p => ⟨(hh p).1, fun z hz => ((hh p).2 z hz).2⟩) hu ht hZ hW hp hpa hpw
  obtain ⟨q, _, hq, _, hpp⟩ := native_disc_resolution_pole 𝒜 ℬ v hv w hw had hbw
    p₀ i j m ε R₀ hm hrb hloc (E := E)
  obtain ⟨κ, c, B₀, _, hc, hB, hs⟩ := hpp S b c₀ c₁ hb hbs hc₀ hc₁
  let l := fun y => κ * Real.log (q y)
  have hqpos (x) (hx : x ∈ Ω) : 0 < q x := by
    apply (hq x).2.mpr
    obtain ⟨_, O, _, _, s, u, hxO, _, hi, he⟩ := hloc x
    apply hi (m x)
    rw [M.mem_basicOpen s _ hxO, ← isUnit_map_iff (ε x), isUnit_iff_ne_zero]
    intro heq
    have hh' := (he.self_of_nhds hxO).2
    rw [heq, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hh'
    exact (hpos x hx).ne' hh'
  have hlocal (p) (x) (hx : x ∈ Ω) (hmx : x ∈ (T (d p)).source) (hz : T (d p) x ∈ U' p) :
      -B₀ * (1 - Real.log (R₀ x)) ≤ l x ∧ l x ≤ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) b, ∀ u, c * h (d p) (T (d p) x) u u ≤
        nativeDiscLevi (A₀ (d p)) (T (d p) x) u + t * nativeDiscLevi (A₁ (d p)) (T (d p) x) u +
        nativeDiscLevi (l ∘ (T (d p)).symm) (T (d p) x) u := by
    let z := T (d p) x
    have hu' := hsub p hz
    have hzx : (T (d p)).symm z = x := (T (d p)).left_inv hmx
    have hx' : 0 < R₀ ((T (d p)).symm z) := hzx.symm ▸ hpos x hx
    have H := hs.2.2.2 (T (d p)).symm z (a (d p)) (k (d p)) (A₀ (d p)) (A₁ (d p))
      (fun u => h (d p) z u u) hx' (hZ _ _ hu') (hW _ _ hu')
      (fun u => (hbounds p z hz u).2) (fun u => (hbounds p z hz u).1) (hterm _ _ hu')
    rw [hzx] at H
    exact H
  have hall x (hx : x ∈ Ω) := hlocal x x hx (him x).1 (him x).2.2.2.1
  have href : nativeDiscReferenceData Ω (T ∘ d) U' (A₀ ∘ d) (A₁ ∘ d) (R ∘ d)
      (J ∘ d) (e ∘ d) (h ∘ d) r α l W₀ c b := by
    refine ⟨fun p => ⟨(hh _).1.mono (hsub p), fun z hz => (hh _).2 z (hsub p hz)⟩,
      fun x hx => ⟨hr x hx, (hall x hx).2.1⟩, hW₀, hWpos, ?_⟩
    intro p x hx hmx hz z H
    have hu' := hsub p hz
    have hy : 0 < q ((T (d p)).symm z) := by
      rw [show (T (d p)).symm z = x from (T (d p)).left_inv hmx]
      exact hqpos x hx
    have hd := hs.2.2.1 (T (d p)).symm z (a (d p)) (hZ _ _ hu') hy
    have hl := (hlocal p x hx hmx hz).2.2
    refine ⟨hdens _ _ hx hmx hu', hd.of_le (by simp), ?_, hl b (right_mem_Icc.mpr hb)⟩
    intro u
    have hzero := hl 0 (left_mem_Icc.mpr hb) u
    rw [zero_mul, add_zero] at hzero
    exact hzero
  have hfr (p i) : ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U' p) ∧
      AnalyticOnNhd ℂ D (U' p) ∧
      ∀ z ∈ U' p, r ((T (d p)).symm z) i = Real.exp (L z) * ‖D z‖ ^ 2 := by
    obtain ⟨L, D, hl, hd, he⟩ := hframe (d p) i
    exact ⟨L, D, hl.mono (hsub p), hd.mono (hsub p), fun z hz => he z (hsub p hz)⟩
  obtain ⟨J₀, d', hd, _, he, ha⟩ := native_disc_moving_projections Ω F (T ∘ d) U' (W ∘ d)
    (k ∘ d) r α I φ ν (A₀ ∘ d) (A₁ ∘ d) (R ∘ d) (J ∘ d) (e ∘ d) (G ∘ d) (h ∘ d) h₀ g₀ l W₀
    C b t₀ c B₀ V him hΩ hcont hunit hfr (reindex_disc_gauge hg d U' hsub) href hC hc hB.le hV
    (fun x hx => (hall x hx).1) hvb (fun p x hx hz => hmatch _ x hx (hsub p hz))
  refine ⟨⟨fun x => l x, J₀, d', hd, he, ha⟩, ?_⟩
  have hnon (x : Ω) (u : F x) : 0 ≤ h₀ x u := by
    obtain ⟨z, hz⟩ := hmatch x x (hu x).1 (hu x).2.2.2
    rw [← (hz t₀ (left_mem_Icc.mpr htb) u).1]
    by_cases h0 : z u = 0
    · simp [h0]
    exact (((hh x).2 _ (hu x).2.2.2).2 _ h0).le
  obtain ⟨N, hN, hbound⟩ := native_disc_polynomial_metric (E := E) Ω F r α (fun t x => φ t x)
    (fun t x => ν t x) (fun x => l x) (fun x => W₀ x) I t₀ b h₀ g₀ d' ht₀ hb
    (fun x => hr _ x.property) hnon hd he ha
  exact ⟨N, hN, fun t ht x u => (native_disc_power_comparison (r x) N (h₀ x u) (g₀ t x u)
    (hpos x x.property)).mp (hbound t ht x u)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_resolution_metric))

end DifferentialGeometry.PDE.RicciFlow
end
