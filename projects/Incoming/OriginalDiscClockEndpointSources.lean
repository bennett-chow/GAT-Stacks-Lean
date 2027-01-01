/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockEndpoint
import OriginalDiscClockAtlasSources

/-! # Scalar estimates on the original isomorphism open -/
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

/-- Obtain the pointwise limits and the restart hypotheses
on the original flow from the two ambient potentials. -/
def nativeDiscIsoRestartContract : Prop :=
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
      ∀ {I : RealTimeInterval} (flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I)
        (h : SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (R : Ω → ℝ)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      let g := flow.family.metric
      IsSolutionOn flow → Ioo 0 T ⊆ I.regular → 0 < T → (∀ x, 0 < R x) →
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
      let d : ℝ := Module.finrank ℝ E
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

open private ambient_germ_pull ambient_denominator from OriginalDiscAmbientFunctionsSources
open private pull_germ from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscStalkRatios

private lemma clock_stalk_ratio {M X : Scheme.{0}} (p : M ⟶ X)
    (U : X.Opens) (hU : IsAffineOpen U) (V : M.Opens) (e : V ≤ p ⁻¹ᵁ U)
    (m : V) (hs : Function.Surjective (p.stalkMap m.val)) (z : Γ(M, V)) :
    ∃ s : Γ(X, U), s ∉ (hU.primeIdealOf ⟨p m.val, e m.property⟩).asIdeal ∧
      ∃ (b : Γ(X, U)) (W : M.Opens), m.val ∈ W ∧ ∀ y ∈ W, ∀ hy : y ∈ V,
        M.presheaf.germ V y hy (p.appLE U V e b) =
          M.presheaf.germ V y hy (p.appLE U V e s * z) := by
  let t : U := ⟨p m.val, e m.property⟩
  let := X.presheaf.algebra_section_stalk t
  have := hU.isLocalization_stalk t
  obtain ⟨w, hw⟩ := hs (M.presheaf.germ V m.val m.property z)
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (hU.primeIdealOf t).asIdeal.primeCompl w
  have h : M.presheaf.germ V m.val m.property (p.appLE U V e b) =
      M.presheaf.germ V m.val m.property (p.appLE U V e s * z) := by
    rw [map_mul, ← pull_germ, ← pull_germ, ← hw, mul_comm, ← map_mul]
    exact congrArg (p.stalkMap m.val) hbs.symm
  obtain ⟨W, hW, i₁, i₂, he⟩ := M.presheaf.germ_eq _ m.property m.property _ _ h
  refine ⟨s, s.property, b, W, hW, ?_⟩
  intro y hy hy'
  have H := congrArg (M.presheaf.germ W y hy) he
  simp only [M.presheaf.germ_res_apply] at H
  exact H

private lemma native_disc_morphism_lift_germ :
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (w : γ → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {M X : Scheme.{0}} (p : M ⟶ X)
      (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : X ⟶ Proj ℬ),
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β) (o : γ), ContinuousAt m x →
      nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε x b →
      (p ≫ j) (m x) ∈ Proj.basicOpen ℬ (w o) →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      let ρ := fun y (l : {l : γ // l ≠ o}) => nativeDiscPatchEval ℬ (p ≫ j) m ε (w o)
        (Away.isLocalizationElem (hw o) (hw l)) y
      ∃ Λ : ({l : β // l ≠ b} → ℂ) → ({l : γ // l ≠ o} → ℂ),
        ∀ᶠ y in 𝓝 x, (p ≫ j) (m y) ∈ Proj.basicOpen ℬ (w o) ∧
          Λ (ψ y) = ρ y ∧ ContDiffAt ℂ ∞ Λ (ψ y) := by
  intro τ B _ _ _ ℬ _ β γ _ _ _ _ v hv w hw ha M X p i _ j E _ _ m ε _ x b o hm
    hpatch ht ψ ρ
  let U := Proj.basicOpen 𝒜 (v b)
  let W := Proj.basicOpen ℬ (w o)
  have hU := Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos
  have hx : p (m x) ∈ i ⁻¹ᵁ U ⊓ j ⁻¹ᵁ W := ⟨hpatch.1.self_of_nhds, ht⟩
  obtain ⟨V, _, hvx, hs⟩ := exists_isAffineOpen_mem_and_subset hx
  have e : V ≤ i ⁻¹ᵁ U := fun _ hy => (hs hy).1
  have e' : V ≤ j ⁻¹ᵁ W := fun _ hy => (hs hy).2
  have hnear : ∀ᶠ y in 𝓝 x, p (m y) ∈ V :=
    (p.continuous.continuousAt.comp hm).eventually (V.isOpen.eventually_mem hvx)
  have hext := native_disc_ambient_functions 𝒜 (p ≫ i) v hv ha m ε x b hpatch
  have hcoord (l : {l : γ // l ≠ o}) :
      ∃ F : ({l : β // l ≠ b} → ℂ) → ℂ,
        ∀ᶠ y in 𝓝 x, F (ψ y) = ρ y l ∧ ContDiffAt ℂ ∞ F (ψ y) := by
    let a := Proj.awayToSection ℬ (w o) (Away.isLocalizationElem (hw o) (hw l))
    obtain ⟨s, hden, t, D, hD, hst⟩ := clock_stalk_ratio i U hU V e
      ⟨p (m x), hvx⟩ (i.stalkMap_surjective _) (j.appLE W V e' a)
    obtain ⟨F, hF, hsf⟩ := hext s
    obtain ⟨G, hG, htg⟩ := hext t
    have hd := ambient_denominator U hU _ (e hvx) s hden
    have hne : ∀ᶠ y in 𝓝 x, (p ≫ i) (m y) ∈ (Proj 𝒜).basicOpen s :=
      ((p ≫ i).continuous.continuousAt.comp hm).eventually
        (((Proj 𝒜).basicOpen s).isOpen.eventually_mem hd)
    refine ⟨fun z => G z / F z, ?_⟩
    have hn := (p.continuous.continuousAt.comp hm).eventually (D.isOpen.eventually_mem hD)
    filter_upwards [hnear, hsf, htg, hne, hn] with y hy h₁ h₂ h₃ h₄
    have h4 : F (ψ y) ≠ 0 := by
      rw [h₁ (e hy), ← isUnit_iff_ne_zero, isUnit_map_iff,
        ← M.mem_basicOpen _ (m y) (show m y ∈ (p ≫ i) ⁻¹ᵁ U from e hy),
        ← Scheme.preimage_basicOpen]
      exact h₃
    refine ⟨?_, hG.contDiffAt.div hF.contDiffAt h4⟩
    have H := congrArg (p.stalkMap (m y)) (hst (p (m y)) h₄ hy)
    rw [p.germ_stalkMap_apply, p.germ_stalkMap_apply] at H
    simp only [map_mul, ambient_germ_pull] at H
    rw [div_eq_iff h4, mul_comm, h₁ (e hy), h₂ (e hy)]
    have ht' : (p ≫ j) (m y) ∈ Proj.basicOpen ℬ (w o) := e' hy
    simp only [ρ, nativeDiscPatchEval, dite_eq_left ht']
    exact (congrArg (ε y) H).trans (map_mul (ε y) _ _)
  choose F hF using hcoord
  refine ⟨fun z l => F l z, ?_⟩
  filter_upwards [hnear, eventually_all.mpr hF] with y hy h
  exact ⟨e' hy, funext fun l => (h l).1, contDiffAt_pi.mpr fun l => (h l).2⟩

open private restricted_atlas from OriginalDiscPullbackMetricSources

/-- Obtain the two signs in the same chart and apply the
affine argument before taking the pointwise terminal limits. -/
theorem native_disc_iso_restart : nativeDiscIsoRestartContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ _ v hv w hw had hbw M X _ p₀ i _ j Y _ _ _ m ε _ Ω hm hΩ
    E _ _ _ _ _ hn _ B₀ χ T I flow h R f ν g hsol hreg hT hR hj hd hb hg
    κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a P o P₁ hc hu hZ Z D ψ ρ hpot hpa S hq d
  have hend (y : Ω) (u : TangentSpace 𝓘(ℝ, E) y) :
      0 ≤ B₀ y ![u, J y u] + T * χ y ![u, J y u] := by
    let p := y.val
    let x := c p p
    have hx : x ∈ (c p).target := (c p).map_source (hu p).1
    have hz := (hu p).2.2.2
    have hxs : x ∈ (S p).target := (c p).map_subtype_source (s := Ω) hn (x := y) (hu p).1
    have hy : (S p).symm x = y := by
      apply (S p).left_inv (x := y)
      rw [show (S p).source = Subtype.val ⁻¹' (c p).source from (c p).subtypeRestr_source hn]
      exact (hu p).1
    have hi := hm.1.continuousAt.comp ((c p).continuousAt_symm hx)
    obtain ⟨hm', _, hp₁, hnn⟩ := hpot p x hz
    obtain ⟨Λ, hΛ⟩ := native_disc_morphism_lift_germ 𝒜 𝒞 v hv v' hv' had p₀ i (π ≫ i')
      (m ∘ (c p).symm) (fun z => ε ((c p).symm z)) x (a p) (o p) hi (hZ p x hz) hm'
    have hψ : ContDiffAt ℂ ∞ (ψ p) x := contDiffAt_pi.mpr fun l => (hZ p x hz).2.2 l
    have heρ : Λ ∘ ψ p =ᶠ[𝓝 x] ρ p := hΛ.mono fun _ h' => h'.2.1
    have hρ : ContDiffAt ℂ ∞ (ρ p) x :=
      (hΛ.self_of_nhds.2.2.comp x hψ).congr_of_eventuallyEq heρ.symm
    have ha := (native_disc_pullback (ρ p) (P₁ p) x (hρ.of_le (by simp)) hp₁).2
    have hr := ComplexManifold.maximalAtlas_real (restricted_atlas Ω hn (c p) (hc p))
    have hh : (S p).MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
    suffices goal : ∀ u : TangentSpace 𝓘(ℝ, E) ((S p).symm x),
        let e := ![u, J ((S p).symm x) u]
        0 ≤ B₀ ((S p).symm x) e + T * χ ((S p).symm x) e by
      rw [hy] at goal
      exact goal u
    intro z
    obtain ⟨l, rfl⟩ := (hh.symm.mfderiv_bijective hxs).2 z
    exact (hnn _).trans_eq ((ha l).symm.trans (hq p x ⟨hz, hxs⟩ l).2)
  obtain ⟨q, k, _, _, _, hp⟩ := native_disc_iso_pole 𝒜 ℬ v hv w hw had hbw p₀ i j m ε Ω hm
    hΩ hn B₀ χ T hend c U a P hc hu hZ (fun p z hz => (hpot p z hz).2.1) hpa
    (fun p z hz w => (hq p z hz w).1)
  have path : nativeDiscAffineClockPath h f g R B₀ χ T := by
    refine ⟨(hj f (by simp)).continuousOn, hR, ?_, fun t ht =>
      ⟨(hg t ht).1.1, (hg t ht).2.1⟩, hb, ?_⟩
    · intro t ht x
      rw [← (hg t ht).2.2 x]
      exact hd t ht x
    intro r hr
    obtain ⟨L, _, hL⟩ := hp r hr
    exact ⟨L, hL⟩
  obtain ⟨hcurv, hrestart⟩ := native_disc_curvature_restart h flow f ν R B₀ χ T hsol
    hreg path hend (fun t ht => (hg t ht).1.2) (fun t ht => (hg t ht).2.2) hj
  refine ⟨path, hend, hcurv, hrestart, ?_⟩
  have hlim (x : Ω) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ∃ l : ℝ, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 l) ∧
        Tendsto (fun t => (T - t) * ν t x) (𝓝[<] T) (𝓝 0) ∧
        ∀ t ∈ Ioo s T, 0 ≤ (T - t) * ν t x + f t x - l +
          d * (T * Real.log (T / t) - (T - t)) := by
    obtain ⟨C, hC, hu', _⟩ := native_disc_affine_speed h f g R B₀ χ T path hend s hs
    have sub (t : ℝ) (ht : t ∈ Ioo s T) : t ∈ Ioo 0 T := ⟨hs.1.trans ht.1, ht.2⟩
    have he := (native_disc_affine_concavity h f g R B₀ χ T path x).2.2
    exact native_disc_clock_endpoint (fun t => f t x) (fun t => ν t x) s T C d hs.1 hs.2 hC.le
      (fun t ht => hd t (sub t ht) x)
      (fun t ht => by
        have hh := hu' t ⟨ht.1.le, ht.2⟩ x
        rw [(hg t (sub t ht)).2.2 x]
        exact ⟨(abs_le.mp hh.1).1, hh.2.1⟩)
      (fun t ht b hb' => by
        rw [(hg t (sub t ht)).2.2 x]
        exact he t (sub t ht) b (sub b hb'))
  choose φ hf using fun x => hlim x (T / 2) ⟨half_pos hT, half_lt_self hT⟩
  refine ⟨φ, fun x => ⟨(hf x).1, (hf x).2.1, ?_⟩⟩
  intro t ht
  have h₁ := half_lt_self ht.1
  obtain ⟨l, h₁', _, h₂⟩ := hlim x (t / 2) ⟨half_pos ht.1, h₁.trans ht.2⟩
  rw [tendsto_nhds_unique (hf x).1 h₁']
  exact h₂ t ⟨h₁, ht.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_restart))

end DifferentialGeometry.PDE.RicciFlow
end
