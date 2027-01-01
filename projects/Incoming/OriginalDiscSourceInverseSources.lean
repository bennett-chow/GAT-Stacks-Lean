/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse
import OriginalDiscVerticalLeviSources

/-! # Endpoint signs from the two ambient potentials -/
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

/-- The initial form is strictly positive only on the given
open. Both endpoint signs on the whole resolution are derived
from their local ambient potentials and the original dense locus. -/
def nativeDiscPositiveActionContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
      ∀ O : X.Opens, Nonempty O → IsIso (p₀ ∣_ O) →
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {δ : Type*} [Fintype δ] (r : Y → δ → ℝ) (α : δ → ℝ) (Ω : TopologicalSpace.Opens Y)
      (D₀ : δ → M.Opens), nativeDiscLocalValues m ε →
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) →
      (∀ y l, r y l ≤ 1) →
      (∀ y l, ∃ (V : M.Opens) (s : Γ(M, V)) (u : Y → ℝ),
        m y ∈ V ∧ ContinuousAt u y ∧ 0 < u y ∧
        (∀ t ∈ V, t ∈ D₀ l ↔ t ∈ M.basicOpen s) ∧
        ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ V,
          r x l = u x * ‖ε x (M.presheaf.germ V (m x) hx s)‖ ^ 2) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) [SigmaCompactSpace Ω],
      ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y), CanonicalKahlerPotential.IsKahler h →
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y l)) →
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
      (∀ p, ∃ b : OpenPartialHomeomorph Y (Model (n + 2)),
        p ∈ b.source ∧ b p = 0 ∧
        ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ b b.source ∧
        ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ b.symm b.target ∧
        ∃ (J₀ : Finset δ) (k : δ → Fin (n + 2)),
          Set.InjOn k (J₀ : Set δ) ∧ nativeDiscAxisGerms r p b J₀ k) →
      ∀ b : ℂ →+* Γ(X, ⊤),
      (∀ y a, ε y (M.presheaf.germ (p₀ ⁻¹ᵁ ⊤) (m y) (by simp) (p₀.app ⊤ (b a))) = a) →
      (∀ l : β, let V := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v l)
        Nonempty V → IsNoetherianRing Γ(X, V) ∧ IsIntegrallyClosed Γ(X, V) ∧
        ∃ _ : Algebra ℂ Γ(X, V), (∀ a, algebraMap ℂ Γ(X, V) a =
          X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) ∧
          Algebra.trdeg ℂ Γ(X, V) ≤ ↑(n + 2)) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ {I : RealTimeInterval} (flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (χ : Form E Ω 2)
        (W₀ : Y → ℝ) (T C : ℝ),
      let g := flow.family.metric
      IsSolutionOn flow → Ioo 0 T ⊆ I.regular → 0 < T → B₀ + T • χ = B₁ →
      Continuous W₀ → (∀ y, 0 < W₀ y) → 0 ≤ C →
      ContinuousOn (fun p : ℝ × Ω => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Ω => ν p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ t ∈ Ioo 0 T, ∀ x, |f t x| ≤ C) →
      (∀ s b : ℝ, 0 < s → s ≤ b → b < T →
        ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ Icc s b, ∀ x, |ν t x| ≤ V) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
        ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x /
          (W₀ x * ∏ i, r x i ^ (α i)))) →
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ)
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
      (∀ p, ∀ z ∈ U p, ∃ (V : M.Opens) (hV : m ((c p).symm z) ∈ V)
        (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
        let t := fun y => (c p).symm y
        let ξ := fun y (hy : m (t y) ∈ V) l =>
          ε (t y) (M.presheaf.germ V (m (t y)) hy (u l))
        DifferentiableAt ℂ F (ξ z hV) ∧
          ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, F (ξ y hy) = y) →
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
        (∀ w, nativeDiscLevi (P₁ p ∘ ρ p) z w = B₁ x ![d w, J x (d w)]) ∧
        (∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi L z w)) →
      ∃ (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (K : ℝ), (∀ x, F x = 1 - Real.log (∏ i, r x i)) ∧
        0 ≤ K ∧ ∀ a d : ℝ, 0 < a → 0 ≤ d → a + d < T →
        exceptionalSlabBounds flow a d F ∧
        (∫ u, ∫ x, normGradSqFun (g (a + u)) F x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g (a + u)) ∂timeMeasure d) ≤ d * K ∧
        ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc a (a + d), ∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) x,
          let L := Real.exp (-(N : ℝ)) * (∏ i, r x i) ^ N
          L * (h.restrictOpen Ω).inner x u u ≤ (g t).inner x u u ∧
          L * (g t).inner x u u ≤ (h.restrictOpen Ω).inner x u u

open private regular_dense_at restricted_twist from OriginalDiscVerticalLeviSources
open private twisted_continuous from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVerticalLevi

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
local notation "II" => 𝓘(ℝ, E)

private lemma dense_sign (Ω : TopologicalSpace.Opens Y)
    (hd : ∀ q, ∃ᶠ y in 𝓝 q, y ∈ Ω) (Θ : Form E Y 2) (ht : IsClosedReal11 Θ)
    (h : ∀ p ∈ Ω, ∀ u : TangentSpace II p, 0 ≤ Θ p ![u, J p u]) :
    IsSemipositive11 Θ := by
  refine ⟨ht.2, ?_⟩
  intro p
  let c := chartAt E p
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) p
  have hr := ComplexManifold.maximalAtlas_real hc
  have hm : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  have hp : p ∈ c.source := mem_chart_source E p
  have hx := c.map_source hp
  suffices hq : ∀ u : TangentSpace II (c.symm (c p)),
      0 ≤ Θ (c.symm (c p)) ![u, J (c.symm (c p)) u] by rwa [c.left_inv hp] at hq
  intro u
  have he : ∃ w : E, mfderiv II II c.symm (c p) w = u := (hm.symm.mfderiv_bijective hx).2 u
  obtain ⟨w, rfl⟩ := he
  by_contra! hn
  have hneg := (twisted_continuous Θ c hc _ hx w).eventually (gt_mem_nhds hn)
  obtain ⟨y, hy, hy', hn'⟩ := ((hd p).and_eventually
    ((c.open_source.eventually_mem hp).and ((c.continuousAt hp).eventually hneg))).exists
  have hyΩ : c.symm (c y) ∈ Ω := by rwa [c.left_inv hy']
  exact hn'.not_ge (h _ hyΩ _)

end

/-- Use a different local inverse at each point of the open.
At the deleted points only the two weak signs are asserted. -/
theorem native_disc_positive_action : nativeDiscPositiveActionContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ I flow f ν χ W₀ T C g hsol hreg hT hend
    hW₀ hWpos hC hf hν hd hb hvb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq
  have hden (q : Y) : ∃ᶠ y in 𝓝 q, y ∈ Ω := by
    obtain ⟨_, ho, _⟩ := native_disc_divisor_locus 𝒜 v hv had p₀ i m ε r Ω D₀
      hm.1 hD hΩ hcap hloc
    obtain ⟨d, hd, hz, _, _, I₀, j₀, _, hax⟩ := haxis q
    exact regular_dense_at r Ω ho (fun l => (hr l).continuous) n q d hd hz I₀ j₀ hax
  have hsign (p : Y) (hp : p ∈ Ω) (u : TangentSpace 𝓘(ℝ, E) p) :
      (u ≠ 0 → 0 < C₀ p ![u, J p u]) ∧ 0 ≤ C₁ p ![u, J p u] := by
    let x := c p p
    have hx : x ∈ (c p).target := (c p).map_source (hu p).1
    have hz := (hu p).2.2.2
    have he : (c p).symm x = p := (c p).left_inv (hu p).1
    have hS := native_disc_restricted_frames h Ω hn (c p) (hc p).1
    have hxs : x ∈ (S p).target := by
      rw [show (S p).target = _ from hS.2.1]
      refine ⟨hx, ?_⟩
      change (c p).symm x ∈ Ω
      rwa [he]
    have hi := (hm.1.continuousAt.comp ((c p).continuousAt_symm hx))
    have hu' : (c p).symm x ∈ Ω := by rwa [he]
    obtain ⟨V, hV, d, t, F, hdF, htF⟩ := hξ p x hz
    have hinj := (native_disc_source_inverse 𝒜 p₀ i v hv had (m ∘ (c p).symm)
      (fun z => ε ((c p).symm z)) x (a p) hi ((hΩ _).mp hu') (hZ p x hz)
      V hV d t F hdF htF).2
    obtain ⟨hm', hp₀, hp₁, hnn⟩ := hpot p x hz
    obtain ⟨Λ, hΛ⟩ := native_disc_morphism_lift 𝒜 𝒞 v hv v' hv' had p₀ i (π ≫ i')
      (m ∘ (c p).symm) (fun z => ε ((c p).symm z)) x (a p) (o p) hi (hZ p x hz) hm'
    have hψ : ContDiffAt ℂ ∞ (ψ p) x := contDiffAt_pi.mpr fun l => (hZ p x hz).2.2 l
    have heρ : Λ ∘ ψ p =ᶠ[𝓝 x] ρ p := hΛ.mono fun _ h' => h'.2.1
    have hρ : ContDiffAt ℂ ∞ (ρ p) x :=
      (hΛ.self_of_nhds.2.2.comp x hψ).congr_of_eventuallyEq heρ.symm
    have ha₀ := (native_disc_pullback (ψ p) (P p) x (hψ.of_le (by simp)) hp₀).2
    have ha₁ := (native_disc_pullback (ρ p) (P₁ p) x (hρ.of_le (by simp)) hp₁).2
    obtain ⟨_, e₀, e₁, _⟩ := hq p x ⟨hz, hxs⟩
    suffices hq' : ∀ v : TangentSpace 𝓘(ℝ, E) ((c p).symm x),
        (v ≠ 0 → 0 < C₀ ((c p).symm x) ![v, J ((c p).symm x) v]) ∧
          0 ≤ C₁ ((c p).symm x) ![v, J ((c p).symm x) v] by
      rw [he] at hq'
      exact hq' u
    intro v
    have hd' := (native_disc_pullback_metric h (c p) (hc p).1).1
    have he' : ∃ z : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c p).symm x z = v :=
      (hd'.symm.mfderiv_bijective hx).2 v
    obtain ⟨z, rfl⟩ := he'
    constructor
    · intro hnz
      have hnz' : z ≠ 0 := fun h' => hnz (by rw [h']; exact map_zero _)
      have hdz : fderiv ℂ (ψ p) x z ≠ 0 := fun h' =>
        hnz' (hinj (h'.trans (map_zero _).symm))
      exact (hpa p _ hdz).trans_eq ((ha₀ z).symm.trans ((e₀ z).trans
        (restricted_twist h Ω hn C₀ (c p) (hc p).1 x hxs z)))
    exact (hnn _).trans_eq ((ha₁ z).symm.trans ((e₁ z).trans
      (restricted_twist h Ω hn C₁ (c p) (hc p).1 x hxs z)))
  have hs₀ := dense_sign Ω hden C₀ h₀ (by
    intro p hp u
    by_cases hu' : u = 0
    · subst u
      rw [← C₀.twistedBilinear_apply J, map_zero]
    exact ((hsign p hp u).1 hu').le)
  have hs₁ := dense_sign Ω hden C₁ h₁ fun p hp u => (hsign p hp u).2
  exact native_disc_vertical_action 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO
    m ε r α Ω D₀ hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ hs₀ hs₁
    (fun x u => (hsign _ x.property u).1) haxis b hbase hproj flow f ν χ W₀ T C hsol hreg
    hT hend hW₀ hWpos hC hf hν hd hb hvb hg 𝒞 v' hv' π i' c U a k P o P₁ e Z₀
    hc hu hZ hW hpot hpa hξ hq

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_positive_action))

end DifferentialGeometry.PDE.RicciFlow
end
