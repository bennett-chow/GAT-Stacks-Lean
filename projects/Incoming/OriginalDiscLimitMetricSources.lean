/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitMetric
import OriginalDiscChartLimitSources

/-! # A single terminal metric on the regular comparison open -/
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

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation
open DifferentialGeometry.Geometry.VectorField

/-- One smooth metric on the given open, with chart limits
identified there at every spatial order. -/
def nativeDiscIsoLimitMetricContract : Prop :=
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
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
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
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (χ : Form E Ω 2) (W₀ : Y → ℝ)
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f ν : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      B₀ + T • χ = B₁ → Continuous W₀ → (∀ y, 0 < W₀ y) →
      let W := fun x : Ω => W₀ x * ∏ i, r x i ^ (α i)
      let L := fun x z => logDensityE (h.restrictOpen Ω) x z +
        Real.log (W ((extChartAt 𝓘(ℝ, E) x).symm z))
      (∀ (x : Ω) (u w : TangentSpace 𝓘(ℝ, E) x),
        χ x ![u, w] = 2 * modelDdc (L x) (extChartAt 𝓘(ℝ, E) x x) u w) →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) →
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
      ConnectedSpace Y → (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒞 (p₀ ≫ π ≫ i') v' hv' (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (o p)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      IsSolutionOn flow ∧
      (∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ Ω ∧ Dense V ∧ ∀ y ∈ V, PosAt C₁ y) ∧
      ∀ W : TopologicalSpace.Opens Ω,
        (∀ x ∈ W, PosAt C₁ (x : Y) ∨ Function.Injective (fderiv ℂ (ρ x) (c x x))) →
        let gW := fun t => (g t).restrictOpen W
        ∃ hT : SmoothRiemannianMetric 𝓘(ℝ, E) W,
          (∀ (x : W) (v w : TangentSpace 𝓘(ℝ, E) x),
            Tendsto (fun t => (gW t).inner x v w) (𝓝[<] T) (𝓝 (hT.inner x v w))) ∧
          ∀ x : W,
            let q := chartAt E x
            let H := fun t => pullbackMetricCoefficients (gW t) q.symm
            let Q := pullbackMetricCoefficients hT q.symm
            nativePositiveChart q.target Q ∧ TendstoLocallyUniformlyOn H Q (𝓝[<] T) q.target ∧
            ∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (H t))
              (iteratedFDeriv ℝ k Q) (𝓝[<] T) q.target ∧
            ∀ V : Set E, IsCompact V → V ⊆ q.target → ∀ σ ∈ Ioo 0 T,
              ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
                ‖iteratedFDeriv ℝ k Q z - iteratedFDeriv ℝ k (H t) z‖ ≤ B * (T - t)

private theorem terminal_agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {G H : E → E →L[ℝ] E →L[ℝ] ℝ} (hp : nativePositiveChart U G)
    (he : EqOn H G U) : nativePositiveChart U H := by
  have hg (z) (hz : z ∈ U) : H =ᶠ[𝓝 z] G := he.eventuallyEq_of_mem (hp.1.1.mem_nhds hz)
  have hs (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ H z :=
    (hp.2 z hz).1.congr_of_eventuallyEq (hg z hz)
  refine ⟨⟨hp.1.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun z hz _ _ => ((hs z hz).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  · intro z hz a b
    simp only [he hz]
    exact hp.1.2.2.1 z hz a b
  · intro z hz a b
    simp only [he hz]
    exact hp.1.2.2.2.1 z hz a b
  · intro z hz a b u
    have hd (v w) : fderiv ℝ (fun p => H p v w) z = fderiv ℝ (fun p => G p v w) z := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hg z hz] with p h using by rw [h]
    rw [hd, hd, hd]
    exact hp.1.2.2.2.2 z hz a b u
  intro z hz
  refine ⟨hs z hz, ?_⟩
  rw [he hz]
  exact (hp.2 z hz).2

private theorem terminal_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {G H : E → E →L[ℝ] E →L[ℝ] ℝ} (ho : IsOpen U)
    (he : EqOn G H U) (k : ℕ) :
    EqOn (iteratedFDeriv ℝ k G) (iteratedFDeriv ℝ k H) U := by
  intro z hz
  exact ((he.eventuallyEq_of_mem (ho.mem_nhds hz)).iteratedFDeriv ℝ k).eq_of_nhds

/-- Restrict each actual metric before taking limits. The
subtype chart has the original target intersected with the
inverse image of the chosen open set. -/
theorem native_disc_iso_limit_metric : nativeDiscIsoLimitMetricContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq hconn hα hi' had' hiso hR hpa' I flow
  obtain ⟨hsol, hdense, hcharts⟩ :=
    native_disc_iso_terminal_chart 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  refine ⟨hsol, hdense, ?_⟩
  intro W' hp gW
  let q := fun x : W' => chartAt E x
  let H := fun (x : W') t => pullbackMetricCoefficients (gW t) (q x).symm
  let P := fun (x : W') t => pullbackMetricCoefficients (g t) (chartAt E (x : Ω)).symm
  have he (x : W') (t : ℝ) : EqOn (H x t) (P x t) (q x).target :=
    (native_disc_restricted_frames (g t) W' ⟨x⟩ (chartAt E (x : Ω))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) _)).2.2.1
  have hh (x : W') := by
    have hs := (hcharts W' W'.isOpen hp x).2
    have ht' : (q x).target =
        (chartAt E (x : Ω)).target ∩ (chartAt E (x : Ω)).symm ⁻¹' (W' : Set Ω) :=
      (native_disc_restricted_frames (g t₀) W' ⟨x⟩ (chartAt E (x : Ω))
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) _)).2.1
    rw [← ht'] at hs
    exact hs
  choose Q hQ hlim hr using hh
  have hl (x : W') : TendstoLocallyUniformlyOn (H x) (Q x) (𝓝[<] T) (q x).target :=
    (hlim x).congr fun t => (he x t).symm
  obtain ⟨hT, hconv, hTQ, _⟩ :=
    native_disc_limit_metric gW T Q (fun x => ⟨hQ x, hl x⟩)
  refine ⟨hT, hconv, ?_⟩
  intro x c' H' Q'
  refine ⟨terminal_agree (hQ x) (hTQ x), (hl x).congr_right (hTQ x).symm, ?_⟩
  intro k'
  have hj := terminal_jets c'.open_target (hTQ x) k'
  have hJ (t) := terminal_jets c'.open_target (he x t) k'
  refine ⟨((hr x k').1.congr fun t => (hJ t).symm).congr_right hj.symm, ?_⟩
  intro V hV hsub σ hσ
  obtain ⟨B', hb', hB⟩ := (hr x k').2 V hV hsub σ hσ
  refine ⟨B', hb', ?_⟩
  intro t ht' z hz
  change ‖iteratedFDeriv ℝ k' (pullbackMetricCoefficients hT (q x).symm) z -
    iteratedFDeriv ℝ k' (H x t) z‖ ≤ _
  rw [hj (hsub hz), hJ t (hsub hz)]
  exact hB t ht' z hz

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_limit_metric))

end DifferentialGeometry.PDE.RicciFlow
end
