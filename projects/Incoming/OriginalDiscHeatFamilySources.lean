/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscHeatFamily
import OriginalDiscLogGeometrySources

/-! # Proper scalar heat and reverse Poincaré from the original data -/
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

open scoped BoundedContinuousFunction

/-- Proper heat on the same resolution without any Sobolev input.
The last clause identifies the estimate on that same family
whenever the uniform support inequality has been obtained. -/
def nativeDiscIsoHeatContract : Prop :=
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
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      let d : ℝ := Module.finrank ℝ E
      let R₀ := fun x => Real.exp (-(ν t₀ x) / 2)
      IsSolutionOn flow ∧
      nativeDiscAffineClockPath (g t₀) f g R₀ B₀ χ T ∧
      (∀ x, ∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
        0 ≤ B₀ x e + T * χ x e) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, -(d / (2 * t)) ≤ flow.scalar t x) ∧
      (∀ s ∈ Ioo 0 T, nativeAffinePotentialPath flow s T f ν ∧
        ∀ t ∈ Ico s T, ∀ x, -(d / (2 * s)) ≤ flow.scalar t x) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, ∀ x, |f t x| ≤ C) ∧
      (∃ φ : Ω → ℝ, ∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x)) ∧
        Tendsto (fun t => (T - t) * ν t x) (𝓝[<] T) (𝓝 0)) ∧
      (∃ (F : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (K : ℝ), (∀ x, F x = 1 - Real.log (∏ i, r x i)) ∧
        0 ≤ K ∧ ∀ a d : ℝ, 0 < a → 0 ≤ d → a + d < T →
        exceptionalSlabBounds flow a d F ∧
        (∫ u, ∫ x, normGradSqFun (g (a + u)) F x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g (a + u)) ∂timeMeasure d) ≤ d * K ∧
        ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc a (a + d), ∀ x : Ω, ∀ u : TangentSpace 𝓘(ℝ, E) x,
          let L := Real.exp (-(N : ℝ)) * (∏ i, r x i) ^ N
          L * (h.restrictOpen Ω).inner x u u ≤ (g t).inner x u u ∧
          L * (g t).inner x u u ≤ (h.restrictOpen Ω).inner x u u) ∧
      (∃ V : ℝ, ∀ t ∈ Ioo 0 T, let μt := riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g t)
        IsFiniteMeasure μt ∧ μt.real univ ≤ V) ∧
      (∀ s b : ℝ, 0 < s → s ≤ b → b < T → slabLogLaplacian flow s (b - s)) ∧
      (∀ (W' : TopologicalSpace.Opens Ω) (V : M.Opens), Nonempty W' →
        (∀ x : Ω, x ∈ W' ↔ m x.val ∈ V) →
        ∀ a : ℝ, 0 ≤ a → nativeUniformOpenLog flow a T W') ∧
      nativeVarianceGeometry flow 0 T ∧
      ∃ P : ℝ → ℝ → (Ω →ᵇ ℝ) → Ω →ᵇ ℝ,
        (∀ s ∈ Ioo 0 T, ∀ f : Ω →ᵇ ℝ,
          nativeContinuousHeat flow s T (fun t x => P s t f x) ∧ P s s f = f ∧
          ∀ V, nativeContinuousHeat flow s T V → V s = f →
            ∀ t ∈ Ico s T, ∀ x, P s t f x = V t x) ∧
        (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab flow s b T ∧
          nativeForcingHeat flow s b T P) ∧
        (∀ s ∈ Ioo 0 T, ∀ w ∈ Ioo s T, ∀ t ∈ Ioo w T, ∀ f, P w t (P s w f) = P s t f) ∧
        (∀ s ∈ Ioo 0 T, ∀ t ∈ Ico s T, ∀ x : Ω,
          ∃ F : (Ω →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f, F f = P s t f x) ∧ F 1 = 1 ∧
            (∀ f : Ω →ᵇ ℝ, (∀ y, 0 ≤ f y) → 0 ≤ F f) ∧ ∀ f, |F f| ≤ ‖f‖) ∧
        (∀ s ∈ Ioo 0 T, ∀ f : Ω →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x,
          2 * (t - s) * normGradSqFun (g t) (P s t f) x ≤
            P s t (f * f) x - P s t f x ^ 2) ∧
        (PreconnectedSpace Ω → ∀ a ∈ Ioo 0 T, ∀ q C : ℝ, 1 < q → 0 < C →
          (∀ t ∈ Ioo a T, nativeSupportAll (g t) (1 - 1 / q) C) →
          ∃ K : ℝ, 0 < K ∧ nativeScalarSmoothing flow a T
            (fun r t => K / (t - r) ^ (q / (q - 1))) (fun r => K / (T - r) ^ (q / (q - 1))) ∧
            ∀ s ∈ Ico a T, ∀ f : Ω →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∀ t ∈ Ioo s T, ∀ x,
              P s t f x ≤ K / (t - s) ^ (q / (q - 1)) *
                ∫ y, f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g s))

open private proper_clock from OriginalScalarPathsSources

/-- The heat family is selected once, with no terminal metric,
density or heat smoothing in its construction. -/
theorem native_disc_iso_heat : nativeDiscIsoHeatContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq I flow d R₀
  obtain ⟨hsol, path, hsign, hsc, hres, hbound, hlim', hact, hvol, hslab, hopen,
    O', L', Q, _, _, hlev⟩ :=
    native_disc_iso_geometry 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq
  have hgeom : nativeVarianceGeometry flow 0 T := by
    refine ⟨Subset.rfl, ?_⟩
    intro s b hs hsb hb
    obtain ⟨F, _, _, _, hcut⟩ := hact
    have hc := hcut s (b - s) hs (sub_nonneg.mpr hsb.le) (by linarith only [hb])
    refine ⟨(hlev s b hs hsb hb).2.2.2, hslab s b hs hsb.le hb, ⟨F, hc.1⟩,
      d / (2 * s), by unfold d; positivity, ?_⟩
    intro t ht'
    exact (hres s ⟨hs, hsb.trans hb⟩).2 t ⟨ht'.1.le, ht'.2.trans hb⟩
  have hu (s) (hs : s ∈ Ioo 0 T) := native_heat_from_geometry flow hsol 0 s T hs.1 hs.2 hgeom
  obtain ⟨P₀, hP, hsmooth, hj⟩ := native_disc_heat_family flow T (by
    intro s hs f
    obtain ⟨U, hU, h₀, _, hun⟩ := (hu s hs).1 ‖f‖ f f.continuous (norm_nonneg _)
      (fun x => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    exact ⟨U, hU, h₀, hun⟩)
  have clocks (s) (hs : s ∈ Ioo 0 T) := proper_clock flow hgeom hs.1 hs.2
  have ops (s) (hs : s ∈ Ioo 0 T) := native_proper_heat_operators flow s T P₀ hsol
    (fun t ht' => (clocks t ⟨hs.1.trans_le ht'.1, ht'.2⟩).2.2.2.2)
    (fun t ht' f => ⟨(hP t ⟨hs.1.trans_le ht'.1, ht'.2⟩ f).1,
      (hP t ⟨hs.1.trans_le ht'.1, ht'.2⟩ f).2.1⟩)
  have hlin (s) (hs : s ∈ Ioo 0 T) := (ops s hs).2.2 s ⟨le_rfl, hs.2⟩
  refine ⟨hsol, path, hsign, hsc, hres, hbound, hlim', hact, hvol, hslab, hopen, hgeom,
    P₀, hP, fun s hs b hb => ⟨(clocks s hs).2.2.2.2 b hb,
      (ops s hs).1 s ⟨le_rfl, hs.2⟩ b hb⟩,
    fun s hs => (ops s hs).2.1 s ⟨le_rfl, hs.2⟩, hlin, ?_, ?_⟩
  · intro s hs f t ht' x
    obtain ⟨u, hu', he⟩ := (hP s hs f).1.2.1
    obtain ⟨w, hw', he'⟩ := (hP s hs (f * f)).1.2.1
    have hsq (r) (hr : r ∈ Ioo s T) (z : Ω) : u r z ^ 2 ≤ w r z := by
      obtain ⟨F, hF, h₁, hp, _⟩ := hlin s hs r ⟨hr.1.le, hr.2⟩ z
      rw [← he r hr z, ← he' r hr z]
      exact hj s r z F hF h₁ hp f
    have hcap' (r) (hr : r ∈ Ioo s T) (z : Ω) : |u r z| ≤ ‖f‖ := by
      obtain ⟨F, hF, _, _, hnorm⟩ := hlin s hs r ⟨hr.1.le, hr.2⟩ z
      rw [← he r hr z]
      exact (congrArg abs (hF f).symm).trans_le (hnorm f)
    have hv := native_log_variance flow hsol s T (clocks s hs).2.1 u w hu' hw' hsq
      ‖f‖ (norm_nonneg _) hcap' t ht' x
    have heq : ⇑(P₀ s t f) = ⇑(u t) := funext (he t ht')
    rw [heq, show P₀ s t (f * f) x = w t x from he' t ht' x]
    exact hv
  intro hconn a ha q C hqq hC hsup
  have hB : 0 ≤ d / (2 * a) := by
    unfold d
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) ha.1.le)
  obtain ⟨K, hK, hsm⟩ := (hu a ha).2 hconn q C (d / (2 * a)) hqq hC hB
    (fun t ht' => (hres a ha).2 t ⟨ht'.1.le, ht'.2⟩) hsup
  exact ⟨K, hK, hsm, hsmooth a ha _ _ hsm⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_heat))

end DifferentialGeometry.PDE.RicciFlow
end
