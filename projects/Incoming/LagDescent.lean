/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
Adapted from Peng Lu’s marking descent and the terminal comparisons.
-/
import IncomingTerminal
import OriginalDiscMarkingRowglueSources
import HeatTrial
import LagResidual
import OpenApproximation
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcomposition

/-! # Continuity of the normalized potential by terminal heat

Use the very same potential on the resolution in the smooth limit
and the upper semicontinuous descent. Ordinary connectedness is used
before substituting the descended function on the retained open.
-/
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

open MMPCheck
open scoped BoundedContinuousFunction

set_option maxHeartbeats 4000000 in
-- Match the resolution, discrepancy, slope, charts and scalar solution in both applications.
/-- The normalized terminal potential is the pullback of a bounded upper
semicontinuous function on the target. The submean inequality is on the
resolution. Heat comparison proves continuity on the whole target. -/
theorem _root_.MMPCheck.lag_descent :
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
      ∀ {X' : Scheme.{0}} [IsIntegral X'] (π : X ⟶ X') (b' : ℂ →+* Γ(X', ⊤)),
      let p' := p₀ ≫ π
      let b := π.appTop.hom.comp b'
      (∀ y a, ε y (M.presheaf.germ (p' ⁻¹ᵁ ⊤) (m y) (by simp) (p'.app ⊤ (b' a))) = a) →
      (∀ l : β, let V := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v l)
        Nonempty V → IsNoetherianRing Γ(X, V) ∧ IsIntegrallyClosed Γ(X, V) ∧
        ∃ _ : Algebra ℂ Γ(X, V), (∀ a, algebraMap ℂ Γ(X, V) a =
          X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) ∧
          Algebra.trdeg ℂ Γ(X, V) ≤ ↑(n + 2)) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ (T t₀ : ℝ) (_ht : t₀ ∈ Ioo 0 T) (χ : Form E Ω 2) (W₀ : Y → ℝ)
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
        (i' : X' ⟶ Proj 𝒞)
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
      ∀ (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s'] [LocallyOfFiniteType s']
        [IsProper (p' ≫ s')] {N : Type*} [TopologicalSpace N] [T2Space N]
        (pts : Y ≃ {f : Spec (CommRingCat.of ℂ) ⟶ M // f ≫ p' ≫ s' = 𝟙 _})
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      (∀ y, m y = (pts y).val (IsLocalRing.closedPoint ℂ)) →
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      nativeDiscPointConnectedMap q →
      letI : MeasurableSpace Y := borel Y
      letI : BorelSpace Y := ⟨rfl⟩
      let μ₀ := riemannianVolumeMeasure 𝓘(ℝ, E) Y h
      let F := fun t => Function.extend (Subtype.val : Ω → Y) ⇑(f t) (0 : Y → ℝ)
      ∃ Ψ : N → ℝ, Continuous Ψ ∧ (∃ K : ℝ, ∀ z, |Ψ z| ≤ K) ∧
      (∀ p, ∀ (G : ℂ → E) (R' : ℝ), 1 < R' →
        (∀ z ∈ Metric.ball (0 : ℂ) R', ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
        let V := fun z => Ψ (q ((c p).symm (G z))) + P₁ p (ρ p (G z))
        V 0 ≤ Real.circleAverage V 0 1) ∧
      Tendsto (fun t => ∫ y, |F t y - Ψ (q y)| ∂μ₀) (𝓝[<] T) (𝓝 0) ∧
      (∀ x, 0 < W x) ∧ Continuous W ∧
      IsFiniteMeasure (adaptedVolume (h.restrictOpen Ω) W) ∧
      ∃ M₀ c₀ R₀ : ℝ, 0 < c₀ ∧ 0 < R₀ ∧
        (∀ x : Ω, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (Ψ (q x))) ∧ |Ψ (q x)| ≤ M₀) ∧
        ∀ D : TopologicalSpace.Opens Ω,
        (∀ x ∈ D, PosAt C₁ (x : Y) ∨ Function.Injective (fderiv ℂ (ρ x) (c x x))) →
        let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) D.isOpen)
        let h₀ := (h.restrictOpen Ω).restrictOpen D
        let m₀ := fun x : D => W x
        let ψ₀ := fun x : D => Ψ (q x.val)
        let β₀ := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val B₁
        let χ₀ := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val χ
        ∃ k₀ : SmoothRiemannianMetric 𝓘(ℝ, E) D,
          TerminalData h₀ k₀ m₀ ψ₀ β₀ χ₀ T c₀ R₀ ∧
          ∀ (x : D) (v w : TangentSpace 𝓘(ℝ, E) x),
            Tendsto (fun t => ((g t).restrictOpen D).inner x v w) (𝓝[<] T)
              (𝓝 (k₀.inner x v w)) := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis X' _ π b' p' b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq hconn hα hi' had' hiso hR hpa'
    s' _ _ _ N _ _ pts tar hm' q hconnq μ₀ F
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let I := RealTimeInterval.openInterval 0 T t₀ ht
  let flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
  obtain ⟨hsol, _, _, _, _, _, _, _, _, _, _, _, φ, hφ, hprops, Q, hQ,
    W', hne, _, _, _, hfull, _, _, _, gT, _, _, _, _, _, _, _, _, hco, hcw, hterm⟩ :=
    native_disc_iso_marking_rowglue 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis π b' hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
      s' pts tar hm' hconnq.1
  obtain ⟨husc, he, _, _, hchart, hcirc, _, _, _, _, _, ⟨Ψ, _, hmax, _, _, hagree⟩,
    _, hΩfull, _, ⟨K, hK⟩, _, _, hl, _⟩ := hprops
  let P₀ := Function.extend (Subtype.val : Ω → Y) φ (0 : Y → ℝ)
  let H := fun y => limsup P₀ (𝓝[↑Ω] y)
  have hdesc : H = Ψ ∘ q := funext fun y =>
    hagree (q y) (hconnq.2 (q y)).isPreconnected y rfl
  obtain ⟨_, _, _, _, _, path, hend', _, hpaths, _, _, _, _, _, _, _, P', hp, hsl, _⟩ :=
    native_disc_iso_smoothing 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso
      (fun y _ => hR y _ (hu y).2.2.2) (fun y _ => hpa' y)
  obtain ⟨-, hhor⟩ :=
    native_disc_iso_horizontal 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  obtain ⟨c₁, _, hpos₁, _, hle⟩ := hhor t₀ ht
  obtain ⟨C, hC, hres⟩ :=
    lag_residual flow hsol ht path (hpaths t₀ ht).1 hend' hend hpos₁
      (fun t ht' x => (hle t ht' x).2)
  have hsurj : Function.Surjective q := fun y => by
    obtain ⟨z, hz, _⟩ := hmax y
    exact ⟨z, hz⟩
  have hcont : Continuous Ψ := by
    refine open_approximation h c U (fun y => P₁ y ∘ ρ y) (fun y => (hc y).1) hu
      (fun y z hz => (hchart y z hz).2.1.continuousAt) H husc ⟨K, hK⟩ hcirc Ω W'
      hΩfull (hfull (h.restrictOpen Ω)) hconnq.1 hsurj hdesc ht.2 (C := C) ?_
    intro s hs
    have hs' : s ∈ Ioo 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    let L := fun t => (T - t) • ν t + f t
    refine heat_trial flow hsol hs.2 (hsl s hs') L hC (hres s hs)
      (Subtype.val : W' → Ω) (fun x : W' => q x.val.val) Ψ ?_ ?_
    · intro x
      have hx : φ x.val = Ψ (q x.val.val) := (he x.val).symm.trans (congrFun hdesc _)
      have hlimx := (hφ x.val).2.add (hφ x.val).1
      rw [zero_add, hx] at hlimx
      exact hlimx
    intro u'
    obtain ⟨_, _, hX, _, _, _, _, hmain⟩ := @hterm hco hcw
    obtain ⟨e', he', k', htr, _⟩ := hmain (fun y => (hconnq.2 y).isPreconnected)
    obtain ⟨hct, hlimu⟩ := (htr s hs').1.2 u'
    refine ⟨_, hct.comp e'.symm.continuous, fun x => ?_⟩
    have hsx : e'.symm (q x.val.val) = _ :=
      (congrArg e'.symm (he' x).symm).trans (e'.symm_apply_apply _)
    simp only [Function.comp_apply, hsx]
    refine (hlimu x).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht'
    exact (hQ s hs' u').2.2 _ (hp s hs' u').1
      (congrArg DFunLike.coe (hp s hs' u').2.1) t ⟨ht'.1.le, ht'.2⟩ x.val
  obtain ⟨hw, cw, hwf, φ', M₀, c₀, R₀, hpos, hr₀, hφ', reg⟩ :=
    incoming_terminal 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  have hid : φ' = fun x : Ω => Ψ (q x) := by
    funext x
    exact (tendsto_nhds_unique (hφ' x).1 (hφ x).1).trans
      ((he x).symm.trans (congrFun hdesc x.val))
  rw [hid] at hφ' reg
  refine ⟨Ψ, hcont, ⟨K, ?_⟩, ?_, ?_, hw, cw, hwf, M₀, c₀, R₀, hpos, hr₀, hφ', reg⟩
  · intro z
    obtain ⟨y, -, hy⟩ := hmax z
    rw [← hy]
    exact hK y
  · intro p G R' hR' hG
    have bound : let V := fun z => H ((c p).symm (G z)) + P₁ p (ρ p (G z))
                 V 0 ≤ Real.circleAverage V 0 1 := hcirc p G R' hR' hG
    rw [hdesc] at bound
    exact bound
  · change Tendsto (fun t => ∫ y, |F t y - (Ψ ∘ q) y| ∂μ₀) _ _
    rw [← hdesc]
    exact hl

end DifferentialGeometry.PDE.RicciFlow
end
