/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndHeat
import OriginalDiscEndNetsSources

/-! # Sharp intrinsic limit for the original resolution heat -/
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

open scoped BoundedContinuousFunction

/-- Intrinsic regular pair convergence and the uniform dual distance limit
for the original potential, metric, heat operator and physical volumes. -/
def nativeDiscIsoEndHeatContract : Prop :=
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
      letI : MeasurableSpace Y := borel Y
      letI : BorelSpace Y := ⟨rfl⟩
      ∃ φ : Ω → ℝ, (∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x)) ∧
        Tendsto (fun t => (T - t) * ν t x) (𝓝[<] T) (𝓝 0)) ∧
      ∃ P : ℝ → ℝ → (Ω →ᵇ ℝ) → Ω →ᵇ ℝ,
        (∀ s ∈ Ioo 0 T, ∀ f : Ω →ᵇ ℝ,
          nativeContinuousHeat flow s T (fun t x => P s t f x) ∧ P s s f = f ∧
          ∀ V, nativeContinuousHeat flow s T V → V s = f →
            ∀ t ∈ Ico s T, ∀ x, P s t f x = V t x) ∧
        ∀ W : TopologicalSpace.Opens Ω,
          (∀ x ∈ W, PosAt C₁ (x : Y) ∨ Function.Injective (fderiv ℂ (ρ x) (c x x))) →
          let ψ := φ ∘ (Subtype.val : W → Ω)
          ∃ (hT : SmoothRiemannianMetric 𝓘(ℝ, E) W) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ),
            CanonicalKahlerPotential.IsKahler hT ∧
            canonicalFundamentalForm hT =
              DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val B₁ +
                manifoldDdc J ψ hψ ∧
            nativeTerminalMetricLimit flow T W hT ∧
            ∀ V : M.Opens, Nonempty W → (∀ x : Ω, x ∈ W ↔ m x.val ∈ V) →
              PreconnectedSpace Ω ∧ PreconnectedSpace W ∧
              ∀ [PreconnectedSpace Ω] [PreconnectedSpace W],
              let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace W := hT.toPseudoMetricSpace
              let X := UniformSpace.Completion W
              let ι : W → X := fun x => x
              let G := Set.range ι
              let m := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g r)
              let e := fun s => riemannianEDistOf (g s)
              CompactSpace X ∧
              (∀ x y : W, Tendsto (fun t => e t x.val y.val) (𝓝[<] T)
                (𝓝 (riemannianEDistOf hT x y))) ∧
              ∀ a ∈ Ioo 0 T, ∃ (K : ℝ) (k : ∀ r, X → Lp ℝ 2 (m r)), 0 < K ∧
                let H := fun s (f : Ω →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (m s) (k s z)
                (∀ s ∈ Ico a T,
                  nativeHeatRowFamily (m s) (Subtype.val : G → X)
                    (K / (T - s) ^ (Module.finrank ℝ E : ℝ)) (T - s)
                    (fun y f => H s f y.val) (k s) ∧
                  ∀ f, Continuous (H s f) ∧ ∀ x : W,
                    Tendsto (fun t => P s t f x.val) (𝓝[<] T) (𝓝 (H s f (ι x)))) ∧
                let unit := fun s (f : Ω →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e s u v
                let Z := fun s => {u : X → ℝ | ∃ f, unit s f ∧ H s f = u}
                TendstoUniformly (fun t (w : X × X) => nativeHeatGap (Z t) w.1 w.2)
                  (fun w => dist w.1 w.2) (𝓝[<] T) ∧
                ∀ δ : X → X → ℝ,
                  (∀ x y, Tendsto (fun t => nativeHeatGap (Z t) x y) (𝓝[<] T) (𝓝 (δ x y))) →
                  δ = dist

private lemma regular_evaluation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) (s T K : ℝ)
    (P : ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    ∀ (k : X → Lp ℝ 2 μ) (F : G → (M →ᵇ ℝ) → ℝ),
      nativeRegularClock S G j s T k →
      nativeHeatRowFamily μ (Subtype.val : G → X) K (T - s) F k →
      (∀ f : M →ᵇ ℝ, ∀ V, nativeContinuousHeat S s T V → V s = f →
        ∀ t ∈ Ico s T, ∀ x, P t f x = V t x) →
      (∀ t ∈ Ioo s T, ∀ x, ∃ (C : ℝ) (R : (M →ᵇ ℝ) →ₗ[ℝ] ℝ),
        0 ≤ C ∧ nativeHeatFunctional μ C R ∧ ∀ f, R f = P t f x) →
      let H := fun (f : M →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure μ (k z)
      nativeHeatRowFamily μ (Subtype.val : G → X) K (T - s) (fun y f => H f y.val) k ∧
      ∀ f, Continuous (H f) ∧ ∀ y : G, Tendsto (fun t => P t f (j y)) (𝓝[<] T) (𝓝 (H f y)) := by
  intro μ k F hreg hrow hp hbd H
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨hst, _, _, _, hμ, A, L, u, hl, hu, he, hc, F', _, hf', hr'⟩ := hreg
  have hid := native_disc_end_heat S s T hμ P A L u hp hbd hl hu he hc
  have hv (f : M →ᵇ ℝ) (z : X) : H f z = nativeRowEval μ k f z :=
    (native_row_measure μ (Subtype.val : G → X) K (T - s) F k hrow z).2.2.2.1 f
  have hf : (fun (y : G) f => H f y.val) = F := by
    funext y f
    exact (hv f y).trans ((hrow.2.1 f).2.1 y)
  refine ⟨hf.symm ▸ hrow, ?_⟩
  intro f
  refine ⟨(hrow.2.1 f).1.congr (fun z => (hv f z).symm), ?_⟩
  intro y
  rw [(hv f y).trans ((hr'.2.1 f).2.1 y)]
  apply (hf' y f).congr'
  filter_upwards [Ioo_mem_nhdsLT hst] with t ht
  exact (hid f t ht (j y)).symm

/-- Apply sharp recovery to the metric of this very terminal potential
and identify every regular evaluation with the original scalar heat. -/
theorem native_disc_iso_end_heat : nativeDiscIsoEndHeatContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq hconn hα hi' had' hiso hR hpa' I flow
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hsol, hdense, φ, hφ, _, hcontrol, hform⟩ :=
    native_disc_iso_end_nets 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  obtain ⟨_, hpre, _, _, _, _, _, _, hres, _, _, _, _, _, hopen, hvar,
    P₀, hp, _, _, hlin, _, hsm⟩ :=
    native_disc_iso_smoothing 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso
      (fun y _ => hR y _ (hu y).2.2.2) (fun y _ => hpa' y)
  refine ⟨hsol, hdense, φ, hφ, P₀, hp, ?_⟩
  intro W' hpos ψ'
  obtain ⟨hT, hψ, hk, hform', _, hmT, _⟩ := hform W' hpos
  refine ⟨hT, hψ, hk, hform', hmT, ?_⟩
  intro V hnV hV
  let : SigmaCompactSpace W' := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W'.isOpen)
  obtain ⟨_, _, _, _, _, _, hterm⟩ := hcontrol t₀ ht
  obtain ⟨_, hw, hfull, _⟩ := (hterm W' hT hmT).2 V hnV hV
  refine ⟨hpre, hw, ?_⟩
  intro pc pw lo pm Z' ι G vol e'
  have main (d : ℝ) (hd : d ∈ Ioo 0 T) :
    CompactSpace Z' ∧
    (∀ x y : W', Tendsto (fun t => e' t x.val y.val) (𝓝[<] T)
      (𝓝 (riemannianEDistOf hT x y))) ∧
    ∃ (K : ℝ) (k : ∀ r, Z' → Lp ℝ 2 (vol r)), 0 < K ∧
    let H := fun s (f : Ω →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (vol s) (k s z)
    (∀ s ∈ Ico d T,
      nativeHeatRowFamily (vol s) (Subtype.val : G → Z')
        (K / (T - s) ^ (Module.finrank ℝ E : ℝ)) (T - s)
        (fun y f => H s f y.val) (k s) ∧
      ∀ f, Continuous (H s f) ∧ ∀ x : W',
        Tendsto (fun t => P₀ s t f x.val) (𝓝[<] T) (𝓝 (H s f (ι x)))) ∧
    let unit := fun s (f : Ω →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e' s u v
    let Z := fun s => {u : Z' → ℝ | ∃ f, unit s f ∧ H s f = u}
    TendstoUniformly (fun t (w : Z' × Z') => nativeHeatGap (Z t) w.1 w.2)
      (fun w => dist w.1 w.2) (𝓝[<] T) ∧
    ∀ δ : Z' → Z' → ℝ,
      (∀ x y, Tendsto (fun t => nativeHeatGap (Z t) x y) (𝓝[<] T) (𝓝 (δ x y))) →
      δ = dist := by
    let a' := d / 2
    have ha' : 0 < a' := half_pos hd.1
    have had : a' < d := half_lt_self hd.1
    let B' := (Module.finrank ℝ E : ℝ) / (2 * a')
    have hB : 0 ≤ B' := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) ha'.le)
    obtain ⟨hpath, hsc⟩ := hres a' ⟨ha', had.trans hd.2⟩
    obtain ⟨q, _, _, C, _, K, hq', _, hdim, _, _, hC, _, hK, hsob, _, hbound, _⟩ :=
      hsm d hd
    have hsupp := fun t (ht : t ∈ Ioo d T) => (hsob t ⟨ht.1.le, ht.2⟩).2.1
    have hs := native_sharp_geometry flow hsol a' d T B' q C W' hT f ν φ had hd.2 hB
      hpath (fun r hr => hsc r ⟨hr.1.le, hr.2⟩) (by
        intro s b has hsb hbt
        obtain ⟨hg, hl, hex, _⟩ := hvar.2 s b (ha'.trans has) hsb hbt
        obtain ⟨U', L', A, V', hL, hA, hsup, he⟩ := hg.2.2
        exact ⟨hl, hex, U', L', A, V', hL, hA, hsup, he.mono fun _ h => h.2⟩)
      hq' hC (hfull (g d)) hsupp (hopen W' V hnV hV d hd.1.le) hk.1 hmT
      (fun x _ => (hφ x).1)
    obtain ⟨hcmp, j', hj, K', hK', P', F, k', hclock, _, _, _, hrest⟩ := hs
    let : CompactSpace Z' := hcmp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hdist, hlim', huniq, _⟩ := hrest
    refine ⟨hcmp, ?_, K', k', hK', ?_⟩
    · intro x y
      have h := hdist (⟨ι x, x, rfl⟩ : G) (⟨ι y, y, rfl⟩ : G)
      rw [hj x, hj y] at h
      change Tendsto _ _ (𝓝 (edist (x : Z') (y : Z'))) at h
      rw [UniformSpace.Completion.edist_eq] at h
      exact h
    intro H
    refine ⟨?_, hlim', huniq⟩
    intro s hs'
    have hst : s ∈ Ioo 0 T := ⟨hd.1.trans_le hs'.1, hs'.2⟩
    obtain ⟨hreg, _, hrow, _⟩ := hclock s hs'
    have heval := regular_evaluation flow G j' s T _ (P₀ s) (k' s) (F s) hreg hrow
      (fun f => (hp s hst f).2.2) (by
        intro t ht' x
        obtain ⟨R', her, h1', hpos', _⟩ := hlin s hst t ⟨ht'.1.le, ht'.2⟩ x
        refine ⟨K / (t - s) ^ (Module.finrank ℝ E : ℝ), R', ?_, ⟨h1', ?_⟩, her⟩
        · exact div_nonneg hK.le (Real.rpow_nonneg (sub_nonneg.mpr ht'.1.le) _)
        intro f' hf'
        exact ⟨hpos' f' hf', (her f').trans_le (hbound s hs' f' hf' t ht' x)⟩)
    rw [hdim] at heval
    refine ⟨heval.1, fun f' => ⟨(heval.2 f').1, ?_⟩⟩
    intro x
    have hx := (heval.2 f').2 (⟨ι x, x, rfl⟩ : G)
    rw [hj x] at hx
    exact hx
  exact ⟨(main t₀ ht).1, (main t₀ ht).2.1, fun d hd => (main d hd).2.2⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_end_heat))

end DifferentialGeometry.PDE.RicciFlow
end
