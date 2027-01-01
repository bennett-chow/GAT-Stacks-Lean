/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGapPower
import OriginalDiscPuncturedBoxSources

/-! # Uniform heat bounds on the original resolution open -/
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
open FCapacityCanonicalApproximation
open DifferentialGeometry.Geometry.VectorField

/-- Use the original ambient Kähler data, birational opens and
discrepancies. Select one heat family before the restart time. -/
def nativeDiscIsoSmoothingContract : Prop :=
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
      (∀ p ∈ Ω, nativeDiscRegularPatch 𝒞 (p₀ ≫ π ≫ i') v' hv' (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (c p p) (o p)) →
      (∀ p ∈ Ω, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      let d : ℝ := Module.finrank ℝ E
      let R₀ := fun x => Real.exp (-(ν t₀ x) / 2)
      Dense (Ω : Set Y) ∧ PreconnectedSpace Ω ∧
      (∀ y, SemiposAt C₀ y) ∧ (∀ y, SemiposAt C₁ y) ∧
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
        ∀ a ∈ Ioo 0 T, ∃ q a₀ c C S K : ℝ,
          1 < q ∧ 1 - 1 / q = 1 / d ∧ q / (q - 1) = d ∧
          0 < a₀ ∧ 0 < c ∧ 0 < C ∧ 0 < S ∧ 0 < K ∧
          (∀ t ∈ Ico a T, let μt := riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g t)
            nativeSupportSmall (g t) (1 / d) a₀ c ∧ nativeSupportAll (g t) (1 - 1 / q) C ∧
            ∀ u : Ω → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
              (∫ x, |u x| ^ (2 * q) ∂μt) ^ (1 / q) ≤
                S * ((∫ x, (g t).inner x (gradFun (g t) u x) (gradFun (g t) u x) ∂μt) +
                  ∫ x, u x ^ 2 ∂μt)) ∧
          nativeScalarSmoothing flow a T (fun r t => K / (t - r) ^ d) (fun r => K / (T - r) ^ d) ∧
          (∀ s ∈ Ico a T, ∀ f : Ω →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∀ t ∈ Ioo s T, ∀ x,
            P s t f x ≤ K / (t - s) ^ d * ∫ y, f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g s)) ∧
          ∀ s ∈ Ico a T, ∀ f : Ω →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x,
            (t - s) ^ d * (P s t f x ^ 2 +
              2 * (t - s) * normGradSqFun (g t) (P s t f) x) ≤
              K * ∫ y, f y ^ 2 ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g s)

/-- Use the given physical path twice, first for uniqueness and
then for its normalized density. All gap estimates concern the
original common family on the same open manifold. -/
theorem native_disc_iso_smoothing : nativeDiscIsoSmoothingContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq hconn hα hi' had' hiso hR hpa' I flow d R₀
  obtain ⟨hsol, path, hsign, hsc, hres, hbound, hlim', hact, hvol, hslab, hopen,
    hgeom, P₀, hP, hforce, hrestart, hlin, hvar, hsm⟩ :=
    native_disc_iso_heat 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq
  obtain ⟨hnn, ho, _⟩ := native_disc_divisor_locus 𝒜 v hv had p₀ i m ε r Ω D₀
    hm.1 hD hΩ hcap hloc
  have hr' (l) := (hr l).continuous
  obtain ⟨hdense, hconnected⟩ := native_disc_crossing_connected (E := E) r Ω ho hr' n (by
    intro y
    obtain ⟨ψ, hp, hz, _, _, I, j, _, ha⟩ := haxis y
    exact ⟨ψ, hp, hz, I, j, ha⟩)
  have hpc := hconnected hconn.toPreconnectedSpace
  obtain ⟨V, hV, hiV⟩ := hiso
  have hcenter (y : Y) (hy : y ∈ Ω) : c y y ∈ U y ∩ (S y).target := by
    refine ⟨(hu y).2.2.2, ?_⟩
    rw [show (S y).target = _ from (native_disc_restricted_frames h Ω hn _ (hc y).1).2.1]
    refine ⟨(c y).map_source (hu y).1, ?_⟩
    change (c y).symm (c y y) ∈ Ω
    rwa [(c y).left_inv (hu y).1]
  obtain ⟨hs₀, hs₁, G, hG, hGn, _, _, hpos⟩ :=
    native_disc_positive_patches 𝒜 p₀ π O V hO hV hiO hiV i v hv had 𝒞 i' v' hv' had'
      m ε Ω hn hm.1 (fun y => mem_closure_iff_frequently.mp (hdense y)) hΩ h b hbase
      (fun l hl => by rw [hn']; exact (hproj l hl).2.2)
      C₀ C₁ h₀ h₁ c a o P P₁ (fun y => ⟨(hc y).1, (hu y).1⟩)
      (fun y _ => hZ y _ (hu y).2.2.2) hR (fun y _ => hξ y _ (hu y).2.2.2) (by
        intro y hy
        obtain ⟨_, hP', hP₁, _⟩ := hpot y _ (hu y).2.2.2
        obtain ⟨_, he₀, he₁, _⟩ := hq y _ (hcenter y hy)
        exact ⟨hP', hP₁, hpa y, hpa' y hy, he₀, he₁⟩)
  have hpath : nativeDiscAffineClockPath (h.restrictOpen Ω) f g W B₀ χ T := by
    refine ⟨path.1, ?_, ?_, path.2.2.2⟩
    · intro x
      have hnz (l) : r x l ≠ 0 := fun h' =>
        ((ho x).mp x.property).ne' (Finset.prod_eq_zero (Finset.mem_univ l) h')
      exact mul_pos (hWpos x) (Finset.prod_pos fun l _ =>
        Real.rpow_pos_of_pos (lt_of_le_of_ne (hnn x l).1 (Ne.symm (hnz l))) _)
    intro t ht' x
    exact (hd t ht' x).congr_deriv ((hg t ht').2.2 x)
  have hsob := native_disc_uniform_sobolev h isCompact_univ hconn hh α hα r W₀ hr'
    hW₀ hWpos n hn' haxis Ω hn (fun y l => (hnn y l).1) ho C₀ C₁ f g χ T h₀ h₁ hs₀ hs₁
    ⟨G, hG, hGn, fun y hy => (hpos y hy).1⟩ ⟨G, hG, hGn, fun y hy => (hpos y hy).2⟩
    hend hpath hsign (fun t ht' => (hg t ht').1)
  refine ⟨hdense, hpc, hs₀, hs₁, hsol, path, hsign, hsc, hres, hbound, hlim', hact, hvol,
    hslab, hopen, hgeom, P₀, hP, hforce, hrestart, hlin, hvar, ?_⟩
  intro s hs
  have hd' : d = 2 * (Module.finrank ℂ E : ℝ) := by
    dsimp only [d]
    rw [finrank_real_of_complex, Nat.cast_mul, Nat.cast_ofNat]
  have hd₀ : 1 < d := by rw [hd', hn']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨q, hq', heq, hpow, hgap⟩ := native_disc_gap_power flow s T d P₀ hd₀
    (fun u hu' => hvar u ⟨hs.1.trans_le hu'.1, hu'.2⟩)
  obtain ⟨a₀, c₀, C, S₀, ha₀, hc₀, hC, hS, hsupp⟩ :=
    hsob s hs q hq' (by rw [heq, hd'])
  obtain ⟨K, hK, hsm', hest⟩ :=
    hsm hpc s hs q C hq' hC (fun t ht' => (hsupp t ⟨ht'.1.le, ht'.2⟩).2.1)
  refine ⟨q, a₀, c₀, C, S₀, K, hq', heq, hpow, ha₀, hc₀, hC, hS, hK, ?_, ?_, ?_, hgap K hest⟩
  · rw [hd']
    exact hsupp
  · rw [hpow] at hsm'
    exact hsm'
  rw [hpow] at hest
  exact hest

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_smoothing))

end DifferentialGeometry.PDE.RicciFlow
end
