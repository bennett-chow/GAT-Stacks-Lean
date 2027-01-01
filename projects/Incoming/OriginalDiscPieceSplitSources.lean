/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceSplit
import OriginalDiscLogStokesSources

/-! # Maximum propagation without connected smooth pieces -/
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

/-- Require ordinary connectedness only for the entire fiber.
Each smooth piece may be disconnected. -/
def nativeDiscIsoPieceSplitContract : Prop :=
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
      let μ₀ := riemannianVolumeMeasure 𝓘(ℝ, E) Y h
      ∃ φ : Ω → ℝ, (∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x)) ∧
        Tendsto (fun t => (T - t) * ν t x) (𝓝[<] T) (𝓝 0)) ∧
      (let j := (Subtype.val : Ω → Y)
       let F := fun t => Function.extend j ⇑(f t) (0 : Y → ℝ)
       let P₀ := Function.extend j φ (0 : Y → ℝ)
       let H := fun y => limsup P₀ (𝓝[↑Ω] y)
       UpperSemicontinuous H ∧ (∀ x : Ω, H x = φ x) ∧
       (∀ y, ∀ b < H y, ∃ᶠ z in 𝓝 y, b < H z ∧ z ∈ Ω) ∧
       (∀ G : Y → ℝ, UpperSemicontinuous G → (∀ x : Ω, φ x ≤ G x) → H ≤ G) ∧
       (∀ p, ∀ z ∈ U p,
         ContDiffAt ℝ 2 (P p ∘ ψ p) z ∧ ContDiffAt ℝ 2 (P₁ p ∘ ρ p) z ∧
         let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c p).symm z
         let y := (c p).symm z
         (∀ v, nativeDiscLevi (P p ∘ ψ p) z v = C₀ y ![d v, J y (d v)]) ∧
         (∀ v, nativeDiscLevi (P₁ p ∘ ρ p) z v = C₁ y ![d v, J y (d v)])) ∧
       (∀ p, ∀ (G : ℂ → E) (R' : ℝ), 1 < R' →
         (∀ z ∈ Metric.ball (0 : ℂ) R', ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
         let V := fun z => H ((c p).symm (G z)) + P₁ p (ρ p (G z))
         V 0 ≤ Real.circleAverage V 0 1) ∧
       (∀ A : Y → ℝ, UpperSemicontinuous A → (∃ B : ℝ, ∀ y, |A y| ≤ B) →
         (∀ p, ∀ v : E, (∀ z ∈ Metric.ball (0 : ℂ) 2, c p p + z • v ∈ U p) →
           let W := fun z : ℂ =>
             let x := c p p + z • v
             A ((c p).symm x) + P₁ p (ρ p x)
           W 0 ≤ Real.circleAverage W 0 1) →
         Tendsto (fun t => ∫ y, |F t y - A y| ∂μ₀) (𝓝[<] T) (𝓝 0) → A = H) ∧
       (let π' := p₀ ≫ π
        let F' : Y → Σ x : X', (X'.presheaf.stalk x →+* ℂ) :=
          fun y => ⟨π' (m y), (ε y).comp (π'.stalkMap (m y)).hom⟩
        (∀ p, ∀ z ∈ U p, ∀ w ∈ U p,
          F' ((c p).symm z) = F' ((c p).symm w) → ρ p z = ρ p w) ∧
        ∀ p, ∀ (G : ℂ → E) (R' : ℝ), 1 < R' →
          (∀ z ∈ Metric.ball (0 : ℂ) R', ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
          (∀ z ∈ Metric.ball (0 : ℂ) R',
            F' ((c p).symm (G z)) = F' ((c p).symm (G 0))) →
          let W := fun z => H ((c p).symm (G z))
          W 0 ≤ Real.circleAverage W 0 1 ∧
          ((∀ z ∈ Metric.sphere (0 : ℂ) 1, W z ≤ W 0) → W 1 = W 0)) ∧
       (∃ (ν' : Measure E) (C L : ℝ), nativeSpatialLaw.{_, 0, 0} modelHaar ν' C L ∧
         ∀ p, let V := (U p).indicator (fun z => H ((c p).symm z) + P₁ p (ρ p z))
              let A := fun x (t : ℝ) => ∫ w, V (x + t • w) ∂ν'
              Measurable V ∧ (∀ z ∈ U p, UpperSemicontinuousAt V z) ∧
              (∀ z ∈ U p, Tendsto (A z) (𝓝[>] 0) (𝓝 (V z))) ∧
              (∀ K : Set E, IsCompact K → K ⊆ U p →
                ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ t ∈ Ioo 0 δ, ∀ x ∈ K,
                  let Aₜ := fun z => A z t
                  |Aₜ x| ≤ M ∧ ContDiffAt ℝ ∞ Aₜ x ∧ ∀ d, 0 ≤ nativeDiscLevi Aₜ x d) ∧
              ∀ (K : Set E) (a J : ℝ), IsCompact K → K ⊆ U p → 0 ≤ J →
                (∀ z ∈ K, V z = a) →
                ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
                  ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ e r ∧
                    ∀ q ∈ K, (∀ z ∈ Metric.closedBall q (Real.sqrt r), V z ≤ a + e r) ∧
                    ∀ x, dist x q ≤ J * r →
                      (∀ t ∈ Icc r (Real.sqrt r), |A x t - a| ≤ e r) ∧
                      |A x (Real.sqrt r) - A x r| ≤ e r) ∧
       (∀ p,
         let V := (U p).indicator (fun z => H ((c p).symm z) + P₁ p (ρ p z))
         ∀ (a : ℝ) (n : ℕ) (K : Set E), IsCompact K → K ⊆ U p →
           ∃ (w : ℕ → E → ℝ) (B : ℝ), 0 ≤ B ∧
             (∀ j, Measurable (w j) ∧ (∀ z, 0 ≤ w j z) ∧ ∀ z ∈ K,
               |w j z| ≤ B ∧ ContDiffAt ℝ ∞ (w j) z ∧ ∀ d, 0 ≤ nativeDiscLevi (w j) z d) ∧
             ∀ z ∈ U p, Tendsto (fun j => w j z) atTop
               (𝓝 (max 0 (1 + (n : ℝ) * (V z - a))))) ∧
       (let π' := p₀ ≫ π
        let F' : Y → Σ x : X', (X'.presheaf.stalk x →+* ℂ) :=
          fun y => ⟨π' (m y), (ε y).comp (π'.stalkMap (m y)).hom⟩
        ∀ b, let Z := {y | F' y = b}
             IsPreconnected Z → ∀ (l : ℕ) (S : Fin l → Set Y), Z = ⋃ i, closure (S i) →
             (∀ i, ∀ x ∈ S i, ∀ᶠ y in 𝓝[S i] x,
               ∃ (G : ℂ → E) (R : ℝ), 1 < R ∧ (c x).symm (G 0) = x ∧ (c x).symm (G 1) = y ∧
                 ∀ z ∈ Metric.ball (0 : ℂ) R,
                   ContDiffAt ℂ 2 G z ∧ G z ∈ U x ∧ (c x).symm (G z) ∈ S i) →
             (∀ i, ∀ x ∈ closure (S i), x ∈ S i ∨
               ∃ K : Set E, IsCompact K ∧ K ⊆ U x ∧ K ∈ 𝓝 (c x x) ∧
                 nativeDiscLogGreen (K ∩ (c x).symm ⁻¹' (S i)) K (c x x)) →
             ∀ y ∈ Z, ∀ z ∈ Z, H y = H z) ∧
       (∀ᵐ y ∂μ₀, y ∈ Ω) ∧ Measurable H ∧ (∃ B : ℝ, ∀ y, |H y| ≤ B) ∧
       Integrable H μ₀ ∧ (∀ ψ : Y → ℝ, (∀ x : Ω, ψ x = φ x) → ψ =ᵐ[μ₀] H) ∧
       Tendsto (fun t => ∫ y, |F t y - H y| ∂μ₀) (𝓝[<] T) (𝓝 0) ∧
       letI : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact E Y
       let θ := fun t : ℝ => C₀ + (t / T) • (C₁ - C₀)
       (∀ t, DifferentialForm.pullback j contMDiff_subtype_val (θ t) = B₀ + t • χ) ∧
       (∀ {d l : ℕ} (b : Module.Basis (Fin (d * 2)) ℝ E) (hl : l + 2 = d * 2),
         IsComplexOriented b →
         (∀ t ∈ Ioo 0 T, ComplexManifold.PotentialCurrent.Original.IsCurrentPsh
           jPullbackSmooth b hl (θ t) (F t)) ∧
         ComplexManifold.PotentialCurrent.Original.IsCurrentPsh jPullbackSmooth b hl C₁ H) ∧
       (∀ t ∈ Ioo 0 T, ∀ {d l : ℕ} (b : Module.Basis (Fin (d * 2)) ℝ E)
         (hl : l + 2 = d * 2) (η : Form E Y l) (K : Set Y), IsCompact K → K ⊆ Ω →
         VanishesOff η K →
         currentValue jPullbackSmooth b hl (θ t) (F t) η =
           topIntegral b (castForm (show 2 + l = d * 2 by omega)
             (DifferentialForm.wedge (canonicalFundamentalForm (g t))
               (DifferentialForm.pullback j contMDiff_subtype_val η)))) ∧
       ∀ {d l : ℕ} (b : Module.Basis (Fin (d * 2)) ℝ E) (hl : l + 2 = d * 2)
         (η : Form E Y l),
         Tendsto (fun t => currentValue jPullbackSmooth b hl (θ t) (F t) η) (𝓝[<] T)
           (𝓝 (currentValue jPullbackSmooth b hl C₁ H η))) ∧
      ∀ W : TopologicalSpace.Opens Ω,
        (∀ x ∈ W, PosAt C₁ (x : Y) ∨ Function.Injective (fderiv ℂ (ρ x) (c x x))) →
        let gW := fun t => (g t).restrictOpen W
        let ψ := φ ∘ (Subtype.val : W → Ω)
        ∃ (hT : SmoothRiemannianMetric 𝓘(ℝ, E) W) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ),
          CanonicalKahlerPotential.IsKahler hT ∧
          canonicalFundamentalForm hT =
            DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val B₁ +
              manifoldDdc J ψ hψ ∧
          (let i := (Subtype.val : Ω → Y)
           let j := (Subtype.val : W → Ω)
           let P₀ := Function.extend i φ (0 : Y → ℝ)
           let P := fun y => limsup P₀ (𝓝[↑Ω] y)
           ∀ {d l : ℕ} (b : Module.Basis (Fin (d * 2)) ℝ E)
             (hl : l + 2 = d * 2) (η : Form E Y l) (K : Set Y), IsCompact K → K ⊆ Ω →
             i ⁻¹' K ⊆ W → VanishesOff η K →
             let η' := DifferentialForm.pullback i contMDiff_subtype_val η
             currentValue jPullbackSmooth b hl C₁ P η =
               topIntegral b (castForm (show 2 + l = d * 2 by omega)
                 (DifferentialForm.wedge (canonicalFundamentalForm hT)
                   (DifferentialForm.pullback j contMDiff_subtype_val η')))) ∧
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

open private frame_to_radial from OriginalDiscFrameRadialSources
open private radial_to_log from OriginalDiscRadialProfileSources

private lemma split_peak_cover {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (H : Y → ℝ) (Z : Set Y) {l : ℕ} (S : Fin l → Set Y)
    (hh : UpperSemicontinuous H) (hz : IsPreconnected Z) (hcover : Z = ⋃ i, closure (S i))
    (hpeak : ∀ i, ∀ A ⊆ S i, (∀ y ∈ S i, ∀ᶠ z in 𝓝[S i] y, z ∈ A ↔ y ∈ A) →
      ∀ x ∈ closure A, x ∉ S i → (∀ y ∈ A, H y ≤ H x) → ∃ y ∈ A, H y = H x)
    (hdisc : ∀ i, ∀ y ∈ S i, (∀ z ∈ S i, H z ≤ H y) → ∀ᶠ z in 𝓝[S i] y, H z = H y) :
    ∀ y ∈ Z, ∀ z ∈ Z, H y = H z := by
  intro y hy z hz'
  have hZ : IsClosed Z := hcover.symm ▸ isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  have hU : UpperSemicontinuousOn H Z :=
    fun x _ => (show UpperSemicontinuousAt H x from hh x).upperSemicontinuousWithinAt _
  obtain ⟨p, hp, hmax⟩ := hU.exists_isMaxOn ⟨y, hy⟩ hZ.isCompact
  have hm {a : Y} (ha : a ∈ Z) : H a ≤ H p := hmax ha
  let A := fun i => {u ∈ S i | H u < H p}
  have hsub (i) : S i ⊆ Z := by
    rw [hcover]
    exact subset_closure.trans (subset_iUnion (fun k => closure (S k)) i)
  have hloc (i) (a) (ha : a ∈ S i) : ∀ᶠ b in 𝓝[S i] a, b ∈ A i ↔ a ∈ A i := by
    rcases (hm (hsub i ha)).eq_or_lt with h | h
    · filter_upwards [hdisc i a ha (fun b hb => (hm (hsub i hb)).trans_eq h.symm),
        self_mem_nhdsWithin] with b hb hbi
      simp [A, ha, hbi, hb]
    filter_upwards [(hh a (H p) h).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with b hb hbi
    exact iff_of_true ⟨hbi, hb⟩ ⟨ha, h⟩
  have hbad (i) (x) (hx : x ∈ closure (A i)) : H x < H p := by
    have hs : A i ⊆ S i := fun _ h => h.1
    by_contra! h
    have hn : x ∉ S i := by
      intro hxi
      obtain ⟨a, ha, he⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
        (eventually_nhdsWithin_iff.mp (hloc i x hxi))).exists
      exact (not_lt_of_ge h) ((he ha.1).mp ha).2
    obtain ⟨a, ha, he⟩ := hpeak i _ hs (hloc i) x hx hn fun _ ha => ha.2.le.trans h
    exact (not_lt_of_ge h) (he ▸ ha.2)
  have hbad' (x) (hx : x ∈ Z) (hlt : H x < H p) : x ∈ ⋃ i, closure (A i) := by
    rw [hcover] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, mem_closure_iff_frequently.mpr
      ((mem_closure_iff_frequently.mp hi).and_eventually (hh x _ hlt))⟩
  have hlocal (a) (ha : a ∈ Z) : ∀ᶠ b in 𝓝[Z] a, H a = H p ↔ H b = H p := by
    rcases (hm ha).eq_or_lt with h | h
    · have hn : a ∉ ⋃ i, closure (A i) := by
        intro h'
        obtain ⟨i, hi⟩ := mem_iUnion.mp h'
        exact (hbad i a hi).ne h
      have ho := (isClosed_iUnion_of_finite (fun i => isClosed_closure (s := A i))).isOpen_compl
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hn), self_mem_nhdsWithin]
        with b hb hb'
      exact iff_of_true h ((hm hb').eq_or_lt.resolve_right (fun h' => hb (hbad' b hb' h')))
    filter_upwards [(hh a (H p) h).filter_mono nhdsWithin_le_nhds] with b hb
    exact iff_of_false h.ne hb.ne
  have hall (a) (ha : a ∈ Z) : H a = H p :=
    (hz.induction₂ (fun a b => H a = H p ↔ H b = H p) hlocal
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hp ha).mp rfl
  exact (hall y hy).trans (hall z hz').symm

/-- Exclude the closure of the lower part of every smooth piece. -/
theorem native_disc_iso_piece_split : nativeDiscIsoPieceSplitContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' X' π i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq hconn hα hi' had' hiso hR hpa' I flow
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hsol, hdense, φ, hφ, hlim', hform⟩ :=
    native_disc_iso_log_stokes 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
  refine ⟨hsol, hdense, φ, hφ, ?_, hform⟩
  intro j' F P₀ H
  obtain ⟨hH, he, hrec, hmin, hchart, hcirc, huniq, hfib, hpatch, hpeak, -, hrest⟩ := hlim'
  refine ⟨hH, he, hrec, hmin, hchart, hcirc, huniq, hfib, hpatch, hpeak, ?_, hrest⟩
  intro π' F' b' Z' hz l' S' hcover hdisc hlog
  have hsub (i) (x) (hx : x ∈ closure (S' i)) : F' x = b' := by
    change x ∈ Z'
    rw [hcover]
    exact mem_iUnion.mpr ⟨i, hx⟩
  obtain ⟨heq, hmean⟩ := hfib
  refine split_peak_cover H Z' S' hH hz hcover ?_ ?_
  · intro i A hAS hloc' x hx hn hmax
    have hxS := closure_mono hAS hx
    obtain ⟨K, hk, hku, hnear, htest⟩ := (hlog i x hxS).resolve_left hn
    let e' := c x
    let D' := K ∩ e'.symm ⁻¹' A
    let S₁ := K ∩ e'.symm ⁻¹' (S' i)
    have hsmall : D' ⊆ S₁ := fun _ h => ⟨h.1, hAS h.2⟩
    have hcl : ∀ y ∈ S₁, ∀ᶠ z in 𝓝[S₁] y, z ∈ D' ↔ y ∈ D' := by
      intro y hy
      have hyt : y ∈ e'.symm.source := (hu x).2.2.1 (hku hy.1)
      have hmap : Tendsto e'.symm (𝓝[S₁] y) (𝓝[S' i] (e'.symm y)) :=
        (e'.symm.continuousAt hyt).continuousWithinAt.tendsto_nhdsWithin
          (fun _ h => h.2)
      filter_upwards [hmap.eventually (hloc' _ hy.2), self_mem_nhdsWithin] with z hz hz'
      exact ⟨fun h => ⟨hy.1, hz.mp h.2⟩, fun h => ⟨hz'.1, hz.mpr h.2⟩⟩
    have hs₁ := native_disc_piece_split S₁ D' K (e' x) hsmall hcl htest
    have hs₂ := native_disc_log_stokes D' K (e' x) inter_subset_left hk hs₁
    have hs₃ := native_disc_cut_stokes D' K (e' x) inter_subset_left hk hs₂
    have hs₄ := frame_to_radial D' K (e' x) inter_subset_left hnear hs₃
    have hlog' := radial_to_log D' K (e' x) inter_subset_left hk hs₄
    have hsrc : x ∈ e'.source := (hu x).1
    have ht : ContinuousAt e' x := e'.continuousAt hsrc
    have hn := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hx' : e' x ∈ closure D' := by
      refine mem_closure_of_tendsto (ht.continuousWithinAt (s := A)) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.preimage_mem_nhds hnear),
        mem_nhdsWithin_of_mem_nhds (e'.open_source.mem_nhds hsrc), self_mem_nhdsWithin]
        with y hy hy' hy''
      exact ⟨hy, show e'.symm (e' y) ∈ A by rwa [e'.left_inv hy']⟩
    let V := (U x).indicator (fun z => H (e'.symm z) + P₁ x (ρ x z))
    let q := P₁ x (ρ x (e' x))
    have hxu : e' x ∈ U x := (hu x).2.2.2
    have hvx : V (e' x) = H x + q := by
      simp only [V, indicator_of_mem hxu, e'.left_inv hsrc, q]
    have hvz (z) (hz' : z ∈ D') : V z = H (e'.symm z) + q := by
      have ht' : F' (e'.symm z) = F' (e'.symm (e' x)) := by
        rw [e'.left_inv hsrc]
        exact (hsub i _ (subset_closure (hAS hz'.2))).trans (hsub i x hxS).symm
      have he' := heq x z (hku hz'.1) (e' x) hxu ht'
      refine (indicator_of_mem (hku hz'.1) _).trans ?_
      exact congrArg (fun u => H (e'.symm z) + P₁ x u) he'
    have hmx (z) (hz' : z ∈ D') : V z ≤ V (e' x) := by
      rw [hvz z hz', hvx]
      exact add_le_add_left (hmax _ hz'.2) _
    obtain ⟨_, _, _, _, hdata⟩ := hpatch
    have hm' : Measurable V := (hdata x).1
    have hhit : ∃ z ∈ D', V z = V (e' x) := by
      refine native_disc_peak_point D' K (e' x) V inter_subset_left
        (mem_of_mem_nhds hnear) hx' hm' hmx hlog' ?_
      intro m
      obtain ⟨w', B', hB', hw', hlim''⟩ := hpeak x (V (e' x)) m K hk hku
      exact ⟨w', B', hB', hw', fun z hz' => hlim'' z (hku hz')⟩
    obtain ⟨z, hz', he'⟩ := hhit
    rw [hvz z hz', hvx] at he'
    exact ⟨e'.symm z, hz'.2, add_right_cancel he'⟩
  intro i x hx hmax
  filter_upwards [hdisc i x hx] with y hy
  obtain ⟨G, R', hr', h₀', h₁', hG⟩ := hy
  have hproj' (z) (hz' : z ∈ Metric.ball (0 : ℂ) R') :
      F' ((c x).symm (G z)) = F' ((c x).symm (G 0)) := by
    rw [h₀']
    exact (hsub i _ (subset_closure (hG z hz').2.2)).trans (hsub i x (subset_closure hx)).symm
  have he' := (hmean x G R' hr' (fun z h => ⟨(hG z h).1, (hG z h).2.1⟩) hproj').2
  refine (congrArg H h₁').symm.trans ((he' ?_).trans (congrArg H h₀'))
  intro z hz'
  change H ((c x).symm (G z)) ≤ H ((c x).symm (G 0))
  rw [h₀']
  exact hmax _ (hG z (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz').trans_lt hr'))).2.2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_piece_split))

end DifferentialGeometry.PDE.RicciFlow
end
