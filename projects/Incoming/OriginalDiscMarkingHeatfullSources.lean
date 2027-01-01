/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatfull
import OriginalDiscMarkingHeattestSources

/-! # Bounded scalar heat on the restored regular manifold -/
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

universe uChart uResolution

/-- Bounded scalar heat on the restored regular manifold. -/
def nativeDiscIsoMarkingHeatfullContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
      ∀ O : X.Opens, Nonempty O → IsIso (p₀ ∣_ O) →
    ∀ {Y : Type uResolution} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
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
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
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
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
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
      ∀ (hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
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
      Continuous q →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let flow : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      IsSolutionOn flow ∧
      ∃ F : Y → γ → γ → ℂ,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, γ → γ → ℂ) ∞ F ∧
        (∀ y b, (F y b b ≠ 0 ↔ (p₀ ≫ π ≫ i') (m y) ∈ Proj.basicOpen 𝒞 (v' b)) ∧
          ∀ h : (p₀ ≫ π ≫ i') (m y) ∈ Proj.basicOpen 𝒞 (v' b), ∀ j,
            F y j b / F y b b =
              nativeDiscProjValue 𝒞 (p₀ ≫ π ≫ i') (m y) (ε y) (hv' b) h (hv' j)) ∧
        (∀ y b, F y b b ≠ 0 → nativeDiscProjector (fun j => F y j b / F y b b) = F y) ∧
        (∀ x y, F x = F y ↔ q x = q y) ∧
        ∃ H : Set.range F ≃ₜ N, (∀ y, H ⟨F y, y, rfl⟩ = q y) ∧
      ∃ L : ℝ, 0 < L ∧
      (∀ t ∈ Ico t₀ T, ∀ x y : Ω,
        edist (F x.val) (F y.val) ≤ ENNReal.ofReal L * riemannianEDistOf (g t) x y) ∧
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
       (∀ z : N, let Z' := {y | q y = z}
        IsClosed Z' ∧
        (∀ p, ∀ y ∈ U p, ∀ w ∈ U p, (c p).symm y ∈ Z' → (c p).symm w ∈ Z' →
          ρ p y = ρ p w) ∧
        (IsPreconnected Z' → ∀ y ∈ Z', ∀ w ∈ Z', H y = H w)) ∧
       (∃ L : N → ℝ, UpperSemicontinuous L ∧
         (∀ z, ∃ y, q y = z ∧ H y = L z) ∧ (∀ y, H y ≤ L (q y)) ∧
         (∀ u : N → ℝ, UpperSemicontinuous u → (∀ y : Ω, φ y ≤ u (q y)) → L ≤ u) ∧
         ∀ z, IsPreconnected {y | q y = z} → ∀ y, q y = z → H y = L z) ∧
       (∀ p, let V := (U p).indicator (fun z => H ((c p).symm z) + P₁ p (ρ p z))
          Measurable V ∧ (∀ z ∈ U p, UpperSemicontinuousAt V z) ∧
          (∀ a : N, IsPreconnected {y | q y = a} →
            ∃ b : ℝ, ∀ z ∈ U p, q ((c p).symm z) = a → V z = b) ∧
          ∀ s : ℝ, 0 < s → Metric.closedBall (c p p) (2 * s) ⊆ U p →
            let B := Metric.ball (c p p) (2 * s)
            (∃ A M : ℝ, ∀ z ∈ B, 0 ≤ A - V z ∧ A - V z ≤ M) ∧
            ∀ x d : E, ∀ r : ℝ, 0 < r →
              (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ B) →
              0 ≤ Real.circleAverage (fun z : ℂ => V (x + z • d) - V x) 0 r) ∧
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
      ∃ P : ℝ → ℝ → (Ω →ᵇ ℝ) → Ω →ᵇ ℝ,
        (∀ s ∈ Ioo 0 T, ∀ f : Ω →ᵇ ℝ,
          nativeContinuousHeat flow s T (fun t x => P s t f x) ∧ P s s f = f ∧
          ∀ V, nativeContinuousHeat flow s T V → V s = f →
            ∀ t ∈ Ico s T, ∀ x, P s t f x = V t x) ∧
        ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
          letI : Nonempty W := hW
          (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
          Dense (Set.range fun x : W => (x.val : Y)) ∧
          (∀ x ∈ W, Function.Injective (fderiv ℂ (ρ x) (c x x))) ∧
          (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
            ∀ᵐ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω g', y ∈ W) ∧
          (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
            letI : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
              (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
            let μ := riemannianVolumeMeasure 𝓘(ℝ, E) W (g'.restrictOpen W)
            let ν := riemannianVolumeMeasure 𝓘(ℝ, E) Ω g'
            (∀ x y : W, riemannianEDistOf (g'.restrictOpen W) x y = riemannianEDistOf g' x y) ∧
            MeasurePreserving (Subtype.val : W → Ω) μ ν ∧
            ∃ R : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ,
              (∀ k, (R k : W → ℝ) =ᵐ[μ] (fun x => k x.val) ∧
                (nativeRowMeasure μ (R k)).map Subtype.val = nativeRowMeasure ν k) ∧
              ∀ [PreconnectedSpace Ω] [PreconnectedSpace W],
                let : LocallyCompactSpace Ω :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : LocallyCompactSpace W :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace W := (g'.restrictOpen W).toPseudoMetricSpace
                let Z := UniformSpace.Completion W
                letI : MeasurableSpace Z := borel Z
                let : PseudoMetricSpace Ω := g'.toPseudoMetricSpace
                let C := UniformSpace.Completion Ω
                letI : MeasurableSpace C := borel C
                ∃ e : Z ≃ᵢ C, (∀ x : W, e (x : Z) = (x.val : C)) ∧
                  ∀ k : Lp ℝ 2 ν,
                    ((nativeRowMeasure μ (R k)).map (fun x : W => (x : Z))).map e =
                      (nativeRowMeasure ν k).map (fun x : Ω => (x : C))) ∧
          (∀ p, ∀ s : ℝ, 0 < s → Metric.closedBall (c p p) s ⊆ U p →
            let D := (S p).subtypeRestr hW
            ∃ d : E → ℂ, AnalyticOnNhd ℂ d (Metric.closedBall (c p p) s) ∧
              (∃ z ∈ Metric.ball (c p p) s, d z ≠ 0) ∧
              (∀ z ∈ U p, d z ≠ 0 → z ∈ D.target) ∧
              ∀ μ : Measure E, Measure.IsAddHaarMeasure μ →
                ∀ᵐ z ∂μ.restrict (Metric.ball (c p p) s), d z ≠ 0) ∧
          (∀ p, ∀ K : Set E, IsCompact K → K ⊆ U p →
            let j := fun x : W => (x.val : Y)
            ∃ C : ℝ, 0 ≤ C ∧ ∀ ν' : Measure W, ν' ≤ μ₀.comap j →
              ∀ (w : Y → ℝ) (χ' : Y → E), Measurable w → Measurable χ' →
              (∀ x, w x ∈ Icc (0 : ℝ) 1) →
              (∀ x, w x ≠ 0 → x ∈ (c p).source ∧ χ' x = c p x ∧ χ' x ∈ K) →
              (ν'.withDensity (fun x => ENNReal.ofReal (w (j x)))).map (χ' ∘ j) ≤
                ENNReal.ofReal C • (modelHaar (E := E)).restrict K ∧
              ∀ B : Set E, MeasurableSet B → modelHaar B = 0 →
                ∀ᵐ x ∂ν', w (j x) ≠ 0 → χ' (j x) ∉ B) ∧
          let gW := fun t => (g t).restrictOpen W
          let ψ := φ ∘ (Subtype.val : W → Ω)
          ∃ (hT : SmoothRiemannianMetric 𝓘(ℝ, E) W) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ),
            CanonicalKahlerPotential.IsKahler hT ∧
            canonicalFundamentalForm hT =
              DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val B₁ +
                manifoldDdc J ψ hψ ∧
            (∀ hnW : Nonempty W, ∀ p,
              let D := (S p).subtypeRestr hnW
              let i := (Subtype.val : Ω → Y)
              let H := fun y => limsup (Function.extend i φ (0 : Y → ℝ)) (𝓝[↑Ω] y)
              let V := (U p).indicator (fun z => H ((c p).symm z) + P₁ p (ρ p z))
              ∀ z ∈ U p ∩ D.target,
                (D.symm z).val.val = (c p).symm z ∧
                ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 D.symm z ∧ ContDiffAt ℝ 2 V z ∧
                ∀ w, let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.symm z w
                     hT.inner (D.symm z) d d = nativeDiscLevi V z w) ∧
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
            (∀ x : W,
              let q := chartAt E x
              let H := fun t => pullbackMetricCoefficients (gW t) q.symm
              let Q := pullbackMetricCoefficients hT q.symm
              nativePositiveChart q.target Q ∧ TendstoLocallyUniformlyOn H Q (𝓝[<] T) q.target ∧
              ∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (H t))
                (iteratedFDeriv ℝ k Q) (𝓝[<] T) q.target ∧
              ∀ V : Set E, IsCompact V → V ⊆ q.target → ∀ σ ∈ Ioo 0 T,
                ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
                  ‖iteratedFDeriv ℝ k Q z - iteratedFDeriv ℝ k (H t) z‖ ≤ B * (T - t)) ∧
            nativeTerminalMetricLimit flow T W hT ∧
              PreconnectedSpace Ω ∧ PreconnectedSpace W ∧
              ∀ [PreconnectedSpace Ω] [PreconnectedSpace W],
              let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace W := hT.toPseudoMetricSpace
              let X := UniformSpace.Completion W
              let ι : W → X := fun x => x
              let G := Set.range ι
              let m := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g r)
              (∀ y, nativeDiscFiberPivots {b | q b = y} resUnit c U) ∧
              (let : ConnectedSpace Y := hcon
                let : LocallyCompactSpace Y :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace Y := h.toPseudoMetricSpace
                let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
                let j := fun x : W => x.val.val
                ∀ y, IsPreconnected {b | q b = y} →
                  nativeMetricAtlas hT j (μ₀.comap j) {b | q b = y}) ∧
              ∃ hX : CompactSpace X, let : CompactSpace X := hX
              ∃ mark : X → γ → γ → ℂ, LipschitzWith L.toNNReal mark ∧
              (∀ x : W, mark (ι x) = F x.val.val) ∧ Set.range mark = Set.range F ∧
              ((∀ y, IsPreconnected {b | q b = y}) →
              ∃ e : X ≃ₜ N, (∀ x : W, e (ι x) = q x.val.val) ∧
              ∃ k : ∀ r, X → Lp ℝ 2 (m r),
                (∀ s ∈ Ioo 0 T,
                  nativeDiscRowTrace (m s) ι Subtype.val T (P s) (k s) ∧
                  ∀ u, nativeDiscRowTrace (m s) ι Subtype.val T (P s) u → u = k s) ∧
                (∀ a ∈ Ioo 0 T, ∀ z,
                  nativeFixedPoleHeat a T (fun s => nativeRowMeasure (m s) (k s z)) P) ∧
                let H := fun s (f : Ω →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (m s) (k s z)
                (∀ a ∈ Ioo 0 T, ∃ K : ℝ, 0 < K ∧
                (∀ s ∈ Ico a T,
                  nativeHeatRowFamily (m s) (Subtype.val : G → X)
                    (K / (T - s) ^ (Module.finrank ℝ E : ℝ)) (T - s)
                    (fun y f => H s f y.val) (k s) ∧
                  ∀ f, Continuous (H s f) ∧ ∀ x : W,
                    Tendsto (fun t => P s t f x.val) (𝓝[<] T) (𝓝 (H s f (ι x)))) ∧
                (∀ s ∈ Ico a T,
                  let : LocallyCompactSpace Ω :=
                    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                  let : PseudoMetricSpace Ω := (g s).toPseudoMetricSpace
                  let C := UniformSpace.Completion Ω
                  letI : MeasurableSpace C := borel C
                  ∀ z, IsProbabilityMeasure
                    ((nativeRowMeasure (m s) (k s z)).map (fun x : Ω => (x : C))))) ∧
                let δ := fun (s : ℝ) (z w : X) =>
                  let : LocallyCompactSpace Ω :=
                    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                  let : PseudoMetricSpace Ω := (g s).toPseudoMetricSpace
                  let C := UniformSpace.Completion Ω
                  letI : MeasurableSpace C := borel C
                  let μ := fun y => (nativeRowMeasure (m s) (k s y)).map (fun x : Ω => (x : C))
                  sSup {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
                    |(∫ x, f x ∂μ z) - ∫ x, f x ∂μ w| = r}
                (∀ {V : Type uResolution} [TopologicalSpace V] [ChartedSpace E V]
                  [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [SigmaCompactSpace V]
                  [PreconnectedSpace V] (h : SmoothRiemannianMetric 𝓘(ℝ, E) V) (i : W → V),
                  IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i → Function.Injective i →
                  nativeDiscPrincipalRange E (range i) →
                  (∀ (x : W) (v w : TangentSpace 𝓘(ℝ, E) x),
                    hT.inner x v w = h.inner (i x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) i x v)
                      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) i x w)) →
                  let : LocallyCompactSpace V :=
                    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                  let : PseudoMetricSpace V := h.toPseudoMetricSpace
                  ∃! e : X ≃ᵢ UniformSpace.Completion V,
                    ∀ x : W, e (ι x) = (i x : UniformSpace.Completion V)) ∧
                (∀ {V : Type uResolution} [TopologicalSpace V] [ChartedSpace E V]
                  [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [SigmaCompactSpace V]
                  [PreconnectedSpace V] (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V) (i : Ω → V)
                  (hi : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i), Function.Injective i →
                  nativeDiscPrincipalRange E (range i) →
                  (∀ t ∈ Ioo 0 T, ∀ (x : Ω) (v w : TangentSpace 𝓘(ℝ, E) x),
                    (g t).inner x v w = (h t).inner (i x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) i x v)
                      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) i x w)) →
                  letI : MeasurableSpace V := borel V
                  letI : BorelSpace V := ⟨rfl⟩
                  let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
                  let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
                  nativeDiscHeatControl A T ∧
                  (IsSolutionOn A → ∃ Q, nativeDiscHeatEvolution A T Q) ∧
                  ∃ l : ∀ s, X → Lp ℝ 2 (ν s),
                    (∀ s ∈ Ioo 0 T, ∀ z,
                      (nativeRowMeasure (m s) (k s z)).map i = nativeRowMeasure (ν s) (l s z) ∧
                      IsProbabilityMeasure (nativeRowMeasure (ν s) (l s z))) ∧
                    (∀ s ∈ Ioo 0 T,
                      let : LocallyCompactSpace V :=
                        Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                      let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
                      ∀ z w, nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s z))
                        (nativeRowMeasure (ν s) (l s w)) = δ s z w) ∧
                    ∀ Q, nativeDiscHeatEvolution A T Q →
                      (∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ, ∀ t ∈ Ico s T, ∀ x,
                        Q s t f (i x) = P s t (f.compContinuous ⟨i, hi.contMDiff.continuous⟩) x) ∧
                      (∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ, ∀ u,
                        nativeContinuousHeat A s T u → u s = f →
                        ∀ t ∈ Ico s T, ∀ y, Q s t f y = u t y) ∧
                      (∀ s ∈ Ioo 0 T,
                        let j := (Subtype.val : W → Ω)
                        nativeDiscRowTrace (ν s) ι (i ∘ j) T (Q s) (l s) ∧
                          ∀ l', nativeDiscRowTrace (ν s) ι (i ∘ j) T (Q s) l' → l' = l s) ∧
                      ∀ a ∈ Ioo 0 T, ∀ z,
                        nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s z)) Q) ∧
                let D := fun y z => dist (e.symm y) (e.symm z)
                let d := fun t y z => δ t (e.symm y) (e.symm z)
                TendstoUniformly (fun t (p : N × N) => d t p.1 p.2)
                  (fun p => D p.1 p.2) (𝓝[<] T) ∧
                let δ_in := fun y z => limUnder (𝓝[<] T) (fun s => d s y z)
                D = δ_in ∧
                ∀ Δ : N → N → ℝ,
                  (∀ y z, Tendsto (fun t => d t y z) (𝓝[<] T) (𝓝 (Δ y z))) → D = Δ)

section AmbientExhaustion
-- The original chart proofs used variance geometry only for volume control,
-- the proper scalar floor and the initial Cauchy test. Use those outputs directly.
open Bundle DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Y" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "P" => ℝ × Y

open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
open private path_distance from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit
open private chart_density_smooth chart_weighted_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private zero_jet every_slice sharp_on_chart from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat
open private zero_extension_measurable from OriginalHeatUniformCauchySources
open private reference_pair shorten_heat from OriginalHeatReferenceLimitSources
open private field_on_open field_pullback from OriginalHeatChartFieldSources
open private chart_squared_error from OriginalHeatChartLimitSources
open private measure_cylinder from OriginalHeatWeakLimitSources
open private recover_caloric from OriginalHeatSmoothRecoverySources

private lemma ambient_heat_uniform_cauchy {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
  IsSolutionOn S → ∀ (s c T B : ℝ) (f : M → ℝ), 0 < s → s < c → c < T →
    nativeDiscHeatControl S T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∃ (W : ℕ → TopologicalSpace.Opens M) (U : ℕ → ℝ → M → ℝ),
      Monotone W ∧ (∀ n, IsCompact (closure (W n : Set M))) ∧
      (∀ C : Set M, IsCompact C → ∀ᶠ n in atTop, C ⊆ (W n : Set M)) ∧
      (∀ n, (∀ x ∈ (W n : Set M), U n s x = f x) ∧
        (∀ x ∉ (W n : Set M), ∀ r, U n r x = 0) ∧
        (∀ r ∈ Ico s c, Measurable (U n r) ∧ ∀ x, |U n r x| ≤ B) ∧
        ∀ V : TopologicalSpace.Opens M, V ≤ W n →
          let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
          nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => U n r y)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Ico s c,
        (∫ x, (U n t x - U m t x) ^ 2 ∂μ t) < ε := by
  intro hS s c T B f hα h hc hg hf hB hb μ
  obtain ⟨K, hk, hK, test⟩ := hg.2.2 s c hα h hc
  have hr : Icc s c ⊆ D.regular := fun _ ht => hg.1 ⟨hα.trans_le ht.1, ht.2.trans_lt hc⟩
  obtain ⟨u, hu, hpair⟩ := native_open_heat_family S hS s c B K f h hr hf hB hb hk hK
  let : LocallyCompactSpace E := (𝓘(ℝ, E)).locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let L := CompactExhaustion.choice M
  let W : ℕ → TopologicalSpace.Opens M := fun n => ⟨interior (L n), isOpen_interior⟩
  have hw (n : ℕ) : IsCompact (closure (W n : Set M)) :=
    (L.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (L.isCompact n).isClosed)
  have hmono : Monotone W := fun _ _ hij => interior_mono (L.subset hij)
  have hcov : (⋃ n, (W n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := L.exists_mem x
    exact ⟨n + 1, L.subset_interior_succ n hn⟩
  have hcof (C : Set M) (hC : IsCompact C) : ∀ᶠ n in atTop, C ⊆ (W n : Set M) := by
    obtain ⟨N, hN⟩ := hC.elim_directed_cover (fun m => (W m : Set M))
      (fun m => (W m).isOpen) (by rw [hcov]; exact subset_univ _)
      (Monotone.directed_le (fun i j hij => hmono hij))
    exact eventually_atTop.2 ⟨N, fun _ hn => hN.trans (hmono hn)⟩
  let U := fun n => u (W n)
  have hU (n : ℕ) := hu (W n) (hw n)
  have hm (n : ℕ) (r : ℝ) (hrc : r ∈ Ico s c) : Measurable (U n r) := by
    let : SigmaCompactSpace (W n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II (W n).isOpen)
    have hh := (hU n).2.2.2 (W n) le_rfl
    exact zero_extension_measurable (W n) _ (slice_cont hh.1 hrc)
      (fun x hx => (hU n).2.1 x hx r)
  refine ⟨W, U, hmono, hw, hcof, fun n => ⟨(hU n).1, (hU n).2.1,
    fun r ht => ⟨hm n r ht, (hU n).2.2.1 r ht⟩, (hU n).2.2.2⟩, ?_⟩
  intro ε hε
  obtain ⟨χ, A, ha, hs, hp, hA, he⟩ := test B ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcof _ hs)
  refine ⟨N, fun n hn m hm' t ht => he t ht (fun x => U n t x - U m t x)
    ((hm n t ht).sub (hm m t ht)) ?_ ?_⟩
  · intro x
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add ((hU n).2.2.1 t ht x) ((hU m).2.2.1 t ht x))
  rcases ht.1.eq_or_lt with e | e
  · subst t
    have hz (x : M) : χ x * (U n s x - U m s x) ^ 2 = 0 := by
      by_cases hx : x ∈ tsupport (χ : M → ℝ)
      · unfold U
        rw [(hU n).1 x (hN n hn hx), (hU m).1 x (hN m hm' hx), sub_self]
        simp
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    simp only [hz, integral_zero, mul_zero, sub_self, zero_mul, le_refl]
  exact hpair (W n) (W m) (hw n) (hw m) χ A ha hs
    (subset_inter (hN n hn) (hN m hm')) hp hA t ⟨e, ht.2⟩

private lemma ambient_heat_reference_limit {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
  IsSolutionOn S → ∀ (s c T B : ℝ) (f : M → ℝ), 0 < s → s < c → c < T →
    nativeDiscHeatControl S T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ (v : ℝ → Lp ℝ 2 μ) (U : ℕ → ℝ → M → ℝ),
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      (∀ n, ∀ t ∈ Icc s c, Measurable (U n t) ∧ ∀ x, |U n t x| ≤ B) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s c,
        (∫ x, (U n t x - v t x) ^ 2 ∂μ) < ε) ∧
      ∀ V : TopologicalSpace.Opens M, IsCompact (closure (V : Set M)) →
        let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
        ∀ᶠ n in atTop, (∀ x : V, U n s x = f x) ∧
          nativeContinuousHeat (solutionOnRestrictOpen S V) s c (fun r y => U n r y) := by
  intro hS s c T B f hα h hc hg hf hB hb μ
  obtain ⟨b, hcb, hbt⟩ := exists_between hc
  have hsb := h.trans hcb
  obtain ⟨K, hk, hK, _⟩ := hg.2.2 s b hα hsb hbt
  let ν := fun t => riemannianVolumeMeasure II M (S.family.metric t)
  have hi : Icc s c ⊆ Ico s b := fun _ ht => ⟨ht.1, ht.2.trans_lt hcb⟩
  have hμ : IsFiniteMeasure μ := hg.2.1 c ⟨hα.trans h, hc⟩
  let A := Real.exp (K * (b - s))
  have ha : 0 < A := Real.exp_pos _
  have hd (t : ℝ) (ht : t ∈ Icc s c) : μ ≤ ENNReal.ofReal A • ν t := by
    rcases ht.2.eq_or_lt with e | e
    · subst t
      intro X
      rw [Measure.smul_apply, smul_eq_mul]
      apply le_mul_of_one_le_left zero_le
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_exp (mul_nonneg hk (sub_nonneg.mpr hsb.le)))
    have hr : Ico t b ⊆ D.regular :=
      fun _ hr => hg.1 ⟨(hα.trans_le ht.1).trans_le hr.1, hr.2.trans hbt⟩
    have he := regular_volume_bound S hS hk hr
      (fun r hr => hK r ⟨ht.1.trans_lt hr.1, hr.2⟩) (show c ∈ Ioo t b from ⟨e, hcb⟩)
    refine he.trans ?_
    intro X
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ht.1) hk))) zero_le
  obtain ⟨W, U, _, _, hcof, hU, hp⟩ := ambient_heat_uniform_cauchy S hS s b T B f
    hα hsb hbt hg hf hB hb
  have hm (n : ℕ) (r : ℝ) (hr : r ∈ Icc s c) := (hU n).2.2.1 r (hi hr)
  have hcont (n : ℕ) (x : M) : ContinuousOn (fun r => U n r x) (Icc s c) := by
    by_cases hx : x ∈ (W n : Set M)
    · let : SigmaCompactSpace (W n) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II (W n).isOpen)
      have hh := (hU n).2.2.2 (W n) le_rfl
      exact hh.1.comp (f := fun r => (r, (⟨x, hx⟩ : W n)))
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hi hr, mem_univ _⟩)
    exact continuousOn_const.congr (fun r _ => (hU n).2.1 x hx r)
  have h0 (x : M) : ∀ᶠ n in atTop, U n s x = f x := by
    filter_upwards [hcof {x} isCompact_singleton] with n hn
    exact (hU n).1 x (hn (mem_singleton _))
  have hpair : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc s c,
      (∫ x, (U n t x - U m t x) ^ 2 ∂μ) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hp (ε / A) (div_pos hε ha)
    refine ⟨N, fun n hn m hm' t ht => ?_⟩
    have : IsFiniteMeasure (ν t) := hg.2.1 t ⟨hα.trans_le ht.1, ht.2.trans_lt hc⟩
    exact lt_of_le_of_lt (reference_pair ha (hd t ht) _ _ (hm n t ht).1 (hm m t ht).1
      (hm n t ht).2 (hm m t ht).2) ((lt_div_iff₀' ha).mp (hN n hn m hm' t (hi ht)))
  obtain ⟨v, hv, he, hvB, hl⟩ := native_bounded_path_limit μ hμ s c B f U h.le hB hm hcont h0 hpair
  refine ⟨v, U, hv, he, hvB, hm, hl, ?_⟩
  intro V hVc _σ
  filter_upwards [hcof _ hVc] with n hn
  have he : V ≤ W n := subset_closure.trans hn
  exact ⟨fun x => (hU n).1 x (he x.property),
    shorten_heat (solutionOnRestrictOpen S V) hcb ((hU n).2.2.2 V he)⟩

private lemma ambient_heat_sequence_charts {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
  IsSolutionOn S → ∀ (s c T B : ℝ) (f : M → ℝ), 0 < s → s < c → c < T →
    nativeDiscHeatControl S T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ (v : ℝ → Lp ℝ 2 μ) (U : ℕ → ℝ → M → ℝ),
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      (∀ n, ∀ t ∈ Icc s c, Measurable (U n t) ∧ ∀ x, |U n t x| ≤ B) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s c,
        (∫ x, (U n t x - v t x) ^ 2 ∂μ) < ε) ∧
      ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ᶠ n in atTop,
          let w := fun p : P => U n p.1 (κ p.2)
          ContDiffOn ℝ ∞ w (Ioo s c ×ˢ O) ∧
          ∀ p ∈ Ioo s c ×ˢ O, nativeChartHeatResidual ρ A w p = 0 := by
  intro hS s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, U, hv, h0, hvB, hm, hl, hr⟩ :=
    ambient_heat_reference_limit S hS s c T B f hα h hc hg hf hB hb
  refine ⟨v, U, hv, h0, hvB, hm, hl, ?_⟩
  intro β O ho hco hs κ ρ A
  have hκ : ContMDiffOn 𝓘(ℝ, Y) II ∞ κ (closure O) :=
    (contMDiffOn_chart_symm (I := II) β).mono hs
  have hi := hco.image_of_continuousOn hκ.continuousOn
  let : LocallyCompactSpace E := (𝓘(ℝ, E)).locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨W, hw, hW, _, hcW⟩ :=
    exists_open_between_and_isCompact_closure hi isOpen_univ (subset_univ _)
  let V : TopologicalSpace.Opens M := ⟨W, hw⟩
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II V.isOpen)
  have hx : MapsTo κ O (V : Set M) := fun y hy => hW ⟨y, subset_closure hy, rfl⟩
  have ht : Ioo s c ⊆ D.regular := fun _ ht => hg.1 ⟨hα.trans ht.1, ht.2.trans hc⟩
  filter_upwards [hr V hcW] with n hn
  have hd := field_pullback (U := U n) hn.2 ho (hκ.mono subset_closure) hx
  refine ⟨hd, ?_⟩
  rintro ⟨t, y⟩ ⟨htt, hy⟩
  exact (native_heat_chart_field S hS _ β O V isOpen_Ioo ht ho
    (subset_closure.trans hs) hw hx (U n)
    (fun r hrt => (field_on_open (U := U n) hn.2 r hrt).1) hd t htt y hy).mpr
      ((field_on_open (U := U n) hn.2 t htt).2 ⟨κ y, hx hy⟩)

private lemma ambient_heat_chart_limit {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
  IsSolutionOn S → ∀ (s c T B : ℝ) (f : M → ℝ), 0 < s → s < c → c < T →
    nativeDiscHeatControl S T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ (v : ℝ → Lp ℝ 2 μ) (U : ℕ → ℝ → M → ℝ),
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      (∀ n, ∀ t ∈ Icc s c, Measurable (U n t) ∧ ∀ x, |U n t x| ≤ B) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc s c,
        (∫ x, (U n t x - v t x) ^ 2 ∂μ) < ε) ∧
      ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ a b : ℝ, s < a → a < b → b < c →
          let τ := volume.restrict (Icc a b)
          let ν := (volume : Measure Y).restrict O
          let μ₀ := τ.prod ν
          ∃ (z : Lp ℝ 2 μ₀) (u : ℕ → Lp ℝ 2 μ₀),
            (∀ᵐ t ∂τ, (fun y => z (t, y)) =ᵐ[ν] fun y => v t (κ y)) ∧
            Tendsto u atTop (𝓝 z) ∧ ∀ᶠ n in atTop,
              let w := fun p : P => U n p.1 (κ p.2)
              (u n : P → ℝ) =ᵐ[μ₀] w ∧ ContDiffOn ℝ ∞ w (Ioo s c ×ˢ O) ∧
              ∀ p ∈ Ioo s c ×ˢ O, nativeChartHeatResidual ρ A w p = 0 := by
  intro hS s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, U, hv, h0, hvB, hm, hl, hr⟩ :=
    ambient_heat_sequence_charts S hS s c T B f hα h hc hg hf hB hb
  refine ⟨v, U, hv, h0, hvB, hm, hl, ?_⟩
  intro β O ho hco hs κ ρ A a b ha _ hb' τ ν μ₀
  have hμ : IsFiniteMeasure μ := hg.2.1 c ⟨hα.trans h, hc⟩
  have hν : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hco.measure_lt_top).ne
  have hi : Icc a b ⊆ Ioo s c := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb'⟩
  have hi' := hi.trans Ioo_subset_Icc_self
  let q := S.family.metric c
  let R := chartRestrictionLp q β ho.measurableSet hco hs 2
  let w := fun n (p : P) => U n p.1 (κ p.2)
  have hw : ∀ᶠ n in atTop, MemLp (w n) 2 μ₀ := by
    filter_upwards [hr β O ho hco hs] with n hn
    have hcont : ContinuousOn (w n) (Icc a b ×ˢ O) :=
      hn.1.continuousOn.mono (prod_mono hi Subset.rfl)
    have hmeas : AEStronglyMeasurable (w n) μ₀ := by
      unfold μ₀ τ ν
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Icc.prod ho.measurableSet)
    refine MemLp.of_bound hmeas B ?_
    unfold μ₀ τ ν
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod ho.measurableSet)] with p hp
    rw [Real.norm_eq_abs]
    exact (hm n _ (hi' hp.1)).2 _
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      (∫ y, (w n (t, y) - R (v t) y) ^ 2 ∂ν) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hl (ε / (‖R‖ ^ 2 + 1)) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t ht
    have hU : MemLp (U n t) 2 μ :=
      MemLp.of_bound (hm n t (hi' ht)).1.aestronglyMeasurable B
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hm n t (hi' ht)).2 x)
    refine (chart_squared_error q β ho hco hs hU (v t)).trans ?_
    have hs' := (lt_div_iff₀' (by positivity : 0 < ‖R‖ ^ 2 + 1)).mp (hN n hn t (hi' ht))
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (integral_nonneg fun _ => sq_nonneg _)) hs'.le
  obtain ⟨z, u, hz, hu, heq⟩ := native_heat_product_limit ν hν a b (fun t => R (v t)) w
    (R.continuous.comp_continuousOn (hv.mono hi')) hw he
  refine ⟨z, u, ?_, hu, ?_⟩
  · filter_upwards [hz] with t ht
    exact ht.trans (chartRestrictionLp_coeFn q β ho.measurableSet hco hs 2 (v t))
  filter_upwards [heq, hr β O ho hco hs] with n hn hn'
  exact ⟨hn, hn'⟩

private lemma ambient_heat_weak_charts {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
  IsSolutionOn S → ∀ (s c T B : ℝ) (f : M → ℝ), 0 < s → s < c → c < T →
    nativeDiscHeatControl S T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ v : ℝ → Lp ℝ 2 μ,
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ a b : ℝ, s < a → a < b → b < c →
          let τ := volume.restrict (Icc a b)
          let ν := (volume : Measure Y).restrict O
          let μ₀ := τ.prod ν
          let Ω := Ioo a b ×ˢ O
          ∃ (z : Lp ℝ 2 μ₀) (G : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀),
            (∀ᵐ t ∂τ, (fun y => z (t, y)) =ᵐ[ν] fun y => v t (κ y)) ∧
            (∀ i, HasProductWeakDerivative μ₀ Ω (G i) z (some i)) ∧
            ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
              (∫ p, z p * nativeChartHeatDual ρ A φ p ∂μ₀) = 0 := by
  intro hS s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, U, hv, h0, hvB, _, _, hr⟩ :=
    ambient_heat_chart_limit S hS s c T B f hα h hc hg hf hB hb
  refine ⟨v, hv, h0, hvB, ?_⟩
  intro β O ho hco hs κ ρ A a b ha hab hb' τ ν μ₀ Ω
  obtain ⟨l, hsl, hla⟩ := exists_between ha
  obtain ⟨r, hbr, hrc⟩ := exists_between hb'
  obtain ⟨W, hw, hOW, hWs, hWc⟩ := exists_open_between_and_isCompact_closure
    hco (chartTargetEuclid_isOpen (I := II) β) hs
  let Γ := Ioo l r ×ˢ W
  let σ := (volume.restrict (Icc l r)).prod ((volume : Measure Y).restrict W)
  have ht : Icc l r ⊆ D.regular :=
    fun _ hp => hg.1 ⟨(hα.trans hsl).trans_le hp.1, hp.2.trans_lt (hrc.trans hc)⟩
  have hopen : IsOpen Γ := isOpen_Ioo.prod hw
  have hΩ : IsOpen Ω := isOpen_Ioo.prod ho
  have hclose : closure Ω = Icc a b ×ˢ closure O := by
    rw [show Ω = Ioo a b ×ˢ O from rfl, closure_prod_eq, closure_Ioo hab.ne]
  have hΩc : IsCompact (closure Ω) := hclose.symm ▸ isCompact_Icc.prod hco
  have hΩs : closure Ω ⊆ Γ := by
    rw [hclose]
    exact prod_mono (fun _ hp => ⟨hla.trans_le hp.1, hp.2.trans_lt hbr⟩) hOW
  have hi : Γ ⊆ D.regular ×ˢ closure W :=
    prod_mono (Ioo_subset_Icc_self.trans ht) subset_closure
  have hρ : ContDiffOn ℝ ∞ ρ Γ := (chart_density_smooth hS.smoothMetric β hWs).mono hi
  have hA (i j) : ContDiffOn ℝ ∞ (A i j) Γ :=
    (chart_weighted_smooth hS.smoothMetric β hWs i j).mono hi
  have hg' := native_metric_heat_gradient S hS l r ht β W hw hWc hWs Ω hΩ hΩc hΩs
  obtain ⟨z, u, hz, hu, he⟩ := hr β W hw hWc hWs l r hsl (hla.trans (hab.trans hbr)) hrc
  let w := fun k (p : P) => U k p.1 (κ p.2)
  have he' : ∀ᶠ k in atTop, (u k : P → ℝ) =ᵐ[σ] w k ∧ ContDiffOn ℝ ∞ (w k) Γ ∧
      ∀ p ∈ Γ, nativeChartHeatResidual ρ A (w k) p = 0 := by
    have hsub : Γ ⊆ Ioo s c ×ˢ W := prod_mono (Ioo_subset_Ioo hsl.le hrc.le) Subset.rfl
    filter_upwards [he] with k hk
    exact ⟨hk.1, hk.2.1.mono hsub, fun p hp => hk.2.2 p (hsub hp)⟩
  obtain ⟨y, G, hy, hd, hq, _⟩ := native_heat_weak_limit Γ hopen Ω hΩ hΩc hΩs ρ A hρ hA
    hg' σ μ₀ (measure_cylinder volume l r W) (measure_cylinder volume a b O) z u w hu he'
  refine ⟨y, G, ?_, hd, hq⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hy,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hla.le hbr.le) hz] with t hyt hzt
  exact EventuallyEq.trans hyt (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hOW) hzt)

private lemma ambient_heat_smooth_charts {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
  IsSolutionOn S → ∀ (s c T B : ℝ) (f : M → ℝ), 0 < s → s < c → c < T →
    nativeDiscHeatControl S T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    let μ := riemannianVolumeMeasure II M (S.family.metric c)
    ∃ v : ℝ → Lp ℝ 2 μ,
      ContinuousOn v (Icc s c) ∧ (v s : M → ℝ) =ᵐ[μ] f ∧
      (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) ∧
      ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        let κ := scalarHeatChartInverse (I := II) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ a b : ℝ, s < a → a < b → b < c →
          ∃ w : P → ℝ, ContDiffOn ℝ ∞ w (Ioo a b ×ˢ O) ∧
            (∀ p ∈ Ioo a b ×ˢ O, nativeChartHeatResidual ρ A w p = 0) ∧
            ∀ t ∈ Ioo a b,
              ((fun y => v t (κ y)) =ᵐ[volume.restrict O] fun y => w (t, y)) ∧
              ∀ y ∈ O, |w (t, y)| ≤ B := by
  intro hS s c T B f hα h hc hg hf hB hb μ
  obtain ⟨v, hv, h0, hvB, hr⟩ :=
    ambient_heat_weak_charts S hS s c T B f hα h hc hg hf hB hb
  refine ⟨v, hv, h0, hvB, ?_⟩
  intro β O ho hco hs κ ρ A a b ha hab hb'
  obtain ⟨l, hsl, hla⟩ := exists_between ha
  obtain ⟨r, hbr, hrc⟩ := exists_between hb'
  obtain ⟨W, hw, hOW, hWs, hWc⟩ := exists_open_between_and_isCompact_closure
    hco (chartTargetEuclid_isOpen (I := II) β) hs
  have ht : Icc l r ⊆ D.regular :=
    fun _ hp => hg.1 ⟨(hα.trans hsl).trans_le hp.1, hp.2.trans_lt (hrc.trans hc)⟩
  obtain ⟨z, G, hz, hd, hq⟩ := hr β W hw hWc hWs l r hsl (hla.trans (hab.trans hbr)) hrc
  obtain ⟨w, hcw, he, hp⟩ :=
    recover_caloric S hS hla hab hbr ht β hw hWc hWs ho hOW z G hd hq
  refine ⟨w, hcw, hp, ?_⟩
  let q := S.family.metric c
  let R := chartRestrictionLp q β ho.measurableSet hco hs 2
  let u := fun t => R (v (projIcc s c h.le t))
  have hu : Continuous u := R.continuous.comp (hv.domRestrict.comp continuous_projIcc)
  have hi : Icc a b ⊆ Icc s c := Icc_subset_Icc ha.le hb'.le
  have hrep (t) (ht : t ∈ Icc a b) :
      (u t : Y → ℝ) =ᵐ[volume.restrict O] fun y => v t (κ y) := by
    unfold u
    rw [projIcc_of_mem h.le (hi ht)]
    exact chartRestrictionLp_coeFn q β ho.measurableSet hco hs 2 (v t)
  have hw' : ∀ᵐ t ∂volume.restrict (Icc a b), (u t : Y → ℝ) =ᵐ[volume.restrict O]
      fun y => w (t, y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ae_of_ae_prod he,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hla.le hbr.le) hz] with t ht hwz hzt
    have hz' := ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hOW) hzt
    exact (hrep t ht).trans (EventuallyEq.trans (EventuallyEq.symm hz') hwz)
  intro t htt
  have htc := Ioo_subset_Icc_self htt
  have hwt := (hrep t htc).symm.trans (every_slice ho hcw.continuousOn hu hw' t htt)
  refine ⟨hwt, ?_⟩
  apply sharp_on_chart ho (v := fun y => w (t, y))
    (hcw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨htt, hy⟩))
  filter_upwards [hwt, ae_chartInverse_of_ae q β ho.measurableSet hco hs (hvB t (hi htc))]
    with y hy hby
  rw [← hy]
  exact hby

private lemma ambient_proper_heat_existence {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) :
  IsSolutionOn S → ∀ (s c T B : ℝ) (f : M → ℝ), 0 < s → s < c → c < T →
    nativeDiscHeatControl S T → Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
    ∃ U, nativeContinuousHeat S s c U ∧ U s = f ∧
      ∀ t ∈ Ico s c, ∀ x, |U t x| ≤ B := by
  intro hS s c T B f hα h hc hg hf hB hb
  obtain ⟨v, hv, h0, hvB, hr⟩ :=
    ambient_heat_smooth_charts S hS s c T B f hα h hc hg hf hB hb
  have ht : Icc s c ⊆ D.regular := fun _ ht => hg.1 ⟨hα.trans_le ht.1, ht.2.trans_lt hc⟩
  have hpath := native_heat_intrinsic_gluing S hS s c h ht f B v hf hv h0 hvB
  have hx : ∃ u, nativeInteriorHeat S s c u ∧ nativeInitialSquare S s f u ∧
      ∀ t ∈ Ioo s c, ∀ x, |u t x| ≤ B := by
    obtain ⟨u, hu, hs, he⟩ := hpath (by
      intro β O ho hco hsub κ ρ A a b ha hab hb'
      obtain ⟨w, hw, hp, hwv⟩ := hr β O ho hco hsub a b ha hab hb'
      exact ⟨w, hw, hp, fun t ht => (hwv t ht).1⟩)
    exact ⟨u, hu, hs, fun t ht => (he t ht).1⟩
  obtain ⟨u, hu, hs, he⟩ := hx
  obtain ⟨U, hU, hUf, hUu⟩ :=
    native_heat_square_continuity S hS s c h (Ico_subset_Icc_self.trans ht) f u hf hu hs
      (fun b h' => ⟨B, fun t ht => he t ⟨ht.1, ht.2.trans_lt h'.2⟩⟩)
  refine ⟨U, hU, hUf, ?_⟩
  intro t htt x
  rcases htt.1.eq_or_lt with h' | h'
  · rw [← h', hUf]
    exact hb x
  rw [hUu t ⟨h', htt.2⟩ x]
  exact he t ⟨h', htt.2⟩ x

end AmbientExhaustion

/-- Construct the full scalar evolution from the transported tests. -/
theorem native_disc_iso_marking_heatfull : nativeDiscIsoMarkingHeatfullContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis X' _ π b' p' b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ resLift resUnit S R hq hconn hα hi' had' hiso hR hpa'
    s' _ _ _ N _ _ pts tar hm' q hcont I flow
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hsol, F, hF, hratio, hnorm, heq, H, hH, L', hL, hbound, hdense, φ, hφ, hlim', P₀, hp,
    V₀, hnV, hv₀, hd', hr', hfull, hrest, hwindow, hdom, hT, hψ, hk, hi, hlevi, hcurr, hinner,
    horders, htlim, hco, hcv, hterm⟩ :=
    native_disc_iso_marking_heattest 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis π b' hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' i'₀ c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
      s' pts tar hm' hcont
  refine ⟨hsol, F, hF, hratio, hnorm, heq, H, hH, L', hL, hbound, hdense, φ, hφ, hlim', P₀, hp,
    V₀, hnV, hv₀, hd', hr', hfull, hrest, hwindow, hdom, hT, hψ, hk, hi, hlevi, hcurr, hinner,
    horders, htlim, hco, hcv, ?_⟩
  intro hΩ' hV' hloc₁ hdist₁ X₀ ι G₀ m₀
  obtain ⟨hpi, hat, hX, mark, hlip, hm₀, hr₀, hmain⟩ := hterm
  refine ⟨hpi, hat, hX, mark, hlip, hm₀, hr₀, ?_⟩
  intro hpre
  obtain ⟨e', he', k', htr, hfix, hwin, htail⟩ := hmain hpre
  refine ⟨e', he', k', htr, hfix, hwin, ?_⟩
  intro δ'
  obtain ⟨hterm', hmove, hu'⟩ := htail
  refine ⟨hterm', ?_, hu'⟩
  intro V _ _ _ _ _ _ h' i' hi' hj' hd' hg' ν' A₀
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨hctrl, hrows⟩ := hmove h' i' hi' hj' hd' hg'
  refine ⟨hctrl, ?_, hrows⟩
  intro hA
  have hshort : nativeDiscShortHeat A₀ T := by
    intro s hs F c hc
    exact ambient_proper_heat_existence A₀ hA s c T ‖F‖ F hs.1 hc.1 hc.2 hctrl
      F.continuous (norm_nonneg _)
      (fun x => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x)
  let : Nonempty Ω := hn
  have hdense' : DenseRange i' :=
    (native_disc_marking_restore (g t₀) (h' t₀) i' hi' hj' hd' (hg' t₀ ht)).2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hforce, _⟩ :=
    native_disc_iso_heat 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i'₀ c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq
  obtain ⟨Q, hQ, _⟩ := native_disc_marking_heatfull flow A₀ T i' hi' hdense' hg'
    hsol (fun s hs b hb => (hforce s hs b hb).1) hshort
  exact ⟨Q, hQ⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_heatfull))

end DifferentialGeometry.PDE.RicciFlow
end
