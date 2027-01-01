/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingLiftpoint
import OriginalDiscMarkingZariskiSources

/-! # Scheme lifts and exact open images of the two comparisons -/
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

/-- Scheme lifts and exact open images of the two comparisons. -/
def nativeDiscIsoMarkingLiftpointContract : Prop :=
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
              let Xt := UniformSpace.Completion W
              let ι : W → Xt := fun x => x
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
              ∃ hX : CompactSpace Xt, let : CompactSpace Xt := hX
              ∃ mark : Xt → γ → γ → ℂ, LipschitzWith L.toNNReal mark ∧
              (∀ x : W, mark (ι x) = F x.val.val) ∧ Set.range mark = Set.range F ∧
              ((∀ y, IsPreconnected {b | q b = y}) →
              ∃ e : Xt ≃ₜ N, (∀ x : W, e (ι x) = q x.val.val) ∧
              ∃ k : ∀ r, Xt → Lp ℝ 2 (m r),
                (∀ s ∈ Ioo 0 T,
                  nativeDiscRowTrace (m s) ι Subtype.val T (P s) (k s) ∧
                  ∀ u, nativeDiscRowTrace (m s) ι Subtype.val T (P s) u → u = k s) ∧
                (∀ a ∈ Ioo 0 T, ∀ z,
                  nativeFixedPoleHeat a T (fun s => nativeRowMeasure (m s) (k s z)) P) ∧
                let H := fun s (f : Ω →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (m s) (k s z)
                (∀ a ∈ Ioo 0 T, ∃ K : ℝ, 0 < K ∧
                (∀ s ∈ Ico a T,
                  nativeHeatRowFamily (m s) (Subtype.val : G → Xt)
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
                let δ := fun (s : ℝ) (z w : Xt) =>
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
                  ∃! e : Xt ≃ᵢ UniformSpace.Completion V,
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
                  (nativeDiscJointMetric h T → IsSolutionOn A ∧
                    ∃ Q, nativeDiscHeatEvolution A T Q) ∧
                  ∃ l : ∀ s, Xt → Lp ℝ 2 (ν s),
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
                (∀ {Z₁ : Type uResolution} [TopologicalSpace Z₁] [ChartedSpace E Z₁]
                  [IsManifold 𝓘(ℂ, E) ∞ Z₁] [T2Space Z₁] [SigmaCompactSpace Z₁]
                  [PreconnectedSpace Z₁] (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁) (j₀ : W → Z₁),
                  IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j₀ →
                  ∀ r₁ : Z₁ → (Spec (CommRingCat.of ℂ) ⟶ X'),
                  nativeDiscPointCharts 𝒞 i' v' hv' E r₁ →
                  (∀ y, r₁ y ≫ s' = 𝟙 _) →
                  (∀ x : W, r₁ (j₀ x) = (pts x.val.val).val ≫ p') →
                  (∀ (x : W) (v w : TangentSpace 𝓘(ℝ, E) x),
                    hT.inner x v w = h₀'.inner (j₀ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j₀ x v)
                      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j₀ x w)) →
                 ∀ {V : Type uResolution} [TopologicalSpace V] [ChartedSpace E V]
                  [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [SigmaCompactSpace V]
                  [PreconnectedSpace V] (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V) (iV : Ω → V)
                  (hi : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV),
                  ∀ rV : V → (Spec (CommRingCat.of ℂ) ⟶ X),
                  nativeDiscPointCharts 𝒜 i v hv E rV →
                  (∀ y, rV y ≫ π ≫ s' = 𝟙 _) →
                  (∀ x : Ω, rV (iV x) = (pts x.val).val ≫ p₀) →
                  (∀ t ∈ Ioo 0 T, ∀ (x : Ω) (v w : TangentSpace 𝓘(ℝ, E) x),
                    (g t).inner x v w = (h t).inner (iV x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x v)
                      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) iV x w)) →
                  nativeDiscJointMetric h T →
                  letI : MeasurableSpace V := borel V
                  letI : BorelSpace V := ⟨rfl⟩
                  let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
                  let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
                  let q₀ := fun x : W => q x.val.val
                  let j := iV ∘ (Subtype.val : W → Ω)
                  (∃ Q, nativeDiscHeatEvolution A T Q) ∧
                  ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
                    (∀ Q, nativeDiscHeatEvolution A T Q →
                      (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                        ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
                      ∀ a ∈ Ioo 0 T, ∀ y,
                        nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
                    let : LocallyCompactSpace Z₁ :=
                      Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                    let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
                    let G := fun s y z =>
                      let : LocallyCompactSpace V :=
                        Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                      let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
                      nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                        (nativeRowMeasure (ν s) (l s z))
                    nativeDiscMarkedLimit (fun x => (j₀ x : UniformSpace.Completion Z₁))
                      q₀ T G) ∧
                let D := fun y z => dist (e.symm y) (e.symm z)
                let d := fun t y z => δ t (e.symm y) (e.symm z)
                TendstoUniformly (fun t (p : N × N) => d t p.1 p.2)
                  (fun p => D p.1 p.2) (𝓝[<] T) ∧
                let δ_in := fun y z => limUnder (𝓝[<] T) (fun s => d s y z)
                D = δ_in ∧
                ∀ Δ : N → N → ℝ,
                  (∀ y z, Tendsto (fun t => d t y z) (𝓝[<] T) (𝓝 (Δ y z))) → D = Δ)

private lemma point_restrict {M X : Scheme.{0}} (p : M ⟶ X)
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (U : M.Opens)
    {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y)
    (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    (ha : Function.Injective a) (hu : ∀ x, a x (IsLocalRing.closedPoint ℂ) ∈ U)
    (hcover : ∀ z : Spec (CommRingCat.of ℂ) ⟶ M,
      z (IsLocalRing.closedPoint ℂ) ∈ U → z ≫ p ≫ s = 𝟙 _ → ∃ x, a x = z)
    (hΩ : ∀ x, x ∈ Ω ↔ ∃ O : X.Opens, p (a x (IsLocalRing.closedPoint ℂ)) ∈ O ∧
      IsIso (p ∣_ O)) :
    let b := fun x : Ω => a x.val ≫ p
    ∃ D : X.Opens, Function.Injective b ∧
      (∀ x, b x (IsLocalRing.closedPoint ℂ) ∈ D) ∧
      ∀ z : Spec (CommRingCat.of ℂ) ⟶ X,
        z (IsLocalRing.closedPoint ℂ) ∈ D → z ≫ s = 𝟙 _ → ∃ x, b x = z := by
  intro b
  obtain ⟨D, hD, hl⟩ := native_disc_marking_liftpoint p U
  have hd (x : Ω) : b x (IsLocalRing.closedPoint ℂ) ∈ D :=
    (hD _).mpr ⟨hu x.val, (hΩ x.val).mp x.property⟩
  refine ⟨D, ?_, hd, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply ha
    exact (hl (b y) (hd y)).unique (show a x.val ≫ p = b y from hxy)
      (show a y.val ≫ p = b y from rfl)
  intro z hz hs
  obtain ⟨y, hy, _⟩ := hl z hz
  rw [← hy] at hz
  obtain ⟨hyu, hyo⟩ := (hD _).mp hz
  obtain ⟨x, rfl⟩ := hcover y hyu (by rw [← Category.assoc, hy, hs])
  exact ⟨⟨x, (hΩ x).mpr hyo⟩, hy⟩

private lemma point_range {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{0}} (i : X ⟶ Proj 𝒜) {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (hr : nativeDiscPointCharts 𝒜 i v hv F r)
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (hs : ∀ y, r y ≫ s = 𝟙 _)
    {U : Type*} (j : U → V) (b : U → (Spec (CommRingCat.of ℂ) ⟶ X))
    (hj : ∀ x, r (j x) = b x)
    (hb : ∃ D : X.Opens, Function.Injective b ∧
      (∀ x, b x (IsLocalRing.closedPoint ℂ) ∈ D) ∧
      ∀ z : Spec (CommRingCat.of ℂ) ⟶ X,
        z (IsLocalRing.closedPoint ℂ) ∈ D → z ≫ s = 𝟙 _ → ∃ x, b x = z) :
    Function.Injective j ∧ nativeDiscZariskiImage 𝒜 i v hv F (range j) := by
  obtain ⟨D, hinj, hd, hc⟩ := hb
  obtain ⟨hr', ε, hε, hchart⟩ := hr
  refine ⟨fun x y h => hinj ((hj x).symm.trans ((congrArg r h).trans (hj y))),
    fun y => r y (IsLocalRing.closedPoint ℂ), ε, D, hε, ?_, hchart⟩
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    exact (congrArg (fun z : Spec (CommRingCat.of ℂ) ⟶ X =>
      z (IsLocalRing.closedPoint ℂ) ∈ D) (hj x)).mpr (hd x)
  intro hy
  obtain ⟨x, hx⟩ := hc (r y) hy (hs y)
  exact ⟨x, hr' ((hj x).trans hx)⟩

/-- Lift over the resolution first and use exactly its image in the
second lift. This keeps both prescribed maps on their whole domains. -/
theorem native_disc_iso_marking_liftpoint : nativeDiscIsoMarkingLiftpointContract 𝒜 := by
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
    native_disc_iso_marking_zariski 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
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
  obtain ⟨hterm', hmove, hboth, hu'⟩ := htail
  refine ⟨hterm', hmove, ?_, hu'⟩
  intro Z₁ _ _ _ _ _ _ h₁' j₀ hj₀ r₁ hr₁ hs₁ he₁ hg₀
    V _ _ _ _ _ _ h' iV hiV rV hrV hsV heV hgV hjoint
  let a₀ := fun y => (pts y).val
  have hin : Function.Injective a₀ := fun _ _ h => pts.injective (Subtype.ext h)
  have hb₀ := point_restrict p₀ (π ≫ s') ⊤ Ω a₀ hin (fun _ => trivial)
    (by
      intro z _ hz
      obtain ⟨x, hx⟩ := pts.surjective ⟨z, by rw [show p' = p₀ ≫ π from rfl,
        Category.assoc, hz]⟩
      exact ⟨x, congrArg Subtype.val hx⟩)
    (by
      intro x
      rw [hΩ, hm'])
  obtain ⟨hjV, hdV⟩ :=
    point_range 𝒜 i v hv E rV hrV (π ≫ s') hsV iV (fun x => a₀ x.val ≫ p₀) heV hb₀
  obtain ⟨O', hino, ho', hco'⟩ := hb₀
  let b₀ := fun x : Ω => a₀ x.val ≫ p₀
  have hb₁ := point_restrict π s' O' V₀ b₀ hino ho' hco' (by
    intro x
    rw [hv₀, hm']
    rfl)
  obtain ⟨hinj₀, hd₀⟩ :=
    point_range 𝒞 i'₀ v' hv' E r₁ hr₁ s' hs₁ j₀ (fun x => b₀ x.val ≫ π)
      (fun x => (he₁ x).trans (Category.assoc _ _ _).symm) hb₁
  exact hboth h₁' j₀ hj₀ hinj₀ hd₀ hg₀ h' iV hiV hjV hdV hgV hjoint

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_liftpoint))

end DifferentialGeometry.PDE.RicciFlow
end
