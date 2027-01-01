/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSheetlift
import OriginalDiscMarkingSheetmassSources

/-! # Graph partitions at missing points of the original piece -/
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

/-- Graph partitions at missing points of the original piece. -/
def nativeDiscIsoMarkingSheetliftContract : Prop :=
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
              (let : ConnectedSpace Y := hcon
                let : LocallyCompactSpace Y :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace Y := h.toPseudoMetricSpace
                let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
                let j := fun x : W => x.val.val
                ∀ e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 2)),
                let ρ := (modelHaar (E := E)).map e
                ∀ p, ∀ s : ℝ, 0 < s → Metric.closedBall (c p p) (2 * s) ⊆ U p →
                let D := (S p).subtypeRestr hW
                ∃ d : E → ℂ, Measure.IsAddHaarMeasure ρ ∧
                  AnalyticOnNhd ℂ d (Metric.closedBall (c p p) s) ∧
                  (∀ z ∈ Metric.ball (c p p) s, d z ≠ 0 → z ∈ D.target) ∧
                  ∀ y, IsPreconnected {b | q b = y} →
                  ∀ (K : Set E) (δ J : ℝ) (w : Y → ℝ) (χ' : Y → E),
                    IsCompact K → 0 < δ → 0 ≤ J →
                    (∀ x ∈ K, dist x (c p p) + δ < s) →
                    Measurable w → Measurable χ' → (∀ x, w x ∈ Icc (0 : ℝ) 1) →
                    (∀ x, w x ≠ 0 → x ∈ (c p).source ∧ χ' x = c p x ∧ χ' x ∈ K) →
                    (∀ x b, q b = y → dist x b ≤ δ → |w x - w b| ≤ J * dist x b ∧
                      (w x ≠ 0 → b ∈ (c p).source ∧ χ' b = c p b ∧ χ' b ∈ K ∧
                        dist (χ' x) (χ' b) ≤ J * dist x b)) →
                    ∀ ν' : Measure W, ν' ≤ μ₀.comap j →
                      nativeGeometricPatch ρ hT j ν' {b | q b = y} w (e ∘ χ')
                        (D.symm ∘ e.symm)
                        {z | z ∈ Metric.ball (e (c p p)) s ∧ d (e.symm z) ≠ 0}) ∧
              (let : ConnectedSpace Y := hcon
                let : LocallyCompactSpace Y :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace Y := h.toPseudoMetricSpace
                let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
                let j := fun x : W => x.val.val
                ∃ (e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 2))) (l : ℕ)
                  (p : Fin l → Y) (s : Fin l → ℝ) (w : Fin l → Y → ℝ) (χ' : Fin l → Y → E)
                  (d : Fin l → E → ℂ),
                  let ρE := (modelHaar (E := E)).map e
                  Measure.IsAddHaarMeasure ρE ∧
                  (∀ x, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1) ∧
                  (∀ i, let b := p i
                    let D := (S b).subtypeRestr hW
                    0 < s i ∧ Metric.closedBall (c b b) (2 * s i) ⊆ U b ∧
                    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (w i) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (χ' i) ∧
                    (∀ x, w i x ∈ Icc (0 : ℝ) 1) ∧
                    (∀ᶠ x in 𝓝ˢ (tsupport (w i)), x ∈ (c b).source ∧ χ' i x = c b x ∧
                      χ' i x ∈ Metric.ball (c b b) (s i / 2)) ∧
                    AnalyticOnNhd ℂ (d i) (Metric.closedBall (c b b) (s i)) ∧
                    (∀ z ∈ Metric.ball (c b b) (s i), d i z ≠ 0 → z ∈ D.target) ∧
                    ∀ y, IsPreconnected {a | q a = y} →
                      ∀ ν' : Measure W, ν' ≤ μ₀.comap j →
                        nativeGeometricPatch ρE hT j ν' {a | q a = y} (w i) (e ∘ χ' i)
                          (D.symm ∘ e.symm)
                          {z | z ∈ Metric.ball (e (c b b)) (s i) ∧ d i (e.symm z) ≠ 0}) ∧
                  let A := EuclideanSpace ℂ (Fin (n + 2))
                  let G := fun i => ((S (p i)).subtypeRestr hW).symm ∘ e.symm
                  let B := fun i => {z : A | z ∈ Metric.ball (e (c (p i) (p i))) (s i) ∧
                    d i (e.symm z) ≠ 0}
                  let u := fun z : X => fun i =>
                    (B i).indicator (fun x => dist z (G i x : X))
                  (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (law : Measure A) (C : ℝ),
                    nativeDiscLaw ρE law C → ∀ z : X,
                      let a := fun i x => ∫ b, u z i (e (χ' i x) + r • b) ∂law
                      (∀ i, (∀ x ∈ tsupport (w i), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a i) x) ∧
                        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => w i x * a i x)) ∧
                      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => ∑ i, w i x * a i x)) ∧
                  (∀ i, let b := p i
                    let P₀ := Function.extend (Subtype.val : Ω → Y) φ (0 : Y → ℝ)
                    let H := fun y => limsup P₀ (𝓝[↑Ω] y)
                    let v := (U b).indicator (fun x => H ((c b).symm x) + P₁ b (ρ b x))
                    ∀ (law : Measure A) (C L : ℝ),
                      nativeSpatialLaw.{0, uChart, uResolution} ρE law C L →
                      ∀ z : X, ∀ r : ℝ, 0 < r →
                        ∀ x : A, dist x (e (c b b)) + r < s i →
                          let U' := fun a => ∫ w, u z i (a + r • w) ∂law
                          let V' := fun a => ∫ w, v (e.symm (a + r • w)) ∂law
                          ContDiffAt ℝ ∞ U' x ∧ ContDiffAt ℝ ∞ V' x ∧
                            ∀ a : A, (fderiv ℝ U' x a) ^ 2 +
                              (fderiv ℝ U' x (Complex.I • a)) ^ 2 ≤ nativeDiscLevi V' x a) ∧
                  (∀ y, IsPreconnected {a | q a = y} → ∀ i, let b := p i
                    let P₀ := Function.extend (Subtype.val : Ω → Y) φ (0 : Y → ℝ)
                    let H := fun y => limsup P₀ (𝓝[↑Ω] y)
                    let v := (U b).indicator (fun x => H ((c b).symm x) + P₁ b (ρ b x))
                    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
                      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ ε r ∧
                        ∀ a ∈ Metric.closedBall (c b b) (s i / 2), q ((c b).symm a) = y →
                        ∀ K : ℝ, 3 < K → K * r ≤ Real.sqrt r →
                        let t := (K - 1) * r / 2
                        let m := modelHaar.real (Metric.ball (0 : E) t)
                        let σ := (modelHaar (E := E)).restrict (Metric.ball 0 (t - r))
                        let J := (2 : ℝ) ^ Module.finrank ℝ E
                        ∀ (C : ℝ) (μ ν : Measure E) [IsProbabilityMeasure μ]
                          [IsProbabilityMeasure ν], 0 ≤ C →
                          μ ≤ ENNReal.ofReal (C / m) • σ → ν ≤ ENNReal.ofReal (C / m) • σ →
                          ∀ z : X,
                            let D := fun x => u z i (e (a + x))
                            |(∫ x, v (a + x) ∂ν) - ∫ x, v (a + x) ∂μ| * (-Real.log r) ≤
                              C * J * (2 * Real.log K * ε r) ∧
                            ((∫ x, D x ∂ν) - ∫ x, D x ∂μ) ^ 2 * (-Real.log r) ≤
                              8 * (Module.finrank ℝ E : ℝ) * C ^ 2 * J ^ 2 *
                                (2 * Real.log K * ε r)) ∧
                  (∀ i j, let b := p i
                    let d' := p j
                    let T := (c d').symm.trans (c b)
                    ∃ δ J : ℝ, 0 < δ ∧ 3 < J ∧
                      ∀ x ∈ tsupport (w i) ∩ tsupport (w j),
                        let a := c d' x
                        let u₀ := c b x
                        χ' j x = a ∧ χ' i x = u₀ ∧ T a = u₀ ∧
                        ∀ r ∈ Ioo (0 : ℝ) δ, Metric.ball a r ⊆ T.source ∧
                        ∀ K : ℝ, J ≤ K →
                          let t := (K - 1) * r / 2
                          let m := modelHaar.real (Metric.ball (0 : E) t)
                          let σ := (modelHaar (E := E)).restrict (Metric.ball 0 (t - r))
                          let B := J * modelHaar.real (Metric.ball (0 : E) ((K - 1) / 2))
                          (∀ z ∈ Metric.ball a r, dist (T z) u₀ < t - r) ∧
                          ∀ (law : Measure A) (C : ℝ), nativeDiscLaw ρE law C →
                            let F := fun z => T (e.symm (e a + r • z)) - u₀
                            AEMeasurable F law ∧ IsProbabilityMeasure (law.map F) ∧
                              law.map F ≤ ENNReal.ofReal (C * B / m) • σ) ∧
                  (∀ y, IsPreconnected {a | q a = y} → ∀ i, let b := p i
                    let P₀ := Function.extend (Subtype.val : Ω → Y) φ (0 : Y → ℝ)
                    let H := fun y => limsup P₀ (𝓝[↑Ω] y)
                    let P := fun x => P₁ b (ρ b x)
                    let v := (U b).indicator (fun x => H ((c b).symm x) + P x)
                    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Metric.closedBall (c b b) (s i / 2),
                      ∀ R ∈ Ioo (0 : ℝ) (s i / 2), ∀ (law : Measure A)
                        [IsProbabilityMeasure law] (F : A → E),
                        AEMeasurable F law → law.map F ≪ modelHaar →
                        (∀ᵐ z ∂law, ‖F z‖ < R) →
                        let I := ∫ x, v (a + x) ∂law.map F
                        I = (∫ z, v (a + F z) ∂law) ∧
                        |I - P a - ∫ z, H ((c b).symm (a + F z)) ∂law| ≤ L * R ∧
                        ∀ z : X,
                          let D := Function.extend j (fun w : W => dist z (ι w)) (0 : Y → ℝ)
                          let J := ∫ x, u z i (e (a + x)) ∂law.map F
                          J = (∫ w, u z i (e (a + F w)) ∂law) ∧
                          J = ∫ w, D ((c b).symm (a + F w)) ∂law) ∧
                  (∀ y, IsPreconnected {a | q a = y} → ∀ i j,
                    let Q := fun i => (c (p i)).symm
                    let P₀ := Function.extend (Subtype.val : Ω → Y) φ (0 : Y → ℝ)
                    let H := fun y => limsup P₀ (𝓝[↑Ω] y)
                    let P := fun i x => P₁ (p i) (ρ (p i) x)
                    let v := fun i => (U (p i)).indicator (fun x => H (Q i x) + P i x)
                    ∃ δ K B L : ℝ, 0 < δ ∧ 3 < K ∧ 0 ≤ B ∧ 0 ≤ L ∧
                      ∀ r ∈ Ioo (0 : ℝ) δ, ∀ x ∈ tsupport (w i) ∩ tsupport (w j),
                      ∀ (law : Measure A) (C : ℝ), nativeDiscLaw ρE law C →
                        let a := χ' i x
                        let t := (K - 1) * r / 2
                        let m := modelHaar.real (Metric.ball (0 : E) t)
                        let σ := (modelHaar (E := E)).restrict (Metric.ball 0 (t - r))
                        let V := fun i => ∫ z, v i (e.symm (e (χ' i x) + r • z)) ∂law
                        ∃ μ ν : Measure E, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
                          μ ≤ ENNReal.ofReal (C * B / m) • σ ∧ ν ≤ ENNReal.ofReal (C * B / m) • σ ∧
                          (∫ z, v i (a + z) ∂μ) = V i ∧
                          |((∫ z, v i (a + z) ∂ν) - P i a) - (V j - P j (χ' j x))| ≤ L * r ∧
                          ∀ z : X,
                            let W := fun i => ∫ w, u z i (e (χ' i x) + r • w) ∂law
                            (∫ b, u z i (e (a + b)) ∂μ) = W i ∧
                            (∫ b, u z i (e (a + b)) ∂ν) = W j) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let Q := fun i => (c (p i)).symm
                    let P₀ := Function.extend (Subtype.val : Ω → Y) φ (0 : Y → ℝ)
                    let H := fun y => limsup P₀ (𝓝[↑Ω] y)
                    let P := fun i x => P₁ (p i) (ρ (p i) x)
                    let v := fun i => (U (p i)).indicator (fun x => H (Q i x) + P i x)
                    ∃ k : Fin l → ℝ, (∀ i, ∀ x ∈ tsupport (w i), q x = y →
                      P i (χ' i x) = k i) ∧
                    ∀ (law : Measure A) (C : ℝ), nativeDiscLaw ρE law C →
                      let V := fun (r : ℝ) x i =>
                        (∫ z, v i (e.symm (e (χ' i x) + r • z)) ∂law) - k i
                      let W := fun (r : ℝ) x i z => ∫ b, u z i (e (χ' i x) + r • b) ∂law
                      ∃ α : ℝ → ℝ, Tendsto α (𝓝[>] 0) (𝓝 0) ∧
                        Tendsto (fun r => α r * (-Real.log r)) (𝓝[>] 0) (𝓝 0) ∧
                        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧
                          ∀ i j, ∀ x ∈ tsupport (w i) ∩ tsupport (w j), q x = y →
                            |V r x i - V r x j| ≤ α r ∧
                            ∀ z, |W r x i z - W r x j z| ≤ Real.sqrt (α r)) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    ∀ (law : Measure A) (C L : ℝ),
                      nativeSpatialLaw.{0, uChart, uResolution} ρE law C L →
                      ∃ α : ℝ → ℝ, Tendsto α (𝓝[>] 0) (𝓝 0) ∧
                        Tendsto (fun r => α r * (-Real.log r)) (𝓝[>] 0) (𝓝 0) ∧
                        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧ ∀ z : X,
                          ∃ U' V' : Fin l → Y → ℝ,
                            (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (U' i) ∧
                              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (V' i)) ∧
                            (∀ x, (∑ i, w i x * U' i x) =
                              ∑ i, w i x * ∫ b, u z i (e (χ' i x) + r • b) ∂law) ∧
                            (∀ i j, ∀ x ∈ tsupport (w i) ∩ tsupport (w j), q x = y →
                              |V' i x - V' j x| ≤ α r ∧
                              |U' i x - U' j x| ≤ Real.sqrt (α r)) ∧
                            ∀ i, ∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
                              (G : N → Y) (x : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, E) 2 G x →
                              G x ∈ tsupport (w i) → ∀ v : N,
                                (fderiv ℝ (U' i ∘ G) x v) ^ 2 +
                                  (fderiv ℝ (U' i ∘ G) x (Complex.I • v)) ^ 2 ≤
                                    nativeDiscLevi (V' i ∘ G) x v) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    ∀ (law : Measure A) (C L : ℝ),
                      nativeSpatialLaw.{0, uChart, uResolution} ρE law C L →
                      ∃ α : ℝ → ℝ, Tendsto α (𝓝[>] 0) (𝓝 0) ∧
                        Tendsto (fun r => α r * (-Real.log r)) (𝓝[>] 0) (𝓝 0) ∧
                        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧ ∀ z : X,
                          let W := fun x => ∑ i,
                            w i x * ∫ b, u z i (e (χ' i x) + r • b) ∂law
                          ∃ U' V' : Fin l → Y → ℝ,
                            (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (U' i) ∧
                              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (V' i)) ∧
                            ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
                              (G : F → Y) (x : F), ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) 2 G x →
                              q (G x) = y → ∀ {m : ℕ} (v : Fin m → F),
                              let D := fun f : Y → ℝ => ∑ k, ((fderiv ℝ (f ∘ G) x (v k)) ^ 2 +
                                (fderiv ℝ (f ∘ G) x (Complex.I • v k)) ^ 2)
                              let T := fun f : Y → ℝ => ∑ k, nativeDiscLevi (f ∘ G) x (v k)
                              ∃ (g h : Fin l → ℝ) (u₀ b : ℝ),
                                (∑ i, h i) = 0 ∧ (∑ i, T (w i)) = 0 ∧
                                D W = ((∑ i, w i (G x) * g i) + ∑ i, U' i (G x) * h i) ^ 2 ∧
                                (∑ i, |h i|) ^ 2 ≤ (∑ i, Real.sqrt (D (w i))) ^ 2 ∧
                                ∀ i, (0 < w i (G x) → g i ^ 2 ≤ T (V' i)) ∧
                                  (h i ≠ 0 → |U' i (G x) - u₀| ≤ Real.sqrt (α r)) ∧
                                  (T (w i) ≠ 0 → |V' i (G x) - b| ≤ α r)) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    ∀ (law : Measure A) (C L : ℝ),
                      nativeSpatialLaw.{0, uChart, uResolution} ρE law C L →
                      ∃ α : ℝ → ℝ, Tendsto α (𝓝[>] 0) (𝓝 0) ∧
                        Tendsto (fun r => α r * (-Real.log r)) (𝓝[>] 0) (𝓝 0) ∧
                        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧ ∀ z : X,
                          let W := fun x => ∑ i,
                            w i x * ∫ b, u z i (e (χ' i x) + r • b) ∂law
                          let Z := {a | q a = y}
                          ∀ (σ' : Measure Z) (D' T' : (Y → ℝ) → Z → ℝ) (J' : ℝ) (R : Z → ℝ),
                            (∀ᵐ x ∂σ', ∃ k m : ℕ, let F' := EuclideanSpace ℂ (Fin k)
                              ∃ (G' : F' → Y) (p' : F') (v' : Fin m → F'),
                                ContMDiffAt 𝓘(ℂ, F') 𝓘(ℂ, E) 2 G' p' ∧ G' p' = x.val ∧
                                ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
                                  D' f x = (∑ i, ((fderiv ℝ (f ∘ G') p' (v' i)) ^ 2 +
                                    (fderiv ℝ (f ∘ G') p' (Complex.I • v' i)) ^ 2)) ∧
                                  T' f x = ∑ i, nativeDiscLevi (f ∘ G') p' (v' i)) →
                            (∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
                              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g →
                              Integrable (fun x => f x.val * T' g x) σ' ∧
                              Integrable (fun x => g x.val * T' f x) σ' ∧
                              (∫ x, f x.val * T' g x ∂σ') = ∫ x, g x.val * T' f x ∂σ') →
                            Integrable R σ' →
                            (∀ᵐ x ∂σ', (∑ i, Real.sqrt (D' (w i) x)) ^ 2 +
                              ∑ i, |T' (w i) x| ≤ J' * R x) →
                            nativePartitionGreen σ' (D' W) (α r) (J' * ∫ x, R x ∂σ')) ∧
                  (∃ J' : ℝ, 0 < J' ∧ ∀ y, IsPreconnected {a | q a = y} →
                    ∀ (law : Measure A) (C L : ℝ),
                      nativeSpatialLaw.{0, uChart, uResolution} ρE law C L →
                      ∃ α : ℝ → ℝ, Tendsto α (𝓝[>] 0) (𝓝 0) ∧
                        Tendsto (fun r => α r * (-Real.log r)) (𝓝[>] 0) (𝓝 0) ∧
                        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧ ∀ z : X,
                          let W := fun x => ∑ i,
                            w i x * ∫ b, u z i (e (χ' i x) + r • b) ∂law
                          let Z := {a | q a = y}
                          ∀ (σ' : Measure Z) (D' T' : (Y → ℝ) → Z → ℝ) (R : Z → ℝ),
                            (∀ᵐ x ∂σ', ∃ k m : ℕ, let F' := EuclideanSpace ℂ (Fin k)
                              ∃ (G' : F' → Y) (p' : F') (v' : Fin m → F'),
                                ContMDiffAt 𝓘(ℂ, F') 𝓘(ℂ, E) 2 G' p' ∧ G' p' = x.val ∧
                                R x = (∑ i, pullbackMetricCoefficients h G' p' (v' i) (v' i)) ∧
                                ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
                                  D' f x = (∑ i, ((fderiv ℝ (f ∘ G') p' (v' i)) ^ 2 +
                                    (fderiv ℝ (f ∘ G') p' (Complex.I • v' i)) ^ 2)) ∧
                                  T' f x = ∑ i, nativeDiscLevi (f ∘ G') p' (v' i)) →
                            (∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
                              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g →
                              Integrable (fun x => f x.val * T' g x) σ' ∧
                              Integrable (fun x => g x.val * T' f x) σ' ∧
                              (∫ x, f x.val * T' g x ∂σ') = ∫ x, g x.val * T' f x ∂σ') →
                            Integrable R σ' →
                            nativePartitionGreen σ' (D' W) (α r) (J' * ∫ x, R x ∂σ') ∧
                            (Integrable (D' W) σ' →
                              (∫ x, D' W x ∂σ') ≤ 2 * α r * (J' * ∫ x, R x ∂σ'))) ∧
                  (∃ J' : ℝ, 0 < J' ∧ ∀ y, IsPreconnected {a | q a = y} →
                    ∀ (law : Measure A) (C L : ℝ),
                      nativeSpatialLaw.{0, uChart, uResolution} ρE law C L →
                      ∃ α : ℝ → ℝ, Tendsto α (𝓝[>] 0) (𝓝 0) ∧
                        Tendsto (fun r => α r * (-Real.log r)) (𝓝[>] 0) (𝓝 0) ∧
                        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧ ∀ z : X,
                          let W := fun x => ∑ i,
                            w i x * ∫ b, u z i (e (χ' i x) + r • b) ∂law
                          let Z := {a | q a = y}
                          ∀ (σ' : Measure Z) (T' : (Y → ℝ) → Z → ℝ) (R : Z → ℝ),
                            nativeDiscSymmetricTrace h σ' Subtype.val T' R →
                            ∀ ℓ : Y → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ℓ →
                              (∫ x, T' ℓ x ∂σ') = 0 ∧
                              ∃ p' u' q' : Z → ℝ,
                                Integrable p' σ' ∧ Integrable u' σ' ∧ Integrable q' σ' ∧
                                (∀ᵐ x ∂σ', 0 ≤ p' x ∧ 0 ≤ q' x ∧
                                  ∀ t : ℝ, 0 ≤ p' x * (t * t) + 2 * u' x * t + q' x) ∧
                                nativePartitionGreen σ' p' (α r) (J' * ∫ x, R x ∂σ') ∧
                                (∫ x, ℓ x.val * T' ℓ x ∂σ') = -(∫ x, q' x ∂σ') ∧
                                ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
                                  (∫ x, ψ (W x.val) * T' ℓ x ∂σ') =
                                    -(∫ x, deriv ψ (W x.val) * u' x ∂σ')) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    nativeDiscFiberTests h (Subtype.val : {a | q a = y} → Y) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    nativeDiscFiberPieces h (Subtype.val : {a | q a = y} → Y) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (d n' : ℕ) (c' D' L' m' A' C' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧ 0 < m' ∧ 0 ≤ A' ∧
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            ∃ (ℓ : Y → ℝ) (k' : Z → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ℓ ∧
                              (∀ x : Z, |ℓ x.val| ≤ A' * (1 - Real.log t)) ∧
                              nativeDiscMixedPowers h σ' Subtype.val ℓ n' C' k' ∧
                              (∀ᵐ x ∂σ', 0 ≤ k' x) ∧
                              (∀ᵐ x ∂σ'.restrict (Metric.ball a t), m' ≤ t ^ d * k' x)) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' m' A' C' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧ 0 < m' ∧ 0 ≤ A' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            ∃ (ℓ : Y → ℝ) (a' b' : Z → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ℓ ∧
                              (∀ x : Z, |ℓ x.val| ≤ A' * (1 - Real.log t)) ∧
                              nativeDiscDiagonalTrace h σ' Subtype.val ℓ n' C' a' b' ∧
                              (∀ᵐ x ∂σ'.restrict (Metric.ball a t),
                                m' ≤ t ^ 2 * a' x ∧ m' ≤ t ^ 2 * b' x)) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' B' C' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧ 0 ≤ B' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            ∃ (ξ' : Y → ℝ) (P' : Z → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ξ' ∧
                              (∀ x, ξ' x ∈ Icc (0 : ℝ) 1) ∧
                              nativeDiscHeightTrace h σ' Subtype.val ξ' n' C' t P' ∧
                              (∀ᵐ x ∂σ'.restrict (Metric.ball a t),
                                1 - ξ' x.val ≤ B' * t ^ 2)) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    ∀ (k' : ℕ) (V' : Y → EuclideanSpace ℂ (Fin k')), (∀ y, ‖V' y‖ = 1) →
                    (∀ y, ∃ Z : Y → EuclideanSpace ℂ (Fin k'),
                      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin k')) ∞ Z y ∧
                      (∀ᶠ x in 𝓝 y, ∃ r : ℂ, V' x = r • Z x)) →
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' C' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            ∃ P' : Z → ℝ,
                              nativeDiscRayTrace h σ' Subtype.val V' a.val n' C' t P') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    ∀ (k' : ℕ) (V' : Y → EuclideanSpace ℂ (Fin k')), (∀ y, ‖V' y‖ = 1) →
                    (∀ y, ∃ Z : Y → EuclideanSpace ℂ (Fin k'),
                      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin k')) ∞ Z y ∧
                      (∀ᶠ x in 𝓝 y, ∃ r : ℂ, V' x = r • Z x)) →
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' C' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscImmersionTrace h σ' Subtype.val V' a.val n' C' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    ∀ (k' : ℕ) (V' : Y → EuclideanSpace ℂ (Fin k')), (∀ y, ‖V' y‖ = 1) →
                    (∀ y, let e := chartAt E y
                      let A := EuclideanSpace ℂ (Fin k')
                      ∃ (W : E → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (e y) ∧
                        Function.Injective (fderiv ℂ W (e y)) ∧
                        (∀ᶠ x in 𝓝 y, L (W (e x)) = 1 ∧ ∃ r : ℂ, V' x = r • W (e x))) →
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscProjectiveTrace h σ' Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscProjectiveTrace h σ' Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscPureTrace h σ' Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscBoundaryTrace h σ' Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscLeviCutTrace h σ' Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscCompactTrace h σ' Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscSectionTrace h σ' Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscPieceTrace h σ' (S' i) Subtype.val V' a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscGreenFormTrace h σ' (S' i) Subtype.val V'
                              a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscCofactorTrace h σ' (S' i) Subtype.val V'
                              a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscAmbientTrace (F := E) σ' (S' i) Subtype.val V'
                              a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            (∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') ∧
                            nativeDiscQuadraticTrace (F := E) σ' (S' i) Subtype.val V'
                              a.val n' t) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ (σ' : Measure Z) (n' : ℕ) (c' D' L' : ℝ),
                          IsFiniteMeasure σ' ∧ 0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                          nativeDiscReferenceTrace (F := E) σ' (S' i) Subtype.val V' n' ∧
                          let d := 2 * (n' + 1)
                          ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                            ∀ᶠ y' in 𝓝[S' i] a,
                              nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                d c' D' (L' / t ^ d) (fun _ => 1) y') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          let d := 2 * (n' + 1)
                          let test := fun σ' : Measure Z => ∃ c' D' L' : ℝ,
                            0 < c' ∧ 0 < D' ∧ 0 < L' ∧
                            ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ closure (S' i),
                              ∀ᶠ y' in 𝓝[S' i] a,
                                nativeLogarithmicTest (σ'.restrict (Metric.ball a t))
                                  d c' D' (L' / t ^ d) (fun _ => 1) y'
                          nativeDiscFubiniPiece (F := E) test (S' i) Subtype.val V' n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          let d := 2 * (n' + 1)
                          let test := fun σ' : Measure Z =>
                            nativeDiscShellTest h σ' Subtype.val (S' i) d
                          nativeDiscFubiniPiece (F := E) test (S' i) Subtype.val V' n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          let test := fun σ' : Measure Z =>
                            nativeDiscAnnulusTest h σ' Subtype.val (S' i) n'
                          nativeDiscFubiniPiece (F := E) test (S' i) Subtype.val V' n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    nativeDiscRadialCutoff h V' →
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          let test := fun σ' : Measure Z => ∃ c' : ℝ, 0 < c' ∧
                            ∀ y' ∈ S' i, ∀ᶠ r in 𝓝[>] (0 : ℝ),
                              c' * r ^ (2 * (n' + 1)) ≤ σ'.real (Metric.ball y' r)
                          nativeDiscFubiniPiece (F := E) test (S' i) Subtype.val V' n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          let test := fun σ' : Measure Z => ∃ c' : ℝ, 0 < c' ∧
                            ∀ y' ∈ S' i, ∀ᶠ r in 𝓝[>] (0 : ℝ),
                              c' * r ^ (2 * (n' + 1)) ≤ σ'.real (Metric.ball y' r)
                          nativeDiscFubiniPiece (F := E) test (S' i) Subtype.val V' n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          nativeDiscFinitePiece (F := E) (S' i) Subtype.val V' n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          nativeDiscSheetPiece (F := E) (S' i) Subtype.val V' n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  (∀ y, IsPreconnected {a | q a = y} →
                    let V' := resUnit
                    let Z := {a | q a = y}
                    (∃ (l : ℕ) (S' : Fin l → Set Z), (∀ a, ∃ i, a ∈ closure (S' i)) ∧
                      ∀ i, (∃ x, S' i = {x}) ∨
                        ∃ n' : ℕ,
                          nativeDiscPartitionPiece (F := E) (S' i) Subtype.val V' c U n') →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
                  ∀ y, IsPreconnected {a | q a = y} →
                    (∀ (law : Measure A) (C L : ℝ),
                      nativeSpatialLaw.{0, uChart, uResolution} ρE law C L →
                      ∀ z : X, nativeFiberGreen (fun r (x : {a | q a = y}) =>
                        ∑ i, w i x * ∫ b, u z i (e (χ' i x) + r • b) ∂law)) →
                    nativeMetricAtlas hT j (μ₀.comap j) {a | q a = y}) ∧
              ∃ hX : CompactSpace X, let : CompactSpace X := hX
              ∃ mark : X → γ → γ → ℂ, LipschitzWith L.toNNReal mark ∧
              (∀ x : W, mark (ι x) = F x.val.val) ∧ Set.range mark = Set.range F ∧
              ((let : ConnectedSpace Y := hcon
               let : LocallyCompactSpace Y :=
                 Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
               let : PseudoMetricSpace Y := h.toPseudoMetricSpace
               let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
               let j := fun x : W => x.val.val
               let ρ := (riemannianVolumeMeasure 𝓘(ℝ, E) Y h).comap j
               (∀ y, IsPreconnected {b | q b = y}) ∧
               (∀ y, nativeMetricAtlas hT j ρ {b | q b = y})) →
              ∃ e : X ≃ₜ N, (∀ x : W, e (ι x) = q x.val.val) ∧
              ∀ a ∈ Ioo 0 T, ∃ (K : ℝ) (k : ∀ r, X → Lp ℝ 2 (m r)), 0 < K ∧
                let H := fun s (f : Ω →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (m s) (k s z)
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
                    ((nativeRowMeasure (m s) (k s z)).map (fun x : Ω => (x : C)))) ∧
                let δ := fun (s : ℝ) (z w : X) =>
                  let : LocallyCompactSpace Ω :=
                    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                  let : PseudoMetricSpace Ω := (g s).toPseudoMetricSpace
                  let C := UniformSpace.Completion Ω
                  letI : MeasurableSpace C := borel C
                  let μ := fun y => (nativeRowMeasure (m s) (k s y)).map (fun x : Ω => (x : C))
                  sSup {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
                    |(∫ x, f x ∂μ z) - ∫ x, f x ∂μ w| = r}
                let D := fun y z => dist (e.symm y) (e.symm z)
                let d := fun t y z => δ t (e.symm y) (e.symm z)
                TendstoUniformly (fun t (p : N × N) => d t p.1 p.2)
                  (fun p => D p.1 p.2) (𝓝[<] T) ∧
                ∀ Δ : N → N → ℝ,
                  (∀ y z, Tendsto (fun t => d t y z) (𝓝[<] T) (𝓝 (Δ y z))) → D = Δ)

/-- Use the actual unit lifts to pass from the partition to the measured sheets. -/
theorem native_disc_iso_marking_sheetlift : nativeDiscIsoMarkingSheetliftContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis X' _ π b' p' b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ resLift resUnit S R hq hconn hα hi' had' hiso hR hpa'
    s' _ _ _ N _ _ pts tar hm' q hcont I flow
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hsol, F, hF, hratio, hnorm, heq, H, hH, L', hL, hbound, hdense, φ, hφ, hlim', P₀, hp,
    V₀, hnV, hv₀, hd', hr', hfull, hrest, hwindow, hdom, hT, hψ, hk, hi, hlevi, hcurr, hinner,
    horders, htlim, hco, hcv, hterm⟩ :=
    native_disc_iso_marking_sheetmass 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis π b' hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
      s' pts tar hm' hcont
  refine ⟨hsol, F, hF, hratio, hnorm, heq, H, hH, L', hL, hbound, hdense, φ, hφ, hlim', P₀, hp,
    V₀, hnV, hv₀, hd', hr', hfull, hrest, hwindow, hdom, hT, hψ, hk, hi, hlevi, hcurr, hinner,
    horders, htlim, hco, hcv, ?_⟩
  intro hΩ' hV' hloc₁ hdist₁ X₀ ι G₀ m₀
  obtain ⟨hpatch, hfamily, hfinal⟩ := hterm
  refine ⟨hpatch, ?_, hfinal⟩
  intro hcy hly hpy hmy j'
  obtain ⟨e', l', p, s, w', χ', d, hρ, hsum, hdata, hsmooth, henergy, hrc, htr,
    hsm, hpair, hover, hglue, hjets, hint, hcost, hpolar, hchange, hunion,
    hpowers, hdiag, hheight, hrays, htan, hcmp, hemb, hpure, hbdy, hsq, hcuts, hsec,
    hpcg, hgf, hcf, hat, hqt, href, hfs, hsht, hann, hrad', hcollar, hfloor, hsheet,
    hatlas⟩ := hfamily
  refine ⟨e', l', p, s, w', χ', d, hρ, hsum, hdata, hsmooth, henergy, hrc, htr,
    hsm, hpair, hover, hglue, hjets, hint, hcost, hpolar, hchange, hunion,
    hpowers, hdiag, hheight, hrays, htan, hcmp, hemb, hpure, hbdy, hsq, hcuts, hsec,
    hpcg, hgf, hcf, hat, hqt, href, hfs, hsht, hann, hrad', hcollar, hfloor, hsheet, ?_, hatlas⟩
  have hrow (y : Y) := native_disc_regular_lifts ℬ j w hw (m ∘ (c y).symm)
    (fun z => ε ((c y).symm z)) (U y) (k y) (hu y).2.1 (hW y)
  have hoverlap (y x : Y) (hx : x ∈ (c y).source) (hx' : c y x ∈ U y) :
      ∃ r : ℂ, resLift x (c x x) = r • resLift y (c y x) := by
    have H := (hW x _ (hu x).2.2.2).1.self_of_nhds
    have H' : j (m ((c y).symm (c y x))) ∈ Proj.basicOpen ℬ (w (k x)) := by
      rw [(c y).left_inv hx]
      simpa only [Function.comp_apply, (c x).left_inv (hu x).1] using H
    have hc₀ := (hrow y).2.2 (c y x) hx' (k x)
    have hn₀ : resLift y (c y x) (k x) ≠ 0 := hc₀.1.mpr H'
    refine ⟨(resLift y (c y x) (k x))⁻¹, ?_⟩
    funext i
    let u' := fun z => nativeDiscPatchEval ℬ j m ε (w (k x))
      (Away.isLocalizationElem (hw (k x)) (hw i)) z
    have he₀ : u' ((c y).symm (c y x)) =
        nativeDiscProjValue ℬ j (m ((c y).symm (c y x))) (ε ((c y).symm (c y x)))
          (hw (k x)) H' (hw i) := by
      simp only [u', nativeDiscPatchEval, dite_eq_left H', nativeDiscProjValue]
    have hxy : u' ((c x).symm (c x x)) = u' ((c y).symm (c y x)) := by
      rw [(c x).left_inv (hu x).1, (c y).left_inv hx]
    change u' ((c x).symm (c x x)) =
      (resLift y (c y x) (k x))⁻¹ * resLift y (c y x) i
    rw [hxy, he₀]
    apply mul_left_cancel₀ hn₀
    rw [← mul_assoc, mul_inv_cancel₀ hn₀, one_mul]
    exact (hc₀.2 H' i).symm
  have hlift (y : Y) : ∃ Z : E → EuclideanSpace ℂ (Fin l), ∀ z ∈ U y,
      ContDiffAt ℂ 2 Z z ∧ 1 ≤ ‖Z z‖ ∧ ∃ r : ℂ, resUnit ((c y).symm z) = r • Z z := by
    let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
    refine ⟨e₀ ∘ resLift y, ?_⟩
    intro z hz
    have h₁ : 1 ≤ ‖e₀ (resLift y z)‖ := by
      have hle := PiLp.norm_apply_le (e₀ (resLift y z)) (k y)
      change ‖resLift y z (k y)‖ ≤ _ at hle
      have hcoord : resLift y z (k y) = 1 := (hrow y).2.1 z hz
      rwa [hcoord, norm_one] at hle
    refine ⟨(e₀.toContinuousLinearMap.contDiff.contDiffAt.comp z
      ((hrow y).1 z hz).contDiffAt), h₁, ?_⟩
    have ht := (hu y).2.2.1 hz
    let x := (c y).symm z
    have hx : c y x = z := (c y).right_inv ht
    obtain ⟨r, hr⟩ := hoverlap y x ((c y).map_target ht) (hx.symm ▸ hz)
    rw [hx] at hr
    refine ⟨(‖e₀ (resLift x (c x x))‖ : ℂ)⁻¹ * r, ?_⟩
    change (‖e₀ (resLift x (c x x))‖ : ℂ)⁻¹ • e₀ (resLift x (c x x)) = _
    change _ = _ • e₀ (resLift y z)
    rw [hr, map_smul, smul_smul]
  intro y hy V' Z' hpieces
  apply hsheet y hy
  obtain ⟨k', S', hcov, hpc⟩ := hpieces
  refine ⟨k', S', hcov, ?_⟩
  intro i'
  rcases hpc i' with hsing | ⟨n', hpiece⟩
  · exact Or.inl hsing
  exact Or.inr ⟨n', native_disc_marking_sheetlift resUnit c U (fun y => (hc y).1)
    hu hlift (S' i') Subtype.val n' _root_.Topology.IsEmbedding.subtypeVal hpiece⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_sheetlift))

end DifferentialGeometry.PDE.RicciFlow
end
