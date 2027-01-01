/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTarget
import OriginalDiscMarkingPointsSources

/-! # The proper dual limit on the target complex points -/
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

/-- Mark the terminal completion by the target complex points
and compare the proper dual distances on that very carrier. -/
def nativeDiscIsoMarkingTargetContract : Prop :=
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
      ∃ φ : Ω → ℝ, (∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x)) ∧
        Tendsto (fun t => (T - t) * ν t x) (𝓝[<] T) (𝓝 0)) ∧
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
          let ψ := φ ∘ (Subtype.val : W → Ω)
          ∃ (hT : SmoothRiemannianMetric 𝓘(ℝ, E) W) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ),
            CanonicalKahlerPotential.IsKahler hT ∧
            canonicalFundamentalForm hT =
              DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val B₁ +
                manifoldDdc J ψ hψ ∧
            nativeTerminalMetricLimit flow T W hT ∧
              PreconnectedSpace Ω ∧ PreconnectedSpace W ∧
              ∀ [PreconnectedSpace Ω] [PreconnectedSpace W],
              let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace W := hT.toPseudoMetricSpace
              let X := UniformSpace.Completion W
              let ι : W → X := fun x => x
              let G := Set.range ι
              let m := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) Ω (g r)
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

private lemma empty_target_atlas {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [ChartedSpace V W]
    [IsManifold 𝓘(ℝ, V) ∞ W] [RegularSpace W] [PreconnectedSpace W]
    {R : Type*} [MetricSpace R] [MeasurableSpace R] [BorelSpace R]
    (h : SmoothRiemannianMetric 𝓘(ℝ, V) W) (j : W → R) (ν : Measure W) :
    nativeMetricAtlas h j ν ∅ := by
  refine ⟨1, volume, ∅, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, inferInstance,
    MeasurableSet.empty, fun _ hx => hx.elim, fun _ hx => hx.elim, fun i => i.elim0, ?_⟩
  intro law C L hl z
  exact ⟨0, 1, 0, fun _ => 0, inferInstance, zero_lt_one, le_rfl, tendsto_const_nhds,
    Filter.Eventually.of_forall fun _ => ⟨le_rfl, fun a => a.property.elim⟩⟩

/-- Identify the completion with the actual target points before
evaluating the limiting family of proper dual distances there. -/
theorem native_disc_iso_marking_target : nativeDiscIsoMarkingTargetContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ _ p₀ i _ j _ bX _ hbX O hO hiO
    Y _ _ _ m ε _ δ _ r α Ω D₀ hm hD hΩ hcap hloc E _ _ _ _ _ _ hn _ h hh hr n hn'
    C₀ C₁ h₀ h₁ haxis X' _ π b' p' b hbase hproj B₀ B₁ T t₀ ht χ W₀ g f ν hend hW₀ hWpos W L hχ
    μ _ u K₀ hu₀ hlim hf hd hb hg κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i' c U a k P o P₁
    e Z₀ hc hu hZ hW Z D ψ ρ hpot hpa hξ S R hq hconn hα hi' had' hiso hR hpa'
    s' _ _ _ N _ _ pts tar hm' q hcont I flow
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hsol, F, hF, hratio, hnorm, L', hL, hbound, hdense, φ, hφ, P₀, hp, hform⟩ :=
    native_disc_iso_marking_characters 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hm hD hΩ hcap hloc hn h hh hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hend hW₀ hWpos hχ μ u K₀ hu₀ hlim hf hd hb hg
      𝒞 v' hv' π i' c U a k P o P₁ e Z₀ hc hu hZ hW hpot hpa hξ hq hconn hα hi' had' hiso hR hpa'
      (p' ≫ s') pts hm'
  obtain ⟨W', hnW, hw', hd', hr', hfull, hrest, hT, hψ, hk, hi, hmT, hpc, hpw, hterm⟩ := hform
  obtain ⟨V, hV, hvV⟩ := hiso
  obtain ⟨hs, heq, hpre⟩ := native_disc_iso_marking_points 𝒞 p₀ π O V hO hiO hV hvV
    i' v' hv' had' m ε b' hbase c o (fun y => (hu y).1)
    (fun y => hR y _ (hu y).2.2.2) F hratio hnorm s' pts tar hm'
  obtain ⟨H, hH, hmap⟩ :=
    native_disc_marking_target F q hF.continuous hcont hs heq
  refine ⟨hsol, F, hF, hratio, hnorm, heq, H, hH, L', hL, hbound, hdense, φ, hφ, P₀, hp,
    W', hnW, hw', hd', hr', hfull, hrest, hT, hψ, hk, hi, hmT, hpc, hpw, ?_⟩
  intro pc pw lo pm Z' ι G vol
  obtain ⟨hcmp, mark, hl, htr, hrange, hfinish⟩ := hterm
  let : CompactSpace (UniformSpace.Completion W') := hcmp
  refine ⟨hcmp, mark, hl, htr, hrange, ?_⟩
  intro hgeom
  let : ConnectedSpace Y := hconn
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
  obtain ⟨hcon, hatlas⟩ := hgeom
  obtain ⟨e', he', hrows⟩ := hfinish (by
    refine ⟨hpre hcon, ?_⟩
    intro z
    by_cases hz : z ∈ Set.range F
    · obtain ⟨x, rfl⟩ := hz
      simp only [heq]
      exact hatlas (q x)
    have hem : {y | F y = z} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hz ⟨y, hy⟩
    rw [hem]
    exact empty_target_atlas _ _ _)
  refine ⟨e'.trans H, ?_, ?_⟩
  · intro x
    exact (congrArg H (Subtype.ext ((he' (ι x)).trans (htr x)))).trans (hH x.val.val)
  intro a' ha'
  obtain ⟨K, k', hK, hrow, hprob, hlim', _⟩ := hrows a' ha'
  refine ⟨K, k', hK, hrow, hprob, ?_⟩
  intro δ'
  exact hmap e' δ' T hlim'

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_target))

end DifferentialGeometry.PDE.RicciFlow
end
