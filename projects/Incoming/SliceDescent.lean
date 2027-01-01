/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private adaptation using Peng Lu’s scalar comparison in the original affine gauge.
import ResolutionDescent

/-! # Scalar descent on the actual projective charts

Intersect the two chart neighborhoods with the regular patch.
Allow the circle test to use this smaller neighborhood and keep
the endpoint forms on their entire original domain.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.FixedSlice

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

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution

open MMPCheck

/-- The density, scalar equation, crossing data and descended trace
share the same reference metric and the same physical-time family.
The regularity assertion ranges over all opens in the indicated locus. -/
def _root_.MMPCheck.ResolvedTerminal
    {E Y N δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N] [Fintype δ]
    (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (n : ℕ) (α : δ → ℝ) (mem : Y → δ → Prop) (regular : Ω → Prop)
    (q : Y → N) (c : Y → OpenPartialHomeomorph Y E) (H₁ : Y → E → ℝ)
    (B₀ B₁ χ₀ : Form E Ω 2) (T : ℝ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
    (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯) (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    (W : Ω → ℝ) (Ψ : N → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x : Ω, Real.exp (-(ν₀ t x / 2)) *
    riemannianVolumeDensity (h.restrictOpen Ω) (g t) x = W x) ∧
  nativeDiscPointAffine h Ω T B₀ χ₀ W g f₀ ν₀ ∧
  (∃ (r : Y → δ → ℝ) (R : Y → ℝ),
    (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y i)) ∧
    (∀ y i, 0 ≤ r y i ∧ r y i ≤ Real.exp (-2) ∧ (0 < r y i ↔ mem y i)) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ R ∧ (∀ y, 0 < R y) ∧
    (∀ x : Ω, W x = R x * ∏ i, r x i ^ (α i)) ∧
    ∀ y, ∃ b : OpenPartialHomeomorph Y (Model (n + 2)), y ∈ b.source ∧ b y = 0 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ b b.source ∧
      ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ b.symm b.target ∧
      ∃ (I : Finset δ) (k : δ → Fin (n + 2)),
        Set.InjOn k (I : Set δ) ∧ nativeDiscAxisGerms r y b I k) ∧
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let μ₀ := riemannianVolumeMeasure 𝓘(ℝ, E) Y h
  let F := fun t => Function.extend (Subtype.val : Ω → Y) ⇑(f₀ t) (0 : Y → ℝ)
  UpperSemicontinuous Ψ ∧ (∃ K : ℝ, ∀ z, |Ψ z| ≤ K) ∧
  (∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
  ∀ p, ∀ (G : ℂ → E) (R' : ℝ), 1 < R' →
    (∀ z ∈ Metric.ball (0 : ℂ) R', ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
    let V := fun z => Ψ (q ((c p).symm (G z))) + H₁ p (G z)
    V 0 ≤ Real.circleAverage V 0 1) ∧
  Tendsto (fun t => ∫ y, |F t y - Ψ (q y)| ∂μ₀) (𝓝[<] T) (𝓝 0) ∧
  (∀ x, 0 < W x) ∧ Continuous W ∧
  IsFiniteMeasure (adaptedVolume (h.restrictOpen Ω) W) ∧
  ∃ M₀ c₀ R₀ : ℝ, 0 < c₀ ∧ 0 < R₀ ∧
    (∀ x : Ω, Tendsto (fun t => f₀ t x) (𝓝[<] T) (𝓝 (Ψ (q x))) ∧ |Ψ (q x)| ≤ M₀) ∧
    ∀ D : TopologicalSpace.Opens Ω,
    (∀ x ∈ D, regular x) →
    let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) D.isOpen)
    let h₀ := (h.restrictOpen Ω).restrictOpen D
    let m₀ := fun x : D => W x
    let ψ₀ := fun x : D => Ψ (q x.val)
    let β₀ := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val B₁
    let χD := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val χ₀
    ∃ k₀ : SmoothRiemannianMetric 𝓘(ℝ, E) D,
      TerminalData h₀ k₀ m₀ ψ₀ β₀ χD T c₀ R₀ ∧
      ∀ (x : D) (v w : TangentSpace 𝓘(ℝ, E) x),
        Tendsto (fun t => ((g t).restrictOpen D).inner x v w) (𝓝[<] T)
          (𝓝 (k₀.inner x v w))

/-- Pass from the two projective germs to simultaneous local comparisons. -/
theorem _root_.MMPCheck.slice_descent :
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
    ∀ {Y : Type uResolution} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y],
      ∀ {X' : Scheme.{0}} [IsIntegral X'] (π : X ⟶ X')
        (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s'] [LocallyOfFiniteType s']
        [LocallyOfFiniteType (π ≫ s')],
      let b' := nativeDiscPointScalars s'
      let p' := p₀ ≫ π
      ∀ [IsProper (p' ≫ s')],
      letI := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
      let _b := π.appTop.hom.comp b'
      ∀ (pts : Y ≃ {f : Spec (CommRingCat.of ℂ) ⟶ M // f ≫ p' ≫ s' = 𝟙 _}),
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y],
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (c p p) (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε a P →
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ →
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∀ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      ∀ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ → nativeDiscPointBackground c U H₁ C₁ →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) →
      ∀ (T t₀ : ℝ) (_ht : t₀ ∈ Ioo 0 T) (χ₀ : Form E Ω 2)
        (A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      A₀ = B₀ →
      A₀ + T • χ₀ = B₁ →
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f₀ t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f₀ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f₀ u x) (ν₀ t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f₀ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = A₀ + t • χ₀ + manifoldDdc J (f₀ t) (f₀ t).contMDiff) →
      ∀ (_hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      nativeDiscPointConnectedMap q →
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, CanonicalKahlerPotential.IsKahler h ∧
      let W := fun x => Real.exp (-(ν₀ t₀ x / 2)) *
        riemannianVolumeDensity (h.restrictOpen Ω) (g t₀) x
      ∃ Ψ : N → ℝ, ResolvedTerminal Ω n α (fun y i => m y ∈ D₀ i)
        (fun x => ∃ G : X'.Opens, π (p₀ (m x.val)) ∈ G ∧ IsIso (π ∣_ G))
        q c H₁ B₀ B₁ χ₀ T g f₀ ν₀ h W Ψ := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' hnorm κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c a k P o P₁
    hc₀ hW Z D ψ ρ hP hP₁ H₀ H₁ U hU C₀ C₁ h₀ h₁ B₀ B₁ resLift hrank
    T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ _ u K₀ hu₀ hlim hf hd hl hg
    hcy hα hi' had' hiso N _ _ tar q hcont
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hs : nativeDiscPointSections E m ε :=
    native_disc_marking_pointsections ℬ j w hw hbw E m ε fun p =>
      ⟨c p, k p, (hc₀ p).1, (hc₀ p).2, hW p⟩
  obtain ⟨V₀, ho₀, hv₀, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  obtain ⟨V₁, ho₁, hv₁, _⟩ :=
    native_disc_marking_pointambient 𝒞 (p₀ ≫ π ≫ i'₀) v' hv' m ε o P₁ c hs hc₀ hP₁
  choose V₂ hV₂ ho₂ hx₂ using fun p => mem_nhds_iff.mp (hW p).1
  let U' := fun p => V₀ p ∩ V₁ p ∩ V₂ p ∩ U p
  have hu' (p) : IsOpen (U' p) ∧ U' p ⊆ (c p).target ∧ c p p ∈ U' p :=
    ⟨(((ho₀ p).1.inter (ho₁ p).1).inter (ho₂ p)).inter (hU p).1,
      fun _ h => (hU p).2.1 h.2,
      ⟨⟨(ho₀ p).2.2, (ho₁ p).2.2⟩, hx₂ p⟩, (hU p).2.2⟩
  obtain ⟨h, hh, _, proper⟩ :=
    resolution_descent 𝒜 ℬ v hv w hw had hbw
      p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀.1 h₁.1 hnorm
      𝒞 v' hv' i'₀ c U' a k P o P₁ (fun _ => Module.finBasis ℝ E) (fun _ => 1)
      (fun p => ⟨(hc₀ p).1, one_pos⟩) (fun p => ⟨(hc₀ p).2, hu' p⟩)
      (fun p z h => (hv₀ p z h.1.1.1).1) (fun p _ h => hV₂ p h.1.2) hW
      (fun p z h => ⟨(hv₁ p z h.1.1.2).1, (hv₀ p z h.1.1.1).2.1.of_le (by simp),
        (hv₁ p z h.1.1.2).2.1.of_le (by simp), fun w => by
          by_cases hw : w = 0
          · simp [hw, nativeDiscLevi]
          exact ((hv₁ p z h.1.1.2).2.2.1 w hw).le⟩)
      (fun p => (hv₀ p _ (ho₀ p).2.2).2.2.1) hrank
  obtain ⟨htime, haff, hcross, Ψ, usc, bd, circ, rest⟩ :=
    proper T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ u K₀ hu₀ hlim hf hd hl hg
      (fun hn p z hz => ⟨h₀.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩, h₁.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩⟩)
      hcy hα hi' had' hiso (fun p => (hv₁ p _ (ho₁ p).2.2).2.2.1) tar hcont
  exact ⟨h, hh.1, Ψ, htime, haff, hcross, usc, bd, ⟨U', hu', circ⟩, rest⟩

end DifferentialGeometry.PDE.RicciFlow.FixedSlice
end
