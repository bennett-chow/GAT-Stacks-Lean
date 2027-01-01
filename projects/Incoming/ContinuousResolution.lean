/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private adaptation using Peng Lu’s scalar comparison in the original affine gauge.
import TraceUse11
import LagDescent
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndLocus
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Continuous descent with the specified affine representatives

Read the unshifted scalar solution and density identity from the
marking argument. The background forms here are the restrictions of
the actual endpoint forms. No choice of a representative modulo
pluriharmonic functions is made after reading the scalar solution.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.FixedDescent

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

private theorem exact_class {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] (Ω : TopologicalSpace.Opens Y)
    {A B : Form E Ω 2} (he : A = B) : nativeDiscPointEquivalent Ω A B := by
  let z : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯ := ⟨fun _ => 0, contMDiff_const⟩
  have hz : nativeDiscPointShift Ω z = 0 :=
    manifoldDdc_const J 0 (z.contMDiff.comp contMDiff_subtype_val)
  exact ⟨z, by rw [hz, add_zero, he]⟩

set_option maxHeartbeats 3300000 in
-- Recover the crossing functions and logarithmic slope in the same resolution charts.
/-- Exact endpoints let us keep the given potential and recover its
density from any one proper time. The same density works for every
proper time and on every smaller regular comparison open. -/
theorem _root_.MMPCheck.continuous_resolution_descent :
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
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
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ)
        (_e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ 0 < Z₀ p) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, (p₀ ≫ i) (m ((c p).symm z)) ∈ Proj.basicOpen 𝒜 (v (a p))) →
      (∀ p, ∀ z ∈ U p, j (m ((c p).symm z)) ∈ Proj.basicOpen ℬ (w (k p))) →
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
      (∀ p, ∀ z ∈ U p,
        (p₀ ≫ π ≫ i') (m ((c p).symm z)) ∈ Proj.basicOpen 𝒞 (v' (o p)) ∧
        ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (P₁ p) (ρ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P₁ p) (ρ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) →
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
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
      (∀ hn : Nonempty Ω, let S := fun p => (c p).subtypeRestr hn
       ∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
        (∀ w, nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (P₁ p ∘ ρ p) z w = B₁ x ![d w, J x (d w)])) →
      ∀ (_hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      nativeDiscPointConnectedMap q →
      let W := fun x => Real.exp (-(ν₀ t₀ x / 2)) *
        riemannianVolumeDensity (h.restrictOpen Ω) (g t₀) x
      (∀ t ∈ Ioo 0 T, ∀ x : Ω, Real.exp (-(ν₀ t x / 2)) *
        riemannianVolumeDensity (h.restrictOpen Ω) (g t) x = W x) ∧
      nativeDiscPointAffine h Ω T B₀ χ₀ W g f₀ ν₀ ∧
      (∃ (r : Y → δ → ℝ) (R : Y → ℝ),
        (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => r y i)) ∧
        (∀ y i, 0 ≤ r y i ∧ r y i ≤ Real.exp (-2) ∧ (0 < r y i ↔ m y ∈ D₀ i)) ∧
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
      ∃ Ψ : N → ℝ, Continuous Ψ ∧ (∃ K : ℝ, ∀ z, |Ψ z| ≤ K) ∧
      (∀ p, ∀ (G : ℂ → E) (R' : ℝ), 1 < R' →
        (∀ z ∈ Metric.ball (0 : ℂ) R', ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
        let V := fun z => Ψ (q ((c p).symm (G z))) + P₁ p (ρ p (G z))
        V 0 ≤ Real.circleAverage V 0 1) ∧
      Tendsto (fun t => ∫ y, |F t y - Ψ (q y)| ∂μ₀) (𝓝[<] T) (𝓝 0) ∧
      (∀ x, 0 < W x) ∧ Continuous W ∧
      IsFiniteMeasure (adaptedVolume (h.restrictOpen Ω) W) ∧
      ∃ M₀ c₀ R₀ : ℝ, 0 < c₀ ∧ 0 < R₀ ∧
        (∀ x : Ω, Tendsto (fun t => f₀ t x) (𝓝[<] T) (𝓝 (Ψ (q x))) ∧ |Ψ (q x)| ≤ M₀) ∧
        ∀ D : TopologicalSpace.Opens Ω,
        (∀ x ∈ D, ∃ G : X'.Opens, π (p₀ (m x.val)) ∈ G ∧ IsIso (π ∣_ G)) →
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
              (𝓝 (k₀.inner x v w)) := by
  intro σ A _ _ _ 𝒜 _ τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' C₀ C₁ h₀ h₁ hnorm
    B₀ B₁ κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c U a k P o P₁
    e Z₀ hc hu hX hY hW Z D ψ ρ hpot hpa resLift hrank resUnit
  obtain ⟨h, hh, huni, step⟩ := native_disc_iso_marking_pointdet 𝒜 ℬ v hv w hw had hbw
    p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀ h₁ hnorm
    𝒞 v' hv' i'₀ c U a k P o P₁ e Z₀ hc hu hX hY hW hpot hpa hrank
  refine ⟨h, hh, huni, ?_⟩
  intro T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ _ u K₀ hu₀ hlim hf hd hb hg
    hq hconn hα hi' had' hiso hpa' N _ _ tar q hconnq W
  have H := step T t₀ ht χ₀ A₀ g f₀ ν₀ (exact_class Ω hA) (exact_class Ω hend) hdet
    μ u K₀ hu₀ hlim hf hd hb hg hq hconn hα hi' had' hiso hpa' tar hconnq.1
  have := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  obtain ⟨hcan, hmass, hsol, _, _, _, _, _, _, _, _, _, _, _, H⟩ := H
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hX', hV, hpar, hpatch, hsec, _⟩ := H
  rw [hA] at hsol hend
  refine ⟨hmass, hsol, ?_⟩
  obtain ⟨hf₁, hd₁, hb₁, hg₁⟩ := hsol
  have := LocallyOfFiniteType.jacobsonSpace (p' ≫ s')
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hcl : ∀ t : M, IsClosed {t} → t ∈ Set.range m := by
    intro t ht'
    obtain ⟨y, he⟩ := (pts.trans (pointEquivClosedPoint (p' ≫ s'))).surjective ⟨t, ht'⟩
    exact ⟨y, congrArg Subtype.val he⟩
  have hpr : ∃ z : δ → M,
      ∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ := by
    obtain ⟨_, z, _, _, _, -, -, hz, -⟩ := hcan
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hpr
  obtain ⟨hn, ⟨O, hO, hiO⟩, hΩ, _⟩ :=
    native_disc_marking_pointdomain p₀ m hsec.1.1 hcl D₀ z hz hD
  obtain ⟨r, hr, hb', hcurv⟩ :=
    native_disc_marking_pointradii h m ε (n + 2) D₀ α Ω W χ₀ p₀ hD hcl hsec hcan
  have hcap (y : Y) (i : δ) : r y i ≤ 1 :=
    (hb' y i).2.1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨hframe, hχ⟩ := native_disc_marking_pointcurvature h m ε (n + 2) D₀ r α Ω W p₀ O χ₀
    hO hiO hnorm hD hΩ hsec hcurv
  have hframe := native_disc_marking_pointvolume h m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointunits m ε (n + 2) D₀ r α Ω W p₀ hsec hframe
  have hframe := native_disc_marking_pointparameters m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointshrink m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointdivisor m ε (n + 2) D₀ r α Ω W p₀ O hO hiO hframe
  have hframe := native_disc_marking_pointcartier m ε (n + 2) D₀ r α Ω W p₀ hnorm hD hframe
  have hframe := native_disc_marking_pointrational m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointvaluation m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointframe m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointorder m ε (n + 2) D₀ r α Ω W
    (fun y hy => (hD (m y)).mpr ((hΩ y).mp hy)) hframe
  have hbase (y : Y) :=
    (native_disc_marking_pointevaluation p' s' (pts y).val (pts y).property).2.1
  obtain ⟨hlocal, hprime, hloc⟩ := native_disc_marking_pointstalk
    m ε (n + 2) D₀ r α Ω W hn' hsec
    (fun p => hpar _ (IsManifold.chart_mem_maximalAtlas p) _
      ((chartAt E p).map_source (mem_chart_source E p)))
    (fun a => ⟨p'.appTop (b' a), fun y => hbase y a⟩) hframe
  obtain ⟨_, haxis⟩ := native_disc_marking_pointaxes (E := E) r n hn' hlocal
  have hframes := native_disc_marking_pointprime m ε r α Ω W hsec hprime
  obtain ⟨hunit, hopen, _⟩ := native_disc_divisor_locus 𝒜 v hv had p₀ i m ε r Ω D₀
    hsec.1.1 hD hΩ hcap hloc
  have hp (x : Ω) (l) : 0 < r x l := by
    exact lt_of_le_of_ne (hunit x l).1
      ((Finset.prod_ne_zero_iff (f := r x)).mp ((hopen x).mp x.property).ne' l
        (Finset.mem_univ l)).symm
  obtain ⟨hdense, _⟩ := native_disc_crossing_connected (E := E) r Ω hopen
    (fun l => (hr l).continuous) n (by
      intro y
      obtain ⟨ψ, hp, hz, _, _, I, j, _, ha⟩ := haxis y
      exact ⟨ψ, hp, hz, I, j, ha⟩)
  obtain ⟨W₀, hs, hpos, he, _⟩ := native_disc_marking_pointdensity
    (F := E) r α Ω W hdense hp hframes
  refine ⟨⟨r, W₀, hr, hb', hs, hpos, he, haxis⟩, ?_⟩
  have heq : W = fun x : Ω => W₀ x * ∏ i, r x i ^ (α i) := funext he
  change ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = B₀ + t • χ₀ + manifoldDdc J (f₀ t) (f₀ t).contMDiff ∧
    ∀ x : Ω, ν₀ t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x / W x)
    at hg₁
  rw [heq] at hχ hg₁
  let S := fun p => (c p).subtypeRestr hn
  let R := fun p z =>
    let x := (c p).symm z
    let H := pullbackMetricCoefficients h (c p).symm z
    let D' := Matrix.of (fun i j => H (e p i) (e p j))
    Z₀ p * Real.sqrt D'.det * (W₀ x * ∏ i, r x i ^ (α i))
  let W₁ := fun x : Ω => W₀ x * ∏ i, r x i ^ (α i)
  have hp' (x : Ω) : 0 < W₁ x :=
    mul_pos (hpos _) (Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (hp x l) _)
  have hall (p) (z) (hz : z ∈ (S p).target) :
      let x := (S p).symm z
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
      let L' := fun y => 2 * Real.log (R p y)
      ContDiffAt ℝ 2 L' z ∧ ∀ w, χ₀ x ![d w, J x (d w)] = nativeDiscLevi L' z w := by
    intro x d L'
    obtain ⟨hs, _, hframe, _⟩ := native_disc_restricted_frames h Ω hn (c p) (hc p).1
    obtain ⟨hs', he⟩ := native_disc_marking_pointgauge (h.restrictOpen Ω) (g t₀)
      W₁ (ν₀ t₀) χ₀ hp' (hg₁ t₀ ht).2.2 hχ (S p) hs (e p) (Z₀ p) (hc p).2 z hz
    have ha : L' =ᶠ[𝓝 z] nativeDiscPointLog (h.restrictOpen Ω) W₁ (S p) (e p) (Z₀ p) := by
      filter_upwards [(S p).open_target.mem_nhds hz] with y hy
      have hfr : pullbackMetricCoefficients (h.restrictOpen Ω) (S p).symm y =
          pullbackMetricCoefficients h (c p).symm y := hframe hy
      have hv : ((S p).symm y).val = (c p).symm y := (c p).subtypeRestr_symm_apply hn hy
      simp only [nativeDiscPointLog, L', R, W₁, hfr, hv]
    refine ⟨hs'.congr_of_eventuallyEq ha, fun v => (he v).trans ?_⟩
    unfold nativeDiscLevi
    rw [(ha.fderiv (𝕜 := ℝ)).fderiv_eq]
  have hproj (l : β) := hV _ ((Proj.isAffineOpen_basicOpen 𝒜 (v l) (hv l)
    Nat.one_pos).preimage i)
  have H := lag_descent 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
    hsec.1 hD hΩ hcap hloc hn h hh.1 hr n hn' C₀ C₁ h₀ h₁ haxis π b' hbase hproj
    T t₀ ht χ₀ W₀ g f₀ ν₀ hend hs.continuous hpos hχ μ u K₀ hu₀ hlim hf₁ hd₁ hb₁ hg₁
    𝒞 v' hv' i'₀ c U a k P o P₁ e Z₀ hc hu (fun p z hz => (hpatch p z hz).1.1)
    (fun p z hz => (hpatch p z hz).2.1.1) hpot hpa
    (fun p z hz => hpar (c p) (hc p).1 z ((hu p).2.2.1 hz))
    (fun p z hz => ⟨(hall p z hz.2).1, (hq hn p z hz).1, (hq hn p z hz).2,
      (hall p z hz.2).2⟩) hconn hα hi' had' hiso
    (fun p z hz => (hpatch p z hz).2.2.1) hpa' s' pts tar (fun _ => rfl) hconnq
  rw [heq]
  obtain ⟨Ψ, cont, bounded, circ, integ, hw, cw, hfm, K, c₀, R₀, h₀', h₁', hlim', hreg⟩ := H
  refine ⟨Ψ, cont, bounded, circ, integ, hw, cw, hfm, K, c₀, R₀, h₀', h₁', hlim', ?_⟩
  intro D' hD'
  apply hreg D'
  intro x hx
  right
  let y := x.val
  have hz := (hu y).2.2.2
  obtain ⟨O', hO', d, u₁, F', hF', hξ'⟩ := hpar (c y) (hc y).1 _ ((hu y).2.2.1 hz)
  have hnear := hsec.1.1.continuousAt.comp ((c y).continuousAt_symm ((hu y).2.2.1 hz))
  obtain ⟨G, -, char, loc⟩ := native_disc_end_locus p₀ π hiso
  have hi'' : ∃ V : X'.Opens, (p₀ ≫ π) ((m ∘ (c y).symm) (c y y)) ∈ V ∧
      IsIso ((p₀ ≫ π) ∣_ V) := by
    rw [Function.comp_apply, (c y).left_inv (hu y).1]
    exact loc (p₀ (m y)) ((char _).mpr (hD' x hx)) ((hΩ y).mp x.property)
  have hlift := native_disc_source_inverse 𝒞 (p₀ ≫ π) i'₀ v' hv' had'
    (m ∘ (c y).symm) (fun z => ε ((c y).symm z)) (c y y) (o y) hnear hi''
  rw [Category.assoc] at hlift
  exact (hlift (hpatch y _ hz).2.2.1 O' hO' d u₁ F' hF' hξ').2

end DifferentialGeometry.PDE.RicciFlow.FixedDescent
end
