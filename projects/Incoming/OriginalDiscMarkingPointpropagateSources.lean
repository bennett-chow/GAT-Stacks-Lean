/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropagate
import OriginalDiscMarkingPointmonotoneSources

/-! # Sharp heat propagation from the resolution scalar solution -/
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

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Sharp heat propagation from the resolution scalar solution. -/
def nativeDiscIsoMarkingPointpropagateContract : Prop :=
  nativeDiscIsoMarkingPointmonotoneContract.{uChart, uResolution, uChart, 0, 0, uResolution, 0} ∧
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
      let b := π.appTop.hom.comp b'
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
        (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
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
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (χ₀ : Form E Ω 2)
        (A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      nativeDiscPointEquivalent Ω A₀ B₀ →
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ →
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
      ∀ (hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      Continuous q →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      ∃ _ : PreconnectedSpace Ω, nativeDiscPointPropagation S T ∧
        ∀ {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V]
          [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]
          (A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I) (ι : Ω → V),
          IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι → DenseRange ι →
          (∀ t ∈ Ioo 0 T, nativeDiscPointIsometry (g t) (A.family.metric t) ι) →
          (∀ t ∈ Ioo 0 T, ∀ x y, riemannianEDistOf (g t) x y =
            riemannianEDistOf (A.family.metric t) (ι x) (ι y)) →
          nativeDiscPointPropagation A T

open private proper_clock from OriginalScalarPathsSources
open private same_heat from OriginalContinuousHeatTraceSources

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma propagate_heat {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (T : ℝ)
    (hS : IsSolutionOn S) (hg : nativeVarianceGeometry S 0 T)
    (hl : nativeUniformOpenLog S 0 T ⊤)
    (h : ∀ a ∈ Ioo 0 T, ∃ A K, nativeScalarSmoothing S a T A K) :
    nativeDiscPointPropagation S T := by
  classical
  intro s hs f hf v hv hv₀ t ht x y
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
  obtain ⟨A, K, hsm⟩ := h s hs
  have hsl (r) (hr : r ∈ Ico s T) := (proper_clock S hg (hs.1.trans_le hr.1) hr.2).2.2.2.2
  have hc := proper_clock S hg hs.1 hs.2
  have hs' : s ∈ Ico s T := ⟨le_rfl, hs.2⟩
  obtain ⟨P, hP⟩ := native_scalar_paths S hS s T A K hsl hsm
  obtain ⟨_, _, hlin⟩ := native_proper_heat_operators S s T P hS hsl
    (fun r hr g => (hP r hr g).1)
  choose! L he h1 hpos _ using hlin s hs'
  choose u hu he' hui using fun g => (hP s hs' g).2.2
  have hL : ∀ r ∈ Ioo s T, ∀ z, nativeHeatFunctional μ (A s r) (L r z) := by
    intro r hr z
    have hr' : r ∈ Ico s T := ⟨hr.1.le, hr.2⟩
    refine ⟨h1 r hr' z, fun g h' => ⟨hpos r hr' z g h', ?_⟩⟩
    rw [he r hr' z g]
    exact (hP s hs' g).2.1 h' r hr z
  have huL (g) (r) (hr : r ∈ Ioo s T) (z) : u g r z = L r z g :=
    (he' g r hr z).trans (he r ⟨hr.1.le, hr.2⟩ z g).symm
  have ho : nativeOpenLogSlab S ⊤ t (t - s) := by
    obtain ⟨F, C, hF, hcomp, hΔ⟩ := hl
    refine ⟨F, C, hF, hcomp, ?_⟩
    intro r hr
    rw [sub_sub_cancel]
    exact hΔ (s + r) ⟨by linarith only [hs.1, hr.1], by linarith only [ht.2, hr.2]⟩
  have hprop := native_proper_lipschitz S hS s T hs.2 hc.1 hc.2.1
    (fun b h' => (hsl s hs' b h').2 s ⟨le_rfl, h'.1⟩) hc.2.2.2.1 ⊤
    (Eventually.of_forall fun _ => trivial) ⟨t, ht, ho⟩ (A s) L u
    (fun r hr => ⟨(hsm s hs').2.1 r hr, hL r hr⟩) hu huL (fun g _ => hui g) f hf t ht
  have ht' : t ∈ Ico s T := ⟨ht.1.le, ht.2⟩
  have heq (z) : v t z = L t z f := by
    rw [he t ht' z f]
    exact same_heat S hS (hsl s hs') hv (hP s hs' f).1.1 (fun w => by
      rw [hv₀]
      exact congrArg (fun g : M →ᵇ ℝ => g w) (hP s hs' f).1.2.symm) t ht' z
  rw [heq, heq]
  exact hprop.2 x y
end

/-- Keep the volume, gauge and derivative witnesses from the prescribed resolution.
The smoothing constants are chosen separately at each source. -/
theorem native_disc_iso_marking_pointpropagate :
    nativeDiscIsoMarkingPointpropagateContract 𝒜 := by
  refine ⟨native_disc_iso_marking_pointmonotone, ?_⟩
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' C₀ C₁ h₀ h₁ hnorm
    B₀ B₁ κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c U a k P o P₁
    e Z₀ hc hu hX hY hW Z D ψ ρ hpot hpa resLift hrank resUnit
  obtain ⟨h, hh, huni, step⟩ := native_disc_iso_marking_pointdet 𝒜 ℬ v hv w hw had hbw
    p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀ h₁ hnorm
    𝒞 v' hv' i'₀ c U a k P o P₁ e Z₀ hc hu hX hY hW hpot hpa hrank
  refine ⟨h, hh, huni, ?_⟩
  intro T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ _ u K₀ hu₀ hlim hf hd hb hg
    hq hconn hα hi' had' hiso hpa' N _ _ tar q hcont
  have H := step T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ u K₀ hu₀ hlim hf hd hb hg
    hq hconn hα hi' had' hiso hpa' tar hcont
  have := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  let W' := fun x => Real.exp (-(ν₀ t₀ x / 2)) *
    riemannianVolumeDensity (h.restrictOpen Ω) (g t₀) x
  obtain ⟨hcan, _, _, σ₀, σ₁, _, hterm, _, _, f, ν, hf', _, hsol, H⟩ := H
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hX', hV, hpar, hpatch, hsec, _⟩ := H
  let χ := χ₀ + nativeDiscPointShift Ω σ₁
  let W := fun x : Ω => Real.exp (σ₁ x.val / 2) * W' x
  have hshift := (native_disc_marking_pointshift h m ε (n + 2) D₀ α Ω W' χ₀ p₀ σ₁).mp hcan
  obtain ⟨hf₁, hd₁, hb₁, hg₁⟩ := hsol
  have hlim' : Tendsto (fun t =>
      eLpNorm ((fun x : Ω => f t x + σ₀ x.val + t * σ₁ x.val) - u) 1 μ) (𝓝[>] 0) (𝓝 0) := by
    have hid (t : ℝ) : (fun x : Ω => f t x + σ₀ x.val + t * σ₁ x.val) =
        fun x => f₀ t x := by
      funext x
      rw [hf']
      ring
    simp_rw [hid]
    exact hlim
  let : SecondCountableTopology Ω := ChartedSpace.secondCountable_of_sigmaCompact E Ω
  let F := fun t (x : Ω) => f t x + σ₀ x.val + t * σ₁ x.val
  have hF (t : ℝ) : Continuous (F t) := ((f t).contMDiff.continuous.add
    (σ₀.contMDiff.continuous.comp continuous_subtype_val)).add
      (continuous_const.mul (σ₁.contMDiff.continuous.comp continuous_subtype_val))
  obtain ⟨ξ, _, hξ, hu', _, H⟩ := native_disc_marking_pointtrace μ F u K₀ hF hu₀ hlim'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn σ₀.contMDiff.continuous.continuousOn
  obtain ⟨B', hB⟩ :=
    isCompact_univ.exists_bound_of_continuousOn σ₁.contMDiff.continuous.continuousOn
  let u' := u - fun x : Ω => σ₀ x.val
  have hlo : ∀ᵐ x ∂ξ, -(K₀ + C) ≤ u' x := by
    filter_upwards [hu'] with x hx
    have hm := hC x.val (mem_univ _)
    rw [Real.norm_eq_abs] at hm
    change _ ≤ u x - σ₀ x.val
    linarith only [hx, (abs_le.mp hm).2]
  have he := H (fun x => σ₀ x.val) (fun x => σ₁ x.val)
    (σ₁.contMDiff.continuous.comp continuous_subtype_val)
    ⟨B', fun x => by simpa only [Real.norm_eq_abs] using hB x.val (mem_univ _)⟩
  have hid (t : ℝ) : (fun x : Ω => F t x - σ₀ x.val - t * σ₁ x.val) = fun x => f t x := by
    funext x
    dsimp [F]
    ring
  simp_rw [hid] at he
  have htrace := he
  have := LocallyOfFiniteType.jacobsonSpace (p' ≫ s')
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hcl : ∀ t : M, IsClosed {t} → t ∈ Set.range m := by
    intro t ht'
    obtain ⟨y, he⟩ := (pts.trans (pointEquivClosedPoint (p' ≫ s'))).surjective ⟨t, ht'⟩
    exact ⟨y, congrArg Subtype.val he⟩
  have hpr : ∃ z : δ → M,
      ∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ := by
    obtain ⟨_, z, _, _, _, -, -, hz, -⟩ := hshift
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hpr
  obtain ⟨hn, ⟨O, hO, hiO⟩, hΩ, _⟩ :=
    native_disc_marking_pointdomain p₀ m hsec.1.1 hcl D₀ z hz hD
  obtain ⟨r, hr, hb', hcurv⟩ :=
    native_disc_marking_pointradii h m ε (n + 2) D₀ α Ω W χ p₀ hD hcl hsec hshift
  have hcap (y : Y) (i : δ) : r y i ≤ 1 :=
    (hb' y i).2.1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨hframe, hχ⟩ := native_disc_marking_pointcurvature h m ε (n + 2) D₀ r α Ω W p₀ O χ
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
  have heq : W = fun x : Ω => W₀ x * ∏ i, r x i ^ (α i) := funext he
  change ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
    ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x / W x)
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
      ContDiffAt ℝ 2 L' z ∧ ∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi L' z w := by
    intro x d L'
    obtain ⟨hs, _, hframe, _⟩ := native_disc_restricted_frames h Ω hn (c p) (hc p).1
    obtain ⟨hs', he⟩ := native_disc_marking_pointgauge (h.restrictOpen Ω) (g t₀)
      W₁ (ν t₀) χ hp' (hg₁ t₀ ht).2.2 hχ (S p) hs (e p) (Z₀ p) (hc p).2 z hz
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
  obtain ⟨_, hpre, _, _, hFlow, _, _, _, _, _, _, _, _, _, hlog, hvar,
    _, _, _, _, _, _, hsm⟩ :=
    native_disc_iso_smoothing 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hsec.1 hD hΩ hcap hloc hn h hh.1 hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hterm hs.continuous hpos hχ ξ u' (K₀ + C) hlo htrace hf₁ hd₁ hb₁ hg₁
      𝒞 v' hv' π i'₀ c U a k P o P₁ e Z₀ hc hu (fun p z hz => (hpatch p z hz).1.1)
      (fun p z hz => (hpatch p z hz).2.1.1) hpot hpa
      (fun p z hz => hpar (c p) (hc p).1 z ((hu p).2.2.1 hz))
      (fun p z hz => ⟨(hall p z hz.2).1, (hq hn p z hz).1, (hq hn p z hz).2,
        (hall p z hz.2).2⟩) hconn hα hi' had' hiso
      (fun p _ => (hpatch p _ (hu p).2.2.2).2.2.1) (fun p _ => hpa' p)
  intro I S
  have hopen := hlog ⊤ ⊤ ⟨⟨Classical.choice hn, trivial⟩⟩ (fun _ => Iff.rfl) 0 le_rfl
  have hp : nativeDiscPointPropagation S T := by
    refine propagate_heat S T hFlow hvar hopen ?_
    intro a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hscalar, _⟩ := hsm a ha
    exact ⟨_, _, hscalar⟩
  refine ⟨hpre, hp, ?_⟩
  intro V _ _ _ _ _ _ A ι hi hd ht' hm
  exact native_disc_marking_pointpropagate S A T ι hi hd ht' hm hp

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointpropagate))

end DifferentialGeometry.PDE.RicciFlow
end
