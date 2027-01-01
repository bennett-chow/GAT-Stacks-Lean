/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstop
import OriginalDiscMarkingPointshortSources

/-! # Proper completion with its unique source marking -/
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

/-- Proper completion with its unique source marking. -/
def nativeDiscIsoMarkingPointstopContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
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
        [LocallyOfFiniteType (π ≫ s')] [IsSeparated (π ≫ s')],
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
      ∀ (T : ℝ) (χ₀ A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      nativeDiscPointSlice p₀ m ε (n + 2) D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ →
      nativeDiscJointMetric g T →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f₀ t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ConnectedSpace Y → (∀ l, -1 < α l) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Sℂ ⟶ X // f ≫ π ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p₀, by
        rw [Category.assoc, ← Category.assoc p₀ π s']; exact (pts y).property⟩
      Continuous q → (∀ y, IsPreconnected {b | q b = y}) →
      ∀ [PreconnectedSpace Ω], ∀ s ∈ Ioo 0 T, nativeDiscPointStop (g s) (fun x => q x.val)

/-- The identity contraction keeps the original source and changes only
the reference endpoint. The terminal theorem supplies the marking, and the
solution beyond the stopping time identifies the metric. -/
theorem native_disc_iso_marking_pointstop :
    nativeDiscIsoMarkingPointstopContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' hnorm κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c a k P o P₁
    hc₀ hW Z D ψ ρ hP hP₁ H₀ H₁ U hU C₀ C₁ h₀ h₁ B₀ B₁ resLift hrank
    T χ₀ A₀ g f₀ ν₀ hslice hjoint μ hμ u K₀ hu₀ hlim hcy hα N _ _ tar q hcont hpre _ s ht
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  let := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hs : nativeDiscPointSections E m ε :=
    native_disc_marking_pointsections ℬ j w hw hbw E m ε fun p =>
      ⟨c p, k p, (hc₀ p).1, (hc₀ p).2, hW p⟩
  obtain ⟨⟨V, R, hV, hR, hc, hR'⟩, hshort⟩ :=
    (native_disc_iso_marking_pointshort.{0, 0, _, _, _, _, _, _, _}).2
      𝒜 p₀ i v hv had 𝒞 π i'₀ v' hv' m ε c a P o P₁ hs hc₀ hP hP₁ U hU C₀ C₁ h₀ h₁
      (n + 2) D₀ α Ω T χ₀ A₀ g f₀ ν₀ hslice s ht
  obtain ⟨hA, hend, hdet, hf, hd, hb, hg⟩ := hshort
  obtain ⟨V₀, ho₀, hv₀, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  choose V₂ hV₂ ho₂ hx₂ using fun p => mem_nhds_iff.mp (hW p).1
  let U' := fun p => V₀ p ∩ V₂ p ∩ V p
  have hu' (p) : IsOpen (U' p) ∧ U' p ⊆ (c p).target ∧ c p p ∈ U' p :=
    ⟨((ho₀ p).1.inter (ho₂ p)).inter (hV p).1, fun _ h => (ho₀ p).2.1 h.1.1,
      ⟨(ho₀ p).2.2, hx₂ p⟩, (hV p).2.2⟩
  let sX := π ≫ s'
  have : LocallyOfFiniteType (𝟙 X ≫ sX) := by rw [Category.id_comp]; infer_instance
  have : IsProper ((p₀ ≫ 𝟙 X) ≫ sX) := by
    rw [Category.comp_id, show p₀ ≫ sX = p' ≫ s' from (Category.assoc _ _ _).symm]
    infer_instance
  let pts' : Y ≃ {f : Sℂ ⟶ M // f ≫ (p₀ ≫ 𝟙 X) ≫ sX = 𝟙 _} :=
    pts.trans (Equiv.subtypeEquivRight fun f => by simp [p', sX])
  let C := (1 - s / T) • C₀ + (s / T) • C₁
  have hpot (p) (z) (h : z ∈ U' p) :
      (p₀ ≫ i) (m ((c p).symm z)) ∈ Proj.basicOpen 𝒜 (v (a p)) ∧
      ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (R p) (ψ p z) ∧
      ∀ v, 0 ≤ nativeDiscLevi (R p) (ψ p z) v := by
    refine ⟨(hv₀ p z h.1.1).1, (hv₀ p z h.1.1).2.1.of_le (by simp), (hR p z h.2).1, ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv, nativeDiscLevi]
    exact ((hR p z h.2).2 v hv).le
  obtain ⟨_, _, _, step⟩ := native_disc_iso_marking_pointdet 𝒜 ℬ v hv w hw had hbw
    p₀ i j bX hbX (𝟙 X) sX pts' α D₀ hD n hn' C₀ C hc.1 hR'.1 hnorm
    𝒜 v hv i c U' a k P a R (fun _ => Module.finBasis ℝ E) (fun _ => 1)
    (fun p => ⟨(hc₀ p).1, one_pos⟩) (fun p => ⟨(hc₀ p).2, hu' p⟩)
    (fun p z h => (hv₀ p z h.1.1).1) (fun p _ h => hV₂ p h.1.2) hW
    (by simp only [Category.id_comp]; exact hpot)
    (fun p => (hv₀ p _ (ho₀ p).2.2).2.2.1) hrank
  have hq : (fun y => tar.symm ⟨(pts' y).val ≫ p₀ ≫ 𝟙 X, by
      rw [Category.assoc]; exact (pts' y).property⟩) = q := by
    funext y
    apply congrArg tar.symm
    apply Subtype.ext
    exact congrArg ((pts' y).val ≫ ·) (Category.comp_id p₀)
  have H := @step s (s / 2) ⟨half_pos ht.1, half_lt_self ht.1⟩ χ₀ A₀ g f₀ ν₀ hA hend hdet
    μ hμ u K₀ hu₀ hlim hf hd hb hg
    (by
      simp only [Category.id_comp]
      exact fun hn p z hz => ⟨hc.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩,
        hR'.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩⟩)
    hcy hα inferInstance had ⟨⊤, ⟨⟨Classical.arbitrary X, by simp⟩⟩, by infer_instance⟩
    (by simp only [Category.id_comp]; exact fun p => (hR p _ (hV p).2.2).2)
    N _ _ tar (by rw [hq]; exact hcont)
  obtain ⟨_, _, H⟩ := H.2.2.2
  obtain ⟨_, _, H⟩ := H.2.2.2.2
  obtain ⟨_, H⟩ := H.2.2.2
  obtain ⟨_, _, H⟩ := H.2.2.2
  obtain ⟨_, H⟩ := H.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, -, _, H⟩ := H.2.2.2.2
  obtain ⟨_, H⟩ := H.2.2.2
  obtain ⟨_, -, W, hne, hmem, _, H⟩ := H.2.2
  have onto : Function.Surjective (Subtype.val : W → Ω) :=
    fun x => ⟨⟨x, (hmem x).2 ⟨⊤, by simp, by infer_instance⟩⟩, rfl⟩
  obtain ⟨_, _, _, _, hiso⟩ := H.2.2.1 (g s)
  obtain ⟨k', _, H⟩ := H.2.2.2.2.2
  have htend : nativeDiscPointMetricLimit g s W k' := H.2.2.2.2.1
  obtain ⟨hΩ, hW', H⟩ := H.2.2.2.2.2.2.2
  obtain ⟨_, -, _, _, _, hmark⟩ := (@H hΩ hW').2.2
  have hq' (y) := congrFun hq y
  obtain ⟨e, he, _⟩ := hmark (by simpa only [hq'] using hpre)
  obtain ⟨j₀, hj, _⟩ := @hiso hΩ hW'
  have core := @native_disc_marking_pointstop _ _ _ _ _ _ _ _ _ _ _ g T s hjoint ht
  exact (@core W hW' k' N _ _ (fun x => q x.val) onto htend
    ⟨j₀, hj⟩ ⟨e, fun x => (he x).trans (hq' _)⟩).2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointstop))

end DifferentialGeometry.PDE.RicciFlow
end
