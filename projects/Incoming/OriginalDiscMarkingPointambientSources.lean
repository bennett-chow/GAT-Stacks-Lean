/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointambient
import OriginalDiscMarkingPointformsSources

/-! # Ambient germs in both projective systems -/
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
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

/-- Ambient germs in both projective systems. -/
def nativeDiscIsoMarkingPointambientContract : Prop :=
  nativeDiscIsoMarkingPointretainContract.{_, uPt, uTar, uModel, uGrad} 𝒜 ∧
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
      ∃ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
      ∃ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
      (∀ C, nativeDiscPointBackground c U H₀ C → C = C₀) ∧
      (∀ C, nativeDiscPointBackground c U H₁ C → C = C₁) ∧
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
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
      ∀ _ : nativeDiscPointDimension m (n + 2),
      nativeDiscPointRegular p₀ m (n + 2) ∧
      ∀ {V : Type uResolution} [TopologicalSpace V] [ChartedSpace E V]
        [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]
        (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)),
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        Function.Injective rV → ∀ hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _,
        (∀ f : Spec (CommRingCat.of ℂ) ⟶ X, f ≫ π ≫ s' = 𝟙 _ →
          IsRegularLocalRing (X.presheaf.stalk (f (IsLocalRing.closedPoint ℂ))) →
          ∃ y, rV y = f) →
        (∀ y : V, let d := chartAt E y
          ∀ w ∈ d.target, ∃ b, ∀ᶠ t in 𝓝 w,
            nativeDiscRegularPatch 𝒜 i v hv (z ∘ d.symm) (fun t => ev (d.symm t)) t b) →
        (∀ y, nativeDiscPointParameters z ev (chartAt E y) (chartAt E y y)) →
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        (∀ i : Ω → V, (∀ x, rV (i x) = (pts x.val).val ≫ p₀) → i = iV) ∧
        ∃ hfor : nativeDiscPointForward E iV,
        ∀ h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V,
        ∃ g, nativeDiscPointTransport iV h g ∧
        (∀ g', nativeDiscPointTransport iV h g' → g' = g) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (AV χV : Form E V 2)
        (fV νV : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
      nativeDiscPointPath T AV χV h fV νV →
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let A₀ := DifferentialForm.pullback iV hR AV
      let χ₀ := DifferentialForm.pullback iV hR χV
      let f₀ := fun t => (⟨(fV t) ∘ iV, (fV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      let ν₀ := fun t => (⟨(νV t) ∘ iV, (νV t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T A₀ χ₀ g f₀ ν₀ ∧
      (nativeDiscPointEquivalent Ω A₀ B₀ →
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ →
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ →
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      ∀ (μ : Measure V) [Measure.IsOpenPosMeasure μ] (u : V → ℝ) (K₀ : ℝ),
      nativeDiscPointInitial μ (fun t y => fV t y) u K₀ →
      let m₀ := μ.comap iV
      Measure.IsOpenPosMeasure m₀ ∧ m₀.map iV = μ.restrict (Set.range iV) ∧
      (∀ t, eLpNorm ((fun y => fV t y - u y) ∘ iV) 1 m₀ ≤
        eLpNorm (fun y => fV t y - u y) 1 μ) ∧
      nativeDiscPointInitial m₀ (fun t x => fV t (iV x)) (u ∘ iV) K₀ ∧
      (∀ (hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      Continuous q →
      (∀ y, IsPreconnected {b | q b = y}) →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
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
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G))

/-- Use the resolution, source and target ratios on one common neighborhood. -/
theorem native_disc_iso_marking_pointambient :
    nativeDiscIsoMarkingPointambientContract 𝒜 := by
  obtain ⟨hcurve, hfull⟩ := native_disc_iso_marking_pointforms 𝒜
  refine ⟨hcurve, ?_⟩
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' hnorm
    κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c a k P o P₁ hc hW Z D ψ ρ hP hP₁ H₀ H₁
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hs : nativeDiscPointSections E m ε :=
    native_disc_marking_pointsections ℬ j w hw hbw E m ε fun p =>
      ⟨c p, k p, (hc p).1, (hc p).2, hW p⟩
  obtain ⟨V₀, ho₀, hv₀, he₀⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc hP
  obtain ⟨V₁, ho₁, hv₁, he₁⟩ :=
    native_disc_marking_pointambient 𝒞 (p₀ ≫ π ≫ i'₀) v' hv' m ε o P₁ c hs hc hP₁
  choose V₂ hV₂ ho₂ hx₂ using fun p => mem_nhds_iff.mp (hW p).1
  let U := fun p => V₀ p ∩ V₁ p ∩ V₂ p
  have hu (p) : IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p :=
    ⟨((ho₀ p).1.inter (ho₁ p).1).inter (ho₂ p), fun _ h => (ho₀ p).2.1 h.1.1,
      ⟨(ho₀ p).2.2, (ho₁ p).2.2⟩, hx₂ p⟩
  have htarget (p) := (hv₁ p _ (ho₁ p).2.2).2.2.1
  refine ⟨U, hu, ?_⟩
  obtain ⟨C₀, C₁, h₀, h₁, hu₀, hu₁, step⟩ := hfull ℬ v hv w hw had hbw
    p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
    𝒞 v' hv' i'₀ c U a k P o P₁ (fun _ => Module.finBasis ℝ E) (fun _ => 1)
    (fun p => ⟨(hc p).1, one_pos⟩) (fun p => ⟨(hc p).2, hu p⟩)
    (fun p z h => (hv₀ p z h.1.1).1) (fun p _ h => hV₂ p h.2) hW
    (fun p z h => ⟨(hv₁ p z h.1.2).1, (hv₀ p z h.1.1).2.1.of_le (by simp),
      (hv₁ p z h.1.2).2.1.of_le (by simp), fun w => by
        by_cases hw : w = 0
        · simp [hw, nativeDiscLevi]
        exact ((hv₁ p z h.1.2).2.2.1 w hw).le⟩)
    (fun p => (hv₀ p _ (ho₀ p).2.2).2.2.1)
    ⟨fun p z h => (hv₀ p z h.1.1).2.2.2, fun y p hy h => he₀ y p hy h.1.1⟩
    ⟨fun p z h => (hv₁ p z h.1.2).2.2.2, fun y p hy h => he₁ y p hy h.1.2⟩
  refine ⟨C₀, C₁, h₀, h₁, hu₀, hu₁, ?_⟩
  intro B₀ B₁ resLift hrank resUnit
  obtain ⟨h, hh, huni, step⟩ := step hrank
  refine ⟨h, hh, huni, ?_⟩
  intro hdim
  obtain ⟨hreg, H⟩ := step hdim
  refine ⟨hreg, ?_⟩
  intro V _ _ _ _ _ _ rV z ev hinj hr hcov hpatch hparams
  obtain ⟨iV, hi, hui, hfor, H⟩ := H rV hinj hr hcov hpatch hparams
  refine ⟨iV, hi, hui, hfor, ?_⟩
  intro gV
  obtain ⟨g, htrans, huniq, H⟩ := H gV
  refine ⟨g, htrans, huniq, ?_⟩
  intro T t₀ ht AV χV fV νV hp hR A₀ χ₀ f₀ ν₀
  obtain ⟨hV, hg, hpath, H⟩ := H T t₀ ht AV χV fV νV hp
  refine ⟨hV, hg, hpath, ?_⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro hA hend hdet μ _ u K₀ hu₀ m₀
  obtain ⟨hm, hmap, hle, hi₀, H⟩ := H hA hend hdet μ u K₀ hu₀
  refine ⟨hm, hmap, hle, hi₀, ?_⟩
  intro hconn hα hi' had' hiso
  exact H hconn hα hi' had' hiso htarget

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointambient))

end DifferentialGeometry.PDE.RicciFlow
end
