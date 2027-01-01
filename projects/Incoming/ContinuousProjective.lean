/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private refinement of the incoming application with the same scalar witnesses.
import IncomingWitness
import ContinuousSlice
import MarkedTrace

/-! # Continuous descent and incoming heat rows

The same regular chart construction and scalar path give the terminal
potential on the target and the heat rows used to read its metric.
The heat comparison proves continuity of the same potential.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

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

open private paired_slice enlarged_sharp from LinearUse08
open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

open private horizontal_slice_trace from TraceUse11
open MMPCheck

set_option maxHeartbeats 2100000 in
-- Keep the resolution and the heat comparison attached to the same projective data.
/-- Recover the scalar trace before applying the heat argument. All three
markings and both regular opens are the ones from the projective maps. -/
theorem _root_.MMPCheck.continuous_projective_descent :
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let _hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y,
    T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    ∀ [ConnectedSpace Xc],
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      ∀ {δ : Type uResolution} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      (∀ l, -1 < α l) → nativeDiscPointBirational π →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y,
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointCompatible d i E rV ∧
        nativeDiscPointStalkJets (π ≫ s') E rV ∧
        ∃ _ : SigmaCompactSpace V, ∃ _ : T2Space V, ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        nativeDiscPointForward E iV ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      nativeDiscPointCompatible r j E (fun y : Y => (pts y).val) ∧ ConnectedSpace Y ∧
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) ∧
      (∀ y, y ∈ Ω ↔ ∀ i, m y ∈ D₀ i) ∧
      nativeDiscPrincipalRange E (range iV) ∧
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
      MMPCheck.InitialResolution Ω iV AV BV ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      ∀ (φ : ℝ → V → ℝ) (Aₓ Bₓ : (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ),
      nativeDiscPointKltFrame d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY φ Aₓ Bₓ →
      ∀ u : V → ℝ, nativeDiscPointKltInitial E φ u →
      ∃ h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V,
        (∃ _ : ConnectedSpace Ω, ∃ g, nativeDiscPointTransport iV h g ∧
          nativeDiscPointProperCompact g T ∧ nativeDiscPointProperMove iV g h T) ∧
        (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
          (h t).inner x v w = localDdc (fun y =>
            (1 - t / T) * (HX x y - Aₓ (rV y)) +
              t / T * (HY x y - (Aₓ (rV y) + T * Bₓ (rV y))) + φ t y) x v (J x w)) ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      let c := fun p : Y => chartAt E p
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      (∃ Ψ : N → ℝ, Continuous Ψ ∧ MarkedTrace Ω q (fun p => P₁ p ∘ ρ p) iV T
        (fun t y => φ t y - Aₓ (rV y) - t * Bₓ (rV y)) Ψ) ∧
      IncomingWitness Ω n α (fun y i => m y ∈ D₀ i)
        (fun x => ∃ G : X'.Opens, π (p₀ (m x.val)) ∈ G ∧ IsIso (π ∣_ G))
        q (fun p => P₁ p ∘ ρ p) iV AV BV T t₀ h
        (fun t y => φ t y - Aₓ (rV y) - t * Bₓ (rV y)) ∧
      nativeDiscPointSource h T Subtype.val πC ∧
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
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
          IsSolutionOn A ∧ nativeDiscPointLocalOrder h BV T t₀ ∧
          nativeDiscPointPropagation A T ∧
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
            (∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscPointProbability (ν s) q₀ j T (Q s) (l s) ∧
              nativeDiscPointDualGap (ν s) (l s)) ∧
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
              nativeDiscPointFull π rV Z₁ Q h₀' T G ∧
              nativeDiscPointGapOrder (fun z : Z₁ => (z : UniformSpace.Completion Z₁)) Q T G ∧
              nativeDiscPointIntersection p₀ π z Z₁ ∧
              (∃ O : TopologicalSpace.Opens V,
                (∀ x, x ∈ O ↔ ∃ D : X'.Opens, π (z x) ∈ D ∧ IsIso (π ∣_ D)) ∧
                Z₁ ≤ O ∧ Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ k,
                  nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T ∧
                  (∀ k', nativeDiscPointMetricLimit h T O k' → k' = k) ∧
                  nativeDiscPointFull π rV O (fun x => πC x.val.val) k T G ∧
                  nativeDiscPointEnlarge O k (fun x => πC x.val.val) T G) ∧
              let X₁ := UniformSpace.Completion Z₁
              ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
              ∃ e₁ : X₁ ≃ₜ N, (∀ x : Z₁, e₁ x = Q x) ∧
                (∀ u : X₁ → N, Continuous u → (∀ x : Z₁, u x = Q x) → u = e₁) ∧
                nativeDiscPointJoint h T (fun x : V => πC x.val) e₁ G ∧
                ∀ R, nativeDiscHeatEvolution A T R → ∀ s ∈ Ioo 0 T,
                  let : LocallyCompactSpace V :=
                    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                  let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
                  nativeDiscPointAllRows (ν s) (fun x : V => πC x.val) T (R s) (l s) ∧
                  MMPCheck.SmoothSources (h s) (ν s) (l s) ∧
                  ∀ f : V →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x y, |R s t f y - R s t f x| ≤
                    Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) *
                      (riemannianEDistOf (h t) x y).toReal := by
  have hfull := (native_disc_iso_marking_pointkltprimitives (gradeℂ 0) :
    nativeDiscIsoMarkingPointkltprimitivesContract.{_, 0, 0, 0, 0, 0, _} (gradeℂ 0)).2
  intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
    M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
  obtain ⟨hs', hsX, hsY, _, _, _, _, hn, hnx, H⟩ :=
    hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
  refine ⟨hn, hnx, ?_⟩
  intro Y Xc N
  let := τ (p' ≫ s')
  let := τ (π ≫ s')
  let := τ s'
  obtain ⟨cY, tY, tX, cX, tN, cN, _, _, H⟩ := H
  refine ⟨cY, tY, tX, cX, tN, cN, ?_⟩
  intro _ pts m δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar hα hπ htar
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  have hd' : Order.krullDim X = ↑(n + 2) := by simpa using hd
  have hdim := (native_disc_marking_pointstalks p₀ (p' ≫ s') (π ≫ s')
    (Category.assoc _ _ _).symm z₀ D₀ (n + 2) hd' hd₀ hD hpar).2.1
  have hdV : nativeDiscPointHeight (π ≫ s') (Module.finrank ℂ E) := hn'.symm ▸ hdim
  obtain ⟨_, _, _, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
  refine ⟨CY, hy, ?_⟩
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  intro hnorm aX PX aY PY hx hy'
  obtain ⟨hc₀, hW₀, hP, hP₁, U, hU, C₀, C₁, h₀, h₁, _, _, hrank, kY, hkY, _, _, _, e, he,
    _, _, hcP, hcy, _, H⟩ := H hnorm aX PX aY PY hx hy'
  let ε := fun y => nativeDiscPointEvaluation (pts y).val
  let c := fun p : Y => chartAt E p
  let a := fun y => aX ((pts y).val ≫ p₀)
  let P := fun y => PX ((pts y).val ≫ p₀)
  let o := fun y => aY ((pts y).val ≫ p')
  let P₁ := fun y => PY ((pts y).val ≫ p')
  have cx := native_disc_marking_pointgrading d
  have cm := native_disc_marking_pointgrading r
  have cy := native_disc_marking_pointgrading t
  have hj₀ : j ≫ baseℂ r = p₀ ≫ π ≫ s' := hj.trans (Category.assoc _ _ _)
  obtain ⟨_, _, ⟨bX, hb, -, hbX⟩, _⟩ := cm.2.2.2.2.2 j p₀ (π ≫ s') hj₀
  have : ∀ y, IsLocalHom (ε y) := fun y =>
    Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hW (p : Y) :=
    (native_disc_marking_pointconstants r j (p' ≫ s') hj
      (fun y => (pts ((c p).symm y)).val) (fun y => (pts ((c p).symm y)).property)
      (c p p) (k p)).2.mp (hW₀ p)
  have proper := paired_slice 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
    p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
    𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
  have delayed := horizontal_slice_trace 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
    p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
    𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
  have descent := continuous_slice_descent 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
    p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
    𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
  have stop :=
    (native_disc_iso_marking_pointstop.{uChart, 0, 0, 0, 0, _, 0, 0, 0}).2
      𝒢 ℬ v hv w hw cx.2.1 cm.2.1 p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
      𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
  refine ⟨e, he, ?_⟩
  intro V
  obtain ⟨ho, cV, hmV, H⟩ := H
  refine ⟨ho, cV, hmV, ?_⟩
  intro rV z ev hr
  obtain ⟨himm, _, _, hc, hs₂, hjet, _, hcon, iV, hiV, _, hreach, hfor, _, H⟩ := H
  have hpc : ConnectedSpace Ω := hreach.2.1
  have hprin : nativeDiscPrincipalRange E (range iV) := by
    let O : X.Opens := ⟨{x | ∃ D : X.Opens, x ∈ D ∧ IsIso (p₀ ∣_ D)}, by
      apply isOpen_iff_mem_nhds.mpr
      rintro x ⟨D, hx, hd⟩
      exact mem_of_superset (D.isOpen.mem_nhds hx) fun _ hy => ⟨D, hy, hd⟩⟩
    have : ∀ v, IsLocalHom (ev v) := fun v => Scheme.isLocalHom_stalkClosedPointTo' (rV v)
    rw [show range iV = z ⁻¹' (O : Set X) from Set.ext hreach.2.2.2.2]
    exact retain_principal z ev hjet.1 O
  have hreg := native_disc_marking_pointcompatible d i E rV himm
  refine ⟨hreg, hjet.2, hc, hs₂, hcon, iV, hiV, hfor, ?_⟩
  as_aux_lemma =>
    intro Wx Wy HX HY
    obtain ⟨AV, BV, hA, hB, _, _, H⟩ := H
    have hsect : nativeDiscPointSections E m ε :=
      native_disc_marking_pointsections ℬ j w hw cm.2.1 E m ε
        (fun p => ⟨c p, k p, (hc₀ p).1, (hc₀ p).2, hW p⟩)
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (π ≫ s')
    have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
    have := LocallyOfFiniteType.jacobsonSpace (p' ≫ s')
    have hcl : ∀ x : M, IsClosed {x} → x ∈ Set.range m := by
      intro x hx
      obtain ⟨y, hy⟩ := (pts.trans (pointEquivClosedPoint (p' ≫ s'))).surjective ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    obtain ⟨hnΩ, _, hΩ, hΩm⟩ :=
      native_disc_marking_pointdomain p₀ m hsect.1.1 hcl D₀ z₀ hd₀ hD
    have hAres := MMPCheck.resolution_form p₀ d i Ω iV hfor.1
      (fun y => (pts y).val) rV hiV rV (fun y => (pts y).val ≫ p₀) hiV aX PX
      c U AV C₀ hc₀ (fun y => (hU y).2.2) hA h₀
    have hBres := MMPCheck.resolution_form p₀ t (π ≫ i'₀) Ω iV hfor.1
      (fun y => (pts y).val) rV hiV (fun x => rV x ≫ π) (fun y => (pts y).val ≫ p')
      (fun x => (congrArg (fun f => f ≫ π) (hiV x)).trans (Category.assoc _ _ _)) aY PY
      c U BV C₁ hc₀ (fun y => (hU y).2.2) hB h₁
    have hgeom : MMPCheck.InitialResolution Ω iV AV BV := by
      refine ⟨⟨kY, hkY.1⟩, hpc, hreach.2.2.1, hprin, ?_⟩
      intro hR P₀ P₂
      refine ⟨⟨C₀, C₁, hAres, hBres⟩, ?_⟩
      intro T hT
      have hB₁ := MMPCheck.resolution_terminal t (p₀ ≫ π ≫ i'₀) m ε o P₁ c U C₁ Ω hsect
        hc₀ (fun p => (hU p).2.2) hP₁ h₁
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      dsimp only [P₀, P₂]
      rw [hAres, hBres]
      exact MMPCheck.resolution_poles 𝒢 ℬ v hv w hw cx.2.1 cm.2.1 p₀ i j m ε Ω hsect hΩ hnΩ
        c a P hc₀ hP U hU C₀ h₀ B₁ T hT hB₁.2
    have compat := native_disc_marking_pointcompatible r j E (fun y : Y => (pts y).val)
      (fun p => ⟨k p, hW p, hrank p⟩)
    refine ⟨compat, hcy, hΩ, hΩm, hprin, AV, BV, hA, hB, hgeom, ?_⟩
    intro T t₀ ht χV φ Aₓ Bₓ hframe u hu
    have hendpoint := (H T t₀ ht).1.1
    have hpr := (native_disc_marking_pointkltframe d i p₀ e E z₀ α (π ≫ s')
      rV χV T HX HY φ Aₓ Bₓ inferInstance hnorm hr (fun v => v.property)
      hdV hreg hjet.2).mp hframe
    let : MeasurableSpace V := borel V
    have : BorelSpace V := ⟨rfl⟩
    have hcφ : ∀ᶠ s in 𝓝[>] 0, Continuous (φ s) := by
      filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with s hs
      exact hpr.1.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩
    obtain ⟨hm, hch, lower, hlow, _⟩ :=
      (native_disc_marking_pointkltinitial (F := E) (V := V)).2 φ u hcφ hu
    obtain ⟨⟨_, _, L, _, _, heq, htr⟩, _, _, _, hDpos, _, _, h, f, ν, hf, hp, hν, _, g, hg, _,
      _, _, hjointV, hjoint, hpath, step⟩ := (H T t₀ ht).2 φ Aₓ Bₓ hpr
    obtain ⟨hm', hl', hch'⟩ := htr u lower hm hlow hch
    obtain ⟨_, _, heA, heB, _, _, _, _, _, _, _, _, hdet, hstart⟩ := step
    obtain ⟨_, _, _, μ, _, _, _, _, _, hm₀, _, _, hu₀, hl⟩ := hstart _ _ hm' hl' hch'
    have H₁ := hl hα hπ
    have htarget := H₁.2.2 htar
    let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
    let f₀ := fun t => (⟨(f t) ∘ iV, (f t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
    have hend : DifferentialForm.pullback iV hR AV + T •
        DifferentialForm.pullback iV hR χV =
        DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁ := by
      rw [← DifferentialForm.pullback_smul, ← DifferentialForm.pullback_add, hendpoint]
      exact hBres
    obtain ⟨k₀, hk₀, Ψ, cΨ, hΨ⟩ := descent T t₀ ht _ _ g f₀ _ hAres hend hdet (μ.comap iV) _ _
      hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
      hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1
    obtain ⟨_, hcomp, hunit, hlift⟩ := proper T t₀ ht _ _ g f₀ _ heA heB hdet (μ.comap iV) _ _
      hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
      hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1.1
    obtain ⟨hflow, hvar, hsmth, hhor⟩ := delayed T t₀ ht _ _ g f₀ _ heA heB hdet (μ.comap iV) _ _
      hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
      hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1.1
    have hk := fun t ht => (hp.2.2.2 t ht).1
    have hcompV := (native_disc_iso_marking_pointtargetform.{uChart, 0, uChart, 0, 0}).2
      p₀ π t i'₀ Ω iV hfor hreach.2.2.1 (fun y => (pts y).val) rV hiV aY PY
      c U BV C₁ hc₀ (fun y => (hU y).2.2) hB h₁
    obtain ⟨hAflow, hlocal⟩ := hcompV.2 g h ν T t₀ ((n + 2).factorial : ℝ) _ ht
      (by positivity) hDpos hk hν hjointV hg hflow hhor
    as_aux_lemma =>
      have hmove := native_disc_marking_pointpropermove iV g h T hfor hprin hg hcomp
      have hstop := stop T _ _ g f₀ _ ⟨heA, heB, hdet, hpath⟩ hjoint (μ.comap iV) _ _
        hu₀.1 hu₀.2 hcy hα (Equiv.refl Xc) hcP.1 (fun y => (hcP.2 y).isPreconnected)
      refine ⟨h, ⟨hpc, g, hg, hcomp, hmove⟩, ?_, ?_⟩
      · intro s hs x v w
        let Φ := fun s y => φ s y - Aₓ (rV y) - s * Bₓ (rV y)
        have he :
            (fun y => (1 - s / T) * (HX x y - Aₓ (rV y)) +
              s / T * (HY x y - (Aₓ (rV y) + T * Bₓ (rV y))) + φ s y) =
            fun y => (1 - s / T) * HX x y + s / T * HY x y + Φ s y :=
          funext (heq s x)
        have hf' : ⇑(f s) = Φ s := hf s hs
        rw [he]
        obtain ⟨hk, ha⟩ := hp.2.2.2 s hs
        have hz := congrArg (fun D : Form E V 2 => D x ![v, J x w]) ha
        rw [canonicalFundamentalForm_apply _ hk.1, hk.1] at hz
        refine hz.trans ?_
        rw [levi_pair T s HX HY AV BV hA hB (Φ s)
          (by rw [← hf']; exact (f s).contMDiff)]
        change AV x ![v, J x w] + s * χV x ![v, J x w] +
          manifoldDdc J (f s) (f s).contMDiff x ![v, J x w] = _
        rw [manifoldDdc_eq_localDdc, hf']
      as_aux_lemma =>
        intro tar q πC ε' c' o' P' ρ'
        refine ⟨⟨Ψ, cΨ, ?_⟩, ?_, ?_⟩
        · obtain ⟨_, _, _, usc, bd, disc, hint, _, _, _, _, _, _, _, _, hlim', _⟩ := hΨ
          refine ⟨usc, bd, ?_, disc, k₀, hk₀, ?_⟩
          · intro x
            refine (hlim' x).1.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT (ht.1.trans ht.2)] with s hs
            exact congrFun (hf s hs) (iV x)
          let : MeasurableSpace Y := borel Y
          let : BorelSpace Y := ⟨rfl⟩
          let μ₀ := riemannianVolumeMeasure 𝓘(ℝ, E) Y k₀
          let err := fun u : V → ℝ =>
            let A := Function.extend (Subtype.val : Ω → Y) (fun x => u (iV x)) (0 : Y → ℝ)
            ∫ y, |A y - Ψ (q y)| ∂μ₀
          refine hint.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (ht.1.trans ht.2)] with s hs
          exact congrArg err (hf s hs)
        · refine ⟨hpc, _, U, hU, C₀, C₁, h₀, h₁, hR, hAres, hBres, ?_,
            f, ν, hf, hp, g, hg, hmove, k₀, hk₀, Ψ, hΨ, ?_⟩
          · rw [← hAres]
            exact hend
          intro μ' s hs heV
          have hder (y : V) :
              deriv (fun t => φ t y - Aₓ (rV y) - t * Bₓ (rV y)) s = ν s y := by
            apply HasDerivAt.deriv
            apply (hp.2.1 s hs y).congr_of_eventuallyEq
            filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht'
            exact (congrFun (hf t ht') y).symm
          simp only [hder] at heV
          obtain ⟨_, haff, _, _, _, _, _, pw, cw, _⟩ := hΨ
          exact witness_volume (k₀.restrictOpen Ω) (g s) (h s) iV hfor
            (hmove.2 s hs).2.2.1 μ' _ (ν s) (ν s).contMDiff.continuous heV
            cw pw (haff.2.2.2 s hs).2.2
        obtain ⟨hcπ, hcq, hqm, hcN, W, hW, hmem, hdW, hwc, H⟩ := htarget
        refine ⟨?_, hcπ, hcq, hqm, hcN, ?_⟩
        · apply (native_disc_marking_pointsource.{_, _, _, _, _, 0} h T).1 iV g
            Subtype.val πC hmove continuous_subtype_val hcπ
          have heq : (Subtype.val : V → Xc) ∘ iV =
              fun x => (⟨(pts x.val).val ≫ p₀, by
                rw [Category.assoc, ← Category.assoc p₀]; exact (pts x.val).property⟩ : Xc) :=
            funext fun x => Subtype.ext (hiV x)
          rw [heq]
          exact hstop
        intro I
        refine ⟨W, hW, hmem, hdW, hwc, ?_⟩
        intro ν A q₀ j₀
        obtain ⟨hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, hdlim⟩ := H
        have hsharp : nativeDiscPointPropagation A T :=
          enlarged_sharp g h T t₀ ht iV hfor hg hmove hunit
        have hdual : ∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
            let : LocallyCompactSpace V :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
            nativeDiscPointProbability (ν s) q₀ j₀ T (Q s) (ρ s) ∧
            nativeDiscPointDualGap (ν s) (ρ s) := by
          intro Q hQ s hS
          let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
          let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
          obtain ⟨_, _, hslice⟩ := hmove.1 s hS
          have : CompactSpace (UniformSpace.Completion V) := (hslice s ⟨le_rfl, hS.2⟩).2.1
          have hdq : DenseRange q₀ := hqm.surjective.denseRange.comp hdW hcq.1
          have prob := native_disc_marking_pointprobability (ν s) q₀ j₀ T (Q s) (ρ s) hdq
            ((hρ Q hQ).1 s hS).1
          exact ⟨prob, native_disc_marking_pointdualgap (ν s) q₀ j₀ T (Q s) (ρ s) prob⟩
        refine ⟨hAflow, hlocal, hsharp, hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, hdual, ?_⟩
        let : PreconnectedSpace Z := e₀.surjective.denseRange.preconnectedSpace e₀.continuous
        let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
        let : PseudoMetricSpace Z := g₀.toPseudoMetricSpace
        obtain ⟨htrace, hfull⟩ := hdlim
        have hint := native_disc_marking_pointmaximal p₀ π (fun x : Ω => m x.val) z iV
          W Z (fun x => congrArg (fun a : Sℂ ⟶ X => a (IsLocalRing.closedPoint ℂ)) (hiV x))
          hreach.2.2.2.2 hmem e₀ e₀.surjective hj₀
        obtain ⟨R, hR⟩ := hex
        have hgap := native_disc_marking_pointgaporder A T (ht.1.trans ht.2) hsharp hmove.1
          ν ρ R hR (hρ R hR).2 (fun s hs' => (hdual R hR s hs').2)
          (fun z : Z => (z : UniformSpace.Completion Z)) _ hfull.1
        refine ⟨htrace, hfull, hgap, hint, ?_, ?_⟩
        · let O : X.Opens := ⟨{x | ∃ D : X.Opens, x ∈ D ∧ IsIso (p₀ ∣_ D)}, by
            apply isOpen_iff_mem_nhds.mpr
            rintro x ⟨D, hx, hd⟩
            exact mem_of_superset (D.isOpen.mem_nhds hx) fun _ hy => ⟨D, hy, hd⟩⟩
          have hinj : Function.Injective rV := fun _ _ h => Subtype.ext (Subtype.ext h)
          have : Nonempty Z := hW.map e₀
          obtain ⟨O', hopen, hsub, hdens, hpre, hsig, k, hjet', hu, hm, hret⟩ :=
            (native_disc_iso_marking_pointisopositive.{uChart, 0, uChart, 0, 0}).2
              d t π i i'₀ s' hi hi' rV hinj hr hreg aY PY hy' BV hB O Z hint
              h T t₀ ht hAflow hk hlocal g₀ (fun x : V => πC x.val) _
              (hcπ.1.comp continuous_subtype_val) ht₀ ⟨hfull.1, hgap⟩
          exact ⟨O', hopen, hsub, hdens, hpre, k, hjet', hu, ⟨hm.1, hret⟩, hm⟩
        let X₁ := UniformSpace.Completion Z
        have hcx : CompactSpace X₁ := hfull.1.choose.symm.compactSpace
        have hnx : Nonempty X₁ := Nonempty.map (fun x : W => (e₀ x : X₁)) hW
        have hq₀ (x : Ω) : πC (iV x).val = q x.val :=
          congrArg tar.symm (Subtype.ext (by
            change rV (iV x) ≫ π = _
            exact (congrArg (fun f => f ≫ π) (hiV x)).trans
              (Category.assoc (pts x.val).val p₀ π)))
        have hall := native_disc_marking_pointmarked (fun z : Z => (z : X₁))
          _ h T (fun x : V => πC x.val) _ hfull.1
          (fun mark hmark =>
            hlift W hmem iV h Z e₀ g₀ (fun x : V => πC x.val) hs hg hmove hj₀ ht₀
              (hcπ.1.comp continuous_subtype_val) hq₀ mark
              (fun x => (hmark (e₀ x)).trans (htrace x)))
        obtain ⟨e₁, he₁, hu₁, hj⟩ := hall
        refine ⟨hcx, hnx, e₁, he₁, hu₁, hj, ?_⟩
        intro P hP s hs'
        have hdq : DenseRange q₀ := hqm.surjective.denseRange.comp hdW hcq.1
        let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
        have htest := MMPCheck.smooth_sources S A T s hs' hflow hvar (hsmth s hs')
          iV hfor hprin hg q₀ (Subtype.val : W → Ω) hdq P hP (ρ s) ((hρ P hP).1 s hs').1
        obtain ⟨htr, hgrad⟩ :=
          (native_disc_iso_marking_pointuniformtrace.{uChart, uResolution}).2
            S A T iV hfor hg hmove hflow hvar (fun x : V => πC x.val) e₁ _ q₀ j₀ hj hdq
            (fun x => hq₀ x.val)
            P hP s hs' (ν s) (ρ s) ((hρ P hP).1 s hs').1
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
        let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
        exact ⟨native_disc_marking_pointallrows (ν s) _ T (P s) (ρ s) htr, htest, hgrad⟩

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end
