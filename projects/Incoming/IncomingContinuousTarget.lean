/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted geometric specialization of the higher-dimensional application.
-/
import TargetRegularAtlas
import TargetRegularMetric
import ProjectiveReference
import TargetCover
import CanonicalTraceDensity

/-! # The continuous potential, marked heat limit and target volume

The continuous function is the same one used in the terminal tensor.
Use the entire regular target for the reference measure, independently
of the smaller open in the comparison. Only the two numerator measures
are defined by pushing from that smaller open.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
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

universe uChart

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck AlgebraicGeometry.AffineComplexCoordinates

set_option maxHeartbeats 5400000 in
-- Both atlases and both label maps depend on the actual projective points.
/-- The adapted measure and the terminal metric volume on the regular labels
have higher integrability against the specified ambient target volume. -/
theorem _root_.MMPCheck.incoming_continuous_target :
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
    ∃ _ : CompactSpace M,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := ordinaryTopology (p' ≫ s')
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y,
    T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    ConnectedSpace Xc ∧
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ y : Y, (∀ l, m y ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) →
      (∀ x : M, IsClosed {x} →
        let R := M.presheaf.stalk x
        ∃ a : {i // z₀ i ⤳ x} → IsLocalRing.maximalIdeal R,
          LinearIndependent (IsLocalRing.ResidueField R)
            (fun i => (IsLocalRing.maximalIdeal R).toCotangent (a i)) ∧
          ∀ i, ∀ hi : z₀ i ⤳ x, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
            (IsLocalRing.maximalIdeal (M.presheaf.stalk (z₀ i))) = Ideal.span {(a ⟨i, hi⟩ : R)}) →
      (∀ l, -1 < α l) → (∃ W : X'.Opens, Nonempty W ∧ IsIso (π ∣_ W)) →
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
      ∃ he : respects_stalks p₀ e,
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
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
      ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (d + 1) → ℂ),
      Topology.IsClosedEmbedding f ∧
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (d + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
      let Z := {y : N // IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))}
      IsOpen {y : N | IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))} ∧
      ∃ _ : ChartedSpace E Z, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Z,
      ∃ _ : SigmaCompactSpace Z, ∃ _ : T2Space Z,
      let rZ := fun y : Z => y.val.val
      let z' := fun y => rZ y (IsLocalRing.closedPoint ℂ)
      let ev' := fun y => nativeDiscPointEvaluation (rZ y)
      let K := fun x y => PY (rZ x) fun l => nativeDiscPatchEval 𝒞 i' z' ev'
        (v' (aY (rZ x))) (Away.isLocalizationElem (hv' (aY (rZ x))) (hv' l)) y
      nativeDiscPointCompatible t i' E rZ ∧
      ∃ BZ : Form E Z 2, nativeDiscPointModel K BZ ∧
      ∃ kZ : SmoothRiemannianMetric 𝓘(ℝ, E) Z,
      (∀ x v w, kZ.inner x v w = BZ x ![v, canonicalRealTangentJ x w]) ∧
      ∀ {κ : Type*} (U : κ → X.Opens) (d₀ : κ → X.functionField) (S : κ → (Sℂ ⟶ X) → ℝ)
        (cover : ∀ x : X, ∃ j, x ∈ U j) (hd₀ : ∀ j, d₀ j ≠ 0)
        (ht₀ : ∀ j k, ∀ x ∈ U j, x ∈ U k →
          ∃ u : X.presheaf.stalk x, IsUnit u ∧
            d₀ j = algebraMap (X.presheaf.stalk x) X.functionField u * d₀ k),
      (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        0 < S j y.val ∧ AmbientSmoothGerm (fun a => (f a).rep) y (S j ∘ Subtype.val)) →
      ∀ (ℓ : ℕ), 0 < ℓ → ∀ (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ),
      (∀ j, ∀ x ∈ U j, Scheme.ord (d₀ j) x = (ℓ : ℤ) * KX x) →
      (let P := (cartier_pullback_cycle p₀ e he U d₀ cover hd₀ ht₀).exists.choose
       ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z₀ j} (fun _ => α j) y) →
      let idx := Fin (Module.finrank ℂ E)
      letI : Algebra ℂ X.functionField :=
        ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
      ∀ Q : Module.Basis idx X.functionField (KaehlerDifferential ℂ X.functionField),
      IsCanonicalDivisorOf (π ≫ s') (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX →
      IsCanonicalDivisorOf (p₀ ≫ π ≫ s') e (field_pullback_constants p₀ (π ≫ s') e he) Q KM →
      ∀ B : Module.Basis idx ℂ E, WeightTransitions rV U d₀ S →
      letI : MeasurableSpace V := borel V
      ∀ C : ℝ, 0 < C →
      (∃! μ : Measure V, HermitianVolume rV Q B ℓ U d₀ S C μ) ∧
      ∀ μ : Measure V, HermitianVolume rV Q B ℓ U d₀ S C μ →
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T),
      DensitySlope μ B (T⁻¹ • (BV - AV)) →
      ∀ (φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (u : V → ℝ), RegularMeasureSolution T AV BV μ φ g u →
      let πC := fun x : Xc => (⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩ : N)
      let q := fun y => (⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩ : N)
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧
      (∀ x : Ω, q x.val = πC (iV x).val) ∧
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      let c := fun p : Y => chartAt E p
      let o := fun y => aY ((pts y).val ≫ p')
      let P₁ := fun y => PY ((pts y).val ≫ p')
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointConnectedMap πC ∧
      ∃ W : TopologicalSpace.Opens Ω, Nonempty W ∧
        (∀ x : Ω, x ∈ W ↔ ∃ U : X'.Opens, π (p₀ (m x.val)) ∈ U ∧ IsIso (π ∣_ U)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ O : TopologicalSpace.Opens V,
          (∀ x, x ∈ O ↔ ∃ U : X'.Opens, π (z x) ∈ U ∧ IsIso (π ∣_ U)) ∧
          Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ k,
            IncomingOnOpen hτ g π rV Subtype.val πC (fun x : W => πC (iV x.val).val)
              (fun x : W => iV x.val) O k ∧
            MarkedWitness Ω n α (fun y i => m y ∈ D₀ i)
              (fun x => ∃ G : X'.Opens, π (p₀ (m x.val)) ∈ G ∧ IsIso (π ∣_ G))
              q (fun p => P₁ p ∘ ρ p) iV AV BV T τ g (fun s y => φ s y) W O k ∧
              letI : MeasurableSpace N := borel N
              let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
              let ι := fun x : W => q x.val.val
              let i := fun x : W => iV x
              MeasurableEmbedding ι ∧
              (∃ G : X'.Opens, Nonempty G ∧
                ∀ y : N, underlyingPoint s' y ∈ G → ∃ x : W, ι x = y) ∧
              ∃ Ψ : N → ℝ, Continuous Ψ ∧
              MarkedTrace Ω q (fun p => P₁ p ∘ ρ p) iV T (fun s y => φ s y) Ψ ∧
              ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, CanonicalKahlerPotential.IsKahler h ∧
              ∃ mΩ : Ω → ℝ, adaptedVolume (h.restrictOpen Ω) mΩ = μ.comap iV ∧
              let kD := (h.restrictOpen Ω).restrictOpen W
              let mD := fun x : W => mΩ x
              let ψD := Ψ ∘ ι
              adaptedVolume kD mD = μ.comap i ∧
              (∃ p : ℝ, 1 < p ∧ Integrable (fun z => mD z ^ p)
                (riemannianVolumeMeasure 𝓘(ℝ, E) W kD)) ∧
              ∃ hin : ∀ x : W, i x ∈ O,
              let j := fun x : W => (⟨i x, hin x⟩ : O)
              ∃ hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV,
              let β := DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val
                (DifferentialForm.pullback iV hr BV)
              let σ := DifferentialForm.pullback (Subtype.val : W → Ω) contMDiff_subtype_val
                (DifferentialForm.pullback iV hr (T⁻¹ • (BV - AV)))
              ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ kT : SmoothRiemannianMetric 𝓘(ℝ, E) W,
                TerminalData kD kT mD ψD β σ T c C ∧
                ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ nativeDiscPointIsometry kT k j ∧
                ∃ kβ : SmoothRiemannianMetric 𝓘(ℝ, E) W,
                  (∀ x v w, kβ.inner x v w = β x ![v, canonicalRealTangentJ x w]) ∧
                  let F := ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ)
                  letI : MeasurableSpace Z := borel Z
                  let θ := (F • riemannianVolumeMeasure 𝓘(ℝ, E) Z kZ).map (Subtype.val : Z → N)
                  (F • riemannianVolumeMeasure 𝓘(ℝ, E) W kβ).map ι = θ ∧
                  HasHigherDensity ((μ.comap i).map ι) θ ∧
                  HasHigherDensity ((F • riemannianVolumeMeasure 𝓘(ℝ, E) W kT).map ι) θ := by
  intro d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv' M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  let Y := ptsℂ (p' ≫ s')
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    canonical_density_and_trace.{uChart} d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ _ α D₀ Ω hD E _ _ _ _ n hn hd z₀ inj hz hr ha hα hπ htgt
  obtain ⟨cY, hY, H⟩ := H α D₀ hD n hn hd z₀ inj hz hr ha hα hπ htgt
  refine ⟨cY, hY, ?_⟩
  intro hnX aX PX aY PY hpx hpy
  obtain ⟨e, he, H⟩ := H hnX aX PX aY PY hpx hpy
  refine ⟨e, he, ?_⟩
  intro V
  obtain ⟨op, cV, hV, H⟩ := H
  refine ⟨op, cV, hV, ?_⟩
  intro rV z ev
  obtain ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, H⟩ := H
  refine ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, ?_⟩
  intro Wx Wy HX HY
  obtain ⟨compat, hcy, hΩ, hΩm, hprin, AV, BV, hA, hB, f, hf, hl, H⟩ := H
  refine ⟨compat, hcy, hΩ, hΩm, hprin, AV, BV, hA, hB, f, hf, hl, ?_⟩
  intro Z
  have : LocallyOfFiniteType (π ≫ s') := embedding_finite_type _ ⟨d, i, inferInstance, hi⟩
  have : LocallyOfFiniteType s' := embedding_finite_type _ ⟨t, i', inferInstance, ht⟩
  have hdX : Order.krullDim X = ↑(Module.finrank ℂ E) := by rw [hn]; simpa using hd
  have hdZ := (target_dimension π s' hπ).trans hdX
  obtain ⟨opZ, cZ, hZ, hsZ, htZ, hcZ⟩ := target_regular_atlas E s' t i' ht hdZ
  refine ⟨opZ, cZ, hZ, hsZ, htZ, ?_⟩
  intro rZ z' ev' K
  have hinj : Function.Injective rZ := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hvZ : ∀ y, rZ y ≫ s' = 𝟙 _ := fun y => y.val.property
  obtain ⟨BZ, hBZ, kZ, hkZ⟩ := target_projective_metric t i' s' ht rZ hinj hvZ hcZ aY PY hpy
  refine ⟨hcZ, BZ, hBZ, kZ, hkZ, ?_⟩
  intro κ U d₀ S cover hd₀ ht₀ hS ℓ hℓ KX KM hord hdisc idx Q hKX hKM B twt C hC
  let : MeasurableSpace V := borel V
  obtain ⟨uniq, H⟩ := H U d₀ S cover hd₀ ht₀ hS ℓ hℓ KX KM hord hdisc Q hKX hKM B twt C hC
  refine ⟨uniq, ?_⟩
  intro μ hμ T τ hτ hχ φ g u sol πC q
  obtain ⟨hq, hquot, hsame, H⟩ := H μ hμ T τ hτ hχ φ g u sol
  refine ⟨hq, hquot, hsame, ?_⟩
  intro ε c o P₁ ρ
  obtain ⟨hmap, W, hW, mem, dense, O, hO, hdo, pcO, k, heat, mark, hdens⟩ := H
  refine ⟨hmap, W, hW, mem, dense, O, hO, hdo, pcO, k, heat, mark, ?_⟩
  let : MeasurableSpace (ptsℂ s') := borel _
  intro _ ι ξ
  have hG := target_cover p₀ π s' Ω W hΩ hW mem q hquot.surjective (fun _ => rfl)
  obtain ⟨emb, Ψ, cΨ, tr, h, hk, mΩ, had, had', pow, hin, hri, c₀, C₀, hc₀, hC₀, kT,
    term, hj₀, hiso, kβ, hkβ, both⟩ := hdens
  refine ⟨emb, hG, Ψ, cΨ, tr, h, hk, mΩ, had, had', pow, hin, hri, c₀, C₀, hc₀, hC₀, kT,
    term, hj₀, hiso, kβ, hkβ, ?_⟩
  have eq (x : W) : (ι x).val = rV (ξ x) ≫ π := congrArg Subtype.val (hsame x.val)
  have reg (x : W) : IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' (ι x))) := by
    change IsRegularLocalRing (X'.presheaf.stalk ((ι x).val (IsLocalRing.closedPoint ℂ)))
    rw [eq]
    exact target_stalk π (z (ξ x)) (ξ x).property ((hO _).mp (hin x))
  have hι : Continuous ι := hq.1.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hvol := projective_reference π p' s' t i' ht hdZ (fun y : Y => (pts y).val) compat.1
    Ω W ι hι emb.injective (fun _ => rfl) reg hG rV iV hfor.1 eq aY PY hcZ hB hBZ kβ kZ hkβ hkZ
  intro F θ
  refine ⟨hvol, ?_⟩
  have eθ : (F • riemannianVolumeMeasure 𝓘(ℝ, E) W kβ).map ι = θ := hvol
  rw [← eθ]
  exact both

end DifferentialGeometry.PDE.RicciFlow
end
