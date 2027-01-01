/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted geometric specialization of the higher-dimensional application.
-/
import IncomingRegularAtlas
import ChosenApplication
import ConstructedAtlas
import ChosenDense
import RegularTarget

/-! # All regular target opens for one normalized scalar solution

Choose the rows and their distance before the target open. The
completion of its actual restricted terminal metric has that same
distance on the given labels. The unique isometry to the completion
of the full regular isomorphism locus preserves every label.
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

set_option maxHeartbeats 6900000 in
-- Both atlases and both label maps depend on the actual projective points.
/-- The terminal completion and its realization of the heat distance
are independent of the choice of regular isomorphism open. -/
theorem _root_.MMPCheck.incoming_marked_opens :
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
      ∀ {R : Type} [TopologicalSpace R] [ChartedSpace E R] [IsManifold 𝓘(ℂ, E) ∞ R]
        (lab : R → Xc), Function.Injective lab →
      Set.range lab = {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} →
      AnalyticGerms E (fun y => (f y).rep) lab →
      ∃ a : R ≃ₜ V, (∀ x, (a x).val = lab x) ∧
      ∃ _ : T2Space R, ∃ _ : SigmaCompactSpace R, ∃ _ : ConnectedSpace R,
      ∃ b : V ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ R,
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ b ∧ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ b.symm ∧
      (∀ v, a (b v) = v) ∧ (∀ x, b.symm x = a x) ∧
      let AR := DifferentialForm.pullback b.symm b.symm.contMDiff AV
      let BR := DifferentialForm.pullback b.symm b.symm.contMDiff BV
      nativeDiscPointModel (fun x => HX (b.symm x) ∘ b.symm) AR ∧
      nativeDiscPointModel (fun x => HY (b.symm x) ∘ b.symm) BR ∧
      AV = DifferentialForm.pullback b b.contMDiff AR ∧
      BV = DifferentialForm.pullback b b.contMDiff BR ∧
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
      ∀ B : Module.Basis idx ℂ E, WeightTransitions (Subtype.val : Xc → _) U d₀ S →
      letI : MeasurableSpace V := borel V
      letI : MeasurableSpace R := borel R
      let volV := HermitianVolume rV Q B ℓ U d₀ S
      let volR := HermitianVolume (Subtype.val ∘ lab) Q B ℓ U d₀ S
      ∀ C : ℝ, 0 < C →
      (∃! μ : Measure V, volV C μ) ∧ (∃! ν : Measure R, volR C ν) ∧
      (∀ μ : Measure V, volV C μ ↔ volR C (μ.map b)) ∧
      (∀ ν : Measure R, volR C ν ↔ volV C (ν.map b.symm)) ∧
      ∀ ν : Measure R, volR C ν →
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T),
      DensitySlope ν B (T⁻¹ • (BR - AR)) →
      ∀ (φR : ℝ → C^∞⟮𝓘(ℝ, E), R; ℝ⟯) (gR : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) R)
        (uR : R → ℝ), RegularMeasureSolution T AR BR ν φR gR uR →
      let μ := ν.map b.symm
      let φ := fun s => (⟨φR s ∘ b, (φR s).contMDiff.comp b.contMDiff⟩ : C^∞⟮𝓘(ℝ, E), V; ℝ⟯)
      let g := fun s => Diffeomorph.pullbackMetricCross (gR s) b
      DensitySlope μ B (T⁻¹ • (BV - AV)) ∧ RegularMeasureSolution T AV BV μ φ g (uR ∘ b) ∧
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
            (let I := RealTimeInterval.openInterval 0 T τ hτ
             let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
             let : PseudoMetricSpace O := k.toPseudoMetricSpace
             let ι := fun x : O => (x : UniformSpace.Completion O)
             let l := fun x : O => πC x.val.val
             IsSolutionOn ({ base.metric := gR } : SolutionOn (I := 𝓘(ℝ, E)) (M := R) I) ∧
               nativeDiscPointSource gR T lab πC ∧ PrescribedHeat hτ gR lab πC ι l ∧
                 ∃ ρ D, CommonHeat hτ gR lab πC ρ D ∧
               MarkedTarget T gR lab πC ι l D ∧
               ∀ (G : X'.Opens) [Nonempty G] [IsIso (π ∣_ G)],
               (∀ x : Xc, π (underlyingPoint (π ≫ s') x) ∈ G →
                 IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s') x))) →
              (∀ y : N, underlyingPoint s' y ∈ G →
                IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))) ∧
              let S₀ := underlyingPoint s' ⁻¹' (G : Set X')
              Dense S₀ ∧ ∃ _ : ConnectedSpace S₀, ∃ _ : ChartedSpace E S₀,
              ∃ _ : IsManifold 𝓘(ℂ, E) ∞ S₀,
              nativeDiscPointCompatible t i' E (fun y : S₀ => y.val.val) ∧
              ∃ D₁ : TopologicalSpace.Opens O,
                (∀ x : O, x ∈ D₁ ↔ π (z x.val) ∈ G) ∧
                nativeDiscPointLimit (fun s => ((g s).restrictOpen O).restrictOpen D₁)
                  (k.restrictOpen D₁) T ∧
                ∃ b₀ : D₁ ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S₀, (∀ x, (b₀ x).val = πC x.val.val.val) ∧
                let a₀ : S₀ ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ D₁ :=
                  ⟨b₀.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex b₀.symm.contMDiff,
                    SchwarzPotential.contMDiff_real_of_complex b₀.contMDiff⟩
                let : T2Space S₀ := b₀.toHomeomorph.t2Space
                let g₀ := Diffeomorph.pullbackMetricCross (k.restrictOpen D₁) a₀
                let : LocallyCompactSpace S₀ :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace S₀ := g₀.toPseudoMetricSpace
                let C₀ := UniformSpace.Completion S₀
                ChosenHeat hτ g Subtype.val πC (fun x : W => πC (iV x.val).val)
                  (fun x : W => iV x.val) (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) ∧
                PrescribedHeat hτ gR lab πC
                  (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) ∧
                MarkedTarget T gR lab πC
                  (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) D ∧
                ∀ (eO : UniformSpace.Completion O ≃ₜ N) (_ : ∀ x : O, eO (ι x) = l x)
                  (eG : C₀ ≃ₜ N) (_ : ∀ x : S₀, eG (x : C₀) = x.val),
                ∃! u : UniformSpace.Completion O ≃ᵢ C₀, ∀ y, eG (u y) = eO y) ∧
            MarkedWitness Ω n α (fun y i => m y ∈ D₀ i)
              (fun x => ∃ G : X'.Opens, π (p₀ (m x.val)) ∈ G ∧ IsIso (π ∣_ G))
              q (fun p => P₁ p ∘ ρ p) iV AV BV T τ g (fun s y => φR s (b y)) W O k ∧
              letI : MeasurableSpace N := borel N
              let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
              let ι := fun x : W => q x.val.val
              let i := fun x : W => iV x
              MeasurableEmbedding ι ∧
              (∃ G : X'.Opens, Nonempty G ∧
                ∀ y : N, underlyingPoint s' y ∈ G → ∃ x : W, ι x = y) ∧
              ∃ Ψ : N → ℝ, Continuous Ψ ∧
              MarkedTrace Ω q (fun p => P₁ p ∘ ρ p) (b ∘ iV) T (fun s y => φR s y) Ψ ∧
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
  let N := ptsℂ s'
  let Y := ptsℂ (p' ≫ s')
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_regular_atlas.{uChart} d r t p₀ π i j i' s' ht hi hj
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
  obtain ⟨opZ, cZ, hZ, hsZ, htZ, H⟩ := H
  refine ⟨opZ, cZ, hZ, hsZ, htZ, ?_⟩
  intro rZ z' ev' K
  obtain ⟨hcZ, BZ, hBZ, kZ, hkZ, H⟩ := H
  refine ⟨hcZ, BZ, hBZ, kZ, hkZ, ?_⟩
  intro R _ _ _ lab hp hrange hg
  obtain ⟨a, hlab, hR, hσ, hconR, b, hb, hi', hab, ha, H⟩ := H lab hp hrange hg
  refine ⟨a, hlab, hR, hσ, hconR, b, hb, hi', hab, ha, ?_⟩
  intro AR BR
  obtain ⟨hAR, hBR, eA, eB, H⟩ := H
  refine ⟨hAR, hBR, eA, eB, ?_⟩
  intro κ U d₀ S cover hd₀ ht₀ hS ℓ hℓ KX KM hord hdisc idx Q hKX hKM B twt
  let : MeasurableSpace V := borel V
  let : MeasurableSpace R := borel R
  intro volV volR C hC
  obtain ⟨uniq, uniqR, hv, hv', H⟩ :=
    H U d₀ S cover hd₀ ht₀ hS ℓ hℓ KX KM hord hdisc Q hKX hKM B twt C hC
  refine ⟨uniq, uniqR, hv, hv', ?_⟩
  intro ν hν T τ hτ hχ φR gR uR sol μ φ g
  obtain ⟨sl, sv, H⟩ := H ν hν T τ hτ hχ φR gR uR sol
  refine ⟨sl, sv, ?_⟩
  intro πC q
  obtain ⟨hq, hquot, hsame, H⟩ := H
  refine ⟨hq, hquot, hsame, ?_⟩
  intro ε c o P₁ ρ
  obtain ⟨hmap, W, hW, mem, dense, O, ho, hdo, pcO, k, heat, proper, mark, hdens⟩ := H
  refine ⟨hmap, W, hW, mem, dense, O, ho, hdo, pcO, k, heat, ?_, mark, hdens⟩
  intro I _ _ ι l
  obtain ⟨flow, src, hfull, rows, D, com⟩ := proper
  have mO := com.2.2.2 _ _ hfull
  refine ⟨flow, src, hfull, rows, D, com, mO, ?_⟩
  intro G _ _ hreg
  refine ⟨regular_on_target π s' G hreg, ?_⟩
  intro S₀
  obtain ⟨hconn, cS, mS, hG⟩ :=
    @constructed_atlas E _ _ _ X X' _ _ π s' G _ _ hreg d t i _ i' _ hi ht cx tn hmap cV hV hc O ho
  have chosen : ∃ D₁ : TopologicalSpace.Opens O,
                (∀ x : O, x ∈ D₁ ↔ π (z x.val) ∈ G) ∧
                nativeDiscPointLimit (fun s => ((g s).restrictOpen O).restrictOpen D₁)
                  (k.restrictOpen D₁) T ∧
                ∃ b₀ : D₁ ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S₀, (∀ x, (b₀ x).val = πC x.val.val.val) ∧
                let a₀ : S₀ ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ D₁ :=
                  ⟨b₀.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex b₀.symm.contMDiff,
                    SchwarzPotential.contMDiff_real_of_complex b₀.contMDiff⟩
                let : T2Space S₀ := b₀.toHomeomorph.t2Space
                let g₀ := Diffeomorph.pullbackMetricCross (k.restrictOpen D₁) a₀
                let : LocallyCompactSpace S₀ :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace S₀ := g₀.toPseudoMetricSpace
                let C₀ := UniformSpace.Completion S₀
                ChosenHeat hτ g Subtype.val πC (fun x : W => πC (iV x.val).val)
                  (fun x : W => iV x.val) (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) :=
    @chosen_application E _ _ _ X X' π s' G _ hreg d t i _ i' _ cx tn hmap
      cV hV cS mS hconn hc hG.2.1 h₂ hs hcon O ho pcO k T τ hτ g W
      (fun x : W => πC (iV x.val).val) (fun x : W => iV x.val) heat
  obtain ⟨D₁, hD, hlim, b₀, hb₀, hheat⟩ := chosen
  refine ⟨?_, hconn, cS, mS, hG, D₁, hD, hlim, b₀, hb₀, ?_⟩
  · let a₀ : S₀ ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ D₁ :=
      ⟨b₀.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex b₀.symm.contMDiff,
        SchwarzPotential.contMDiff_real_of_complex b₀.contMDiff⟩
    let : T2Space S₀ := b₀.toHomeomorph.t2Space
    let g₀ := Diffeomorph.pullbackMetricCross (k.restrictOpen D₁) a₀
    let : LocallyCompactSpace S₀ := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
    let : PseudoMetricSpace S₀ := g₀.toPseudoMetricSpace
    exact chosen_label_dense UniformSpace.Completion.denseRange_coe hheat
  intro a₀ _ g₀ _ _ C₀
  have hpres := prescribed_atlas_heat b a ha gR hheat
  rw [show (Subtype.val : V → _) ∘ a = lab from funext hlab] at hpres
  have mG := com.2.2.2 _ _ hpres
  exact ⟨hheat, hpres, mG, marked_target_isometry mO mG⟩

end DifferentialGeometry.PDE.RicciFlow
end
