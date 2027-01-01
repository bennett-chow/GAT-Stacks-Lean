/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming application.
-/
import LocalIncomingInputs
import SharpRowInputs
import PatchInputs
import FiniteRatioInputs

/-! # The incoming application with single-patch initial tests

Use the actual resolution, finite ratios on both projective spaces,
coordinate lengths in the prescribed Cartier metric, and the weak
initial current paired with compact tests in one affine patch at a time.
The distance formula concerns every pair of target labels.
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

universe uChart uCover uFrame

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck AlgebraicGeometry.AffineComplexCoordinates

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

-- The two nested restrictions live inside the quantifiers over both covers.
set_option maxRecDepth 2048 in
set_option maxHeartbeats 8000000 in
-- Elaborate the chart and measure instances across both nested open restrictions.
/-- The regular locus is the original subtype. The density condition uses
the coordinate vector in the given complex fiber. All conclusions after
the correction use the same volume and scalar. -/
def _root_.MMPCheck.ProjectiveIncoming : Prop :=
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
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
      let δ := ExceptionalIndex p₀
      letI : Fintype δ := exceptionalFintype p₀
      let Ω := nativeDiscPointDomain p₀ m
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ _ : AlgebraicGeometry.Smooth (p' ≫ s'),
      (∃ U : X.Opens, Nonempty U ∧ IsIso (p₀ ∣_ U)) →
      PrimeCrossingProducts p₀ →
      let z₀ := exceptionalPrime p₀
      ∃ D₀ : δ → M.Opens,
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) ∧
      ∀ _ : (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)),
      ∃ e : X.functionField ≃+* M.functionField,
      ∃ he : respects_stalks p₀ e,
      (∀ f : X.functionField ≃+* M.functionField, respects_stalks p₀ f → f = e) ∧
      letI : Algebra ℂ X.functionField :=
        ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
      (∃ volStar : ⋀[X.functionField]^(Module.finrank ℂ E)
        (KaehlerDifferential ℂ X.functionField), volStar ≠ 0) ∧
      ∀ α : δ → ℝ,
      (∃ (Q₀ : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
        (KaehlerDifferential ℂ X.functionField)) (a : ℕ),
        IntegerOrders p₀ (π ≫ s') z₀ α e Q₀ a) →
      ∀ vol₀ : ⋀[X.functionField]^(Module.finrank ℂ E) (KaehlerDifferential ℂ X.functionField),
      vol₀ ≠ 0 →
      ∃ Q : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
        (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) Q = vol₀ ∧
      ∃ (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ),
      IsCanonicalDivisorOf (π ≫ s') (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX ∧
      IsCanonicalDivisorOf (p₀ ≫ π ≫ s') e (field_pullback_constants p₀ (π ≫ s') e he) Q KM ∧
      (∀ i, -1 < α i) ∧
      (∃ b : ℕ, 0 < b ∧ ∀ x : X, ∃ d, LocalEquation (fun y => (b : ℤ) * KX y) x d) ∧
      ∀ _ : (∃ W : X'.Opens, Nonempty W ∧ IsIso (π ∣_ W)),
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∃ G₀ : X'.Opens, Nonempty G₀ ∧ IsIso (π ∣_ G₀) ∧
      IsIso (p₀ ∣_ π ⁻¹ᵁ G₀) ∧ IsIso (p' ∣_ G₀) ∧
      (∀ x : Xc, π (underlyingPoint (π ≫ s') x) ∈ G₀ →
        IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s') x))) ∧
      (∀ y : N, underlyingPoint s' y ∈ G₀ →
        IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y,
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (d + 1) → ℂ),
      ∃ hf : Topology.IsClosedEmbedding f,
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (d + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
      ∃ f' : OverPoint s' → Projectivization ℂ (Fin (t + 1) → ℂ),
      Topology.IsClosedEmbedding f' ∧
      (∀ (y : OverPoint s') (P : MvPolynomial (Fin (t + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i' (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f' y).rep P = 0)) ∧
      ∀ {ι η : Type uCover} (U₁ : ι → Set Xc) (P₁ : ι → Xc → ℝ)
        (U₂ : η → Set N) (P₂ : η → N → ℝ),
      FiniteRatioInput.RatioCover (fun y => (f y).rep) U₁ P₁ →
      FiniteRatioInput.RatioCover (fun y => (f' y).rep) U₂ P₂ →
      ∃ (A : KahlerCover (fun y => (f y).rep) ι) (B₀ : KahlerCover (fun y => (f' y).rep) η),
        A.domain = U₁ ∧ A.potential = P₁ ∧ B₀.domain = U₂ ∧ B₀.potential = P₂ ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        nativeDiscPointCompatible d i E rV ∧
        nativeDiscPointStalkJets (π ≫ s') E rV ∧
        ∃ _ : SigmaCompactSpace V, ∃ _ : T2Space V, ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        nativeDiscPointForward E iV ∧
      nativeDiscPointCompatible r j E (fun y : Y => (pts y).val) ∧ ConnectedSpace Y ∧
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) ∧
      (∀ y, y ∈ Ω ↔ ∀ i, m y ∈ D₀ i) ∧
      nativeDiscPrincipalRange E (range iV) ∧
      let inc := (Subtype.val : V → Xc)
      let projV := complexPointMap (π ≫ s') s' π rfl ∘ inc
      ∃ AV BV : Form E V 2, ModelsCover A inc AV ∧ ModelsCover B₀ projV BV ∧
        (∀ A₁ : Form E V 2, ModelsCover A inc A₁ → A₁ = AV) ∧
        (∀ B₁ : Form E V 2, ModelsCover B₀ projV B₁ → B₁ = BV) ∧
      AnalyticGerms E (fun y => (f y).rep) inc ∧
      let Z := {y : N // IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))}
      IsOpen {y : N | IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))} ∧
      ∃ _ : ChartedSpace E Z, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Z,
      ∃ _ : SigmaCompactSpace Z, ∃ _ : T2Space Z,
      let rZ := fun y : Z => y.val.val
      let incZ := (Subtype.val : Z → N)
      nativeDiscPointCompatible t i' E rZ ∧
      AnalyticGerms E (fun y => (f' y).rep) incZ ∧
      ∃ BZ : Form E Z 2, ModelsCover B₀ incZ BZ ∧
      (∀ B₁ : Form E Z 2, ModelsCover B₀ incZ B₁ → B₁ = BZ) ∧
      ∃ kZ : SmoothRiemannianMetric 𝓘(ℝ, E) Z,
      (∀ x v w, kZ.inner x v w = BZ x ![v, canonicalRealTangentJ x w]) ∧
      ∀ ℓ : ℕ, 0 < ℓ →
      let vK := fun x : X => (ℓ : ℤ) * KX x
      (∀ x : X, IsClosed {x} → ∃ d, LocalEquation vK x d) →
      (∃ (U : X → X.Opens) (d₀ : X → X.functionField), (∀ x, x ∈ U x) ∧ (∀ x, d₀ x ≠ 0) ∧
        ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = vK x) ∧
      ∃ P : AlgebraicCycle M ℤ, PullbackOrders p₀ e vK P ∧
        (∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z₀ j} (fun _ => α j) y) ∧
        (∀ j, ∀ d, LocalEquation vK (p₀ (z₀ j)) d →
          α j = (KM (z₀ j) : ℝ) - (Scheme.ord (e d) (z₀ j) : ℝ) / ℓ) ∧
      ∀ {κ : Type uFrame} (U : κ → X.Opens) (d₀ : κ → X.functionField)
        (_ : ∀ x : X, ∃ j, x ∈ U j) (_ : ∀ j, d₀ j ≠ 0),
      (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = vK x) →
      ∀ B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ h : ∀ q : Xc, CartierNorm vK q.val,
      (∀ j (y : Xc), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        ∃ a, (f y).rep a ≠ 0 ∧ ∃ H : ({i // i ≠ a} → ℂ) → ℝ,
          (∀ᶠ z in 𝓝 (affineRatios a (f y).rep), ContDiffAt ℝ ∞ H z) ∧
          ∀ᶠ t in 𝓝 y, H (affineRatios a (f t).rep) = cartierNormValue (h t) (d₀ j)) →
      letI : MeasurableSpace V := borel V
      let S := metricWeights (π ≫ s') vK d₀ h
      let volume := HermitianVolume rV Q B ℓ U d₀ S
      ∀ C : ℝ, 0 < C →
      WeightTransitions (Subtype.val : Xc → _) U d₀ S ∧
      (∃! μ : Measure V, volume C μ) ∧
      (∀ v, (∃! ξ, LocalFrame.UnitCoordinate rV Q B ℓ vK v ξ) ∧
        ∀ ξ, LocalFrame.UnitCoordinate rV Q B ℓ vK v ξ →
          letI : Algebra (X.presheaf.stalk (z v)) ℂ := (nativeDiscPointEvaluation (rV v)).toAlgebra
          ∃! e : ℂ ≃ₗ[ℂ] LocalFrame.PointFiber vK (rV v), e 1 = ξ) ∧
      let N₀ := fun v : V => h (inc v)
      (∃! ν : Measure V, LocalFrame.FrameLaw rV Q B ℓ N₀ C ν) ∧
      ∀ ν : Measure V, LocalFrame.FrameLaw rV Q B ℓ N₀ C ν →
      volume C ν ∧ (∀ χ : Form E V 2, FrameSlope rV U S ℓ χ ↔ DensitySlope ν B χ) ∧
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T) (A' χ' : Form E V 2),
      let L := ambientDdc (F := E) (Subtype.val : Xc → _) f hf rV
      L.mkQ AV = L.mkQ A' → L.mkQ BV = L.mkQ A' + T • L.mkQ χ' →
      FrameSlope rV U S ℓ χ' →
      ∀ (φ₀ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
        (u₀ : Xc → ℝ),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun a : ℝ × V => φ₀ a.1 a.2) (Ioo 0 T ×ˢ univ) →
      (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ₀ s x| ≤ L) →
      (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
        canonicalFundamentalForm (g s) = A' + s • χ' +
          manifoldDdc (canonicalRealTangentJ (E := E) (M := V)) (φ₀ s) (φ₀ s).contMDiff) →
      (∀ s ∈ Ioo 0 T, LocalFrame.UnitSpeed rV Q B ℓ N₀ C (g s)
        (fun v => deriv (fun a => φ₀ a v) s)) →
      UpperSemicontinuous u₀ → (∃ L, ∀ y, |u₀ y| ≤ L) →
      (let : SecondCountableTopology V := ChartedSpace.secondCountable_of_sigmaCompact E V
       let m₀ := Module.finrank ℂ E
       ∃ q : ℕ, ∃ b : Module.Basis (Fin (m₀ * 2)) ℝ E, ∃ hm : q + 2 = m₀ * 2,
         PatchAttainment (fun y => (f y).rep) inc b hm A' χ' φ₀ u₀) →
      AmbientSolution (fun y => (f y).rep) inc T A' χ' ν φ₀ g (u₀ ∘ inc) ∧
      ∃ (a b : C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (h' : ∀ q : Xc, CartierNorm vK q.val),
      (∃ a₀ b₀ : (Sℂ ⟶ X) → ℝ,
        (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (a₀ ∘ Subtype.val)) ∧
        (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (b₀ ∘ Subtype.val)) ∧
        ⇑a = a₀ ∘ rV ∧ ⇑b = b₀ ∘ rV ∧ (∀ q, h' q = gaugeNorm ℓ (b₀ q.val) (h q)) ∧
        let J := canonicalRealTangentJ (E := E) (M := V)
        AV = A' + manifoldDdc J a a.contMDiff ∧
        BV = A' + T • χ' + manifoldDdc J (a + T • b) (a + T • b).contMDiff) ∧
      (∀ j (y : Xc), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        AmbientSmoothGerm (fun t => (f t).rep) y (fun t => cartierNormValue (h' t) (d₀ j))) ∧
      let μ := gaugeVolume ν b
      let φ := gaugePotential a b φ₀
      let u := fun x => u₀ (inc x) - a x
      HermitianVolume rV Q B ℓ U d₀ (metricWeights (π ≫ s') vK d₀ h') C μ ∧
      DensitySlope μ B (T⁻¹ • (BV - AV)) ∧
      AmbientSolution (fun y => (f y).rep) inc T AV (T⁻¹ • (BV - AV)) μ φ g u ∧
      RegularMeasureSolution T AV BV μ φ g u ∧
      (∀ s ∈ Ioo 0 T, RegularSolution T s AV BV μ φ g u) ∧
      let πC := fun x : Xc => (⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩ : N)
      let q := fun y => (⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩ : N)
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧
      (∀ x : Ω, q x.val = πC (iV x).val) ∧
      let J := fun (p : Y) (z : E) => B₀.atCenter (q p) (q ((chartAt E p).symm z))
      ∃ H₁ : Y → E → ℝ, (∀ p, H₁ p =ᶠ[𝓝 (chartAt E p p)] J p) ∧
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
             IsSolutionOn ({ base.metric := g } : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I) ∧
               nativeDiscPointSource g T inc πC ∧ PrescribedHeat hτ g inc πC ι l ∧
                 ∃ ρ D, CommonHeat hτ g inc πC ρ D ∧
               SharpRows T g ρ D ∧
               (∀ σ, TerminalRows hτ g (πC ∘ inc) σ → SharpRows T g σ D) ∧
               MarkedTarget T g inc πC ι l D ∧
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
                PrescribedHeat hτ g inc πC
                  (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) ∧
                MarkedTarget T g inc πC
                  (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) D ∧
                ∀ (eO : UniformSpace.Completion O ≃ₜ N) (_ : ∀ x : O, eO (ι x) = l x)
                  (eG : C₀ ≃ₜ N) (_ : ∀ x : S₀, eG (x : C₀) = x.val),
                ∃! u : UniformSpace.Completion O ≃ᵢ C₀, ∀ y, eG (u y) = eO y) ∧
            MarkedWitness Ω n α (fun y i => m y ∈ D₀ i)
              (fun x => ∃ G : X'.Opens, π (p₀ (m x.val)) ∈ G ∧ IsIso (π ∣_ G))
              q H₁ iV AV BV T τ g (fun s y => φ s y) W O k ∧
              letI : MeasurableSpace N := borel N
              let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
              let ι := fun x : W => q x.val.val
              let i := fun x : W => iV x
              MeasurableEmbedding ι ∧
              (∃ G : X'.Opens, Nonempty G ∧
                ∀ y : N, underlyingPoint s' y ∈ G → ∃ x : W, ι x = y) ∧
              ∃ Ψ : N → ℝ, Continuous Ψ ∧
              MarkedTrace Ω q J iV T (fun s y => φ s y) Ψ ∧
              (∀ x : Ω, Tendsto (fun s => φ s (iV x)) (𝓝[<] T) (𝓝 (Ψ (q x.val)))) ∧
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
                  HasHigherDensity ((F • riemannianVolumeMeasure 𝓘(ℝ, E) W kT).map ι) θ

end DifferentialGeometry.PDE.RicciFlow
end
