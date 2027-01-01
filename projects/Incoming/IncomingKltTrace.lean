/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted geometric specialization of the higher-dimensional application.
-/
import IncomingAffineTrace
import MetricCycles
import TraceGerm
import RationalTop
import RegularTarget
import TransverseExceptionalSet
import AmbientCoverForm
import AmbientHolomorphic
import AmbientProjectiveCover
import AtlasLines
import ModelPullback
import ImmersionGerms

/-! # Incoming distance and trace from the resolution and ambient forms

Use the full reduced exceptional locus. Keep the same discrepancies
when the metric is given with a different Cartier multiple or rational
form. Identify the closed forms in every supplied patch and use
the actual centered potentials on the target for the disc tests.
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

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

-- The two nested restrictions live inside the quantifiers over both covers.
set_option maxRecDepth 2048 in
set_option maxHeartbeats 8000000 in
-- The resolution, three manifolds and metric presentation share dependent data.
/-- The prescribed affine family on the labelled regular locus in
complex dimension at least two. All admissible terminal opens share
one heat distance. The normalized trace uses the supplied potentials. -/
theorem _root_.MMPCheck.incoming_klt_trace :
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
      ExceptionalCrossings p₀ →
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
        ResolutionDiscrepancies p₀ (π ≫ s') z₀ α e he Q₀ a) →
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
      ∀ {ι η : Type*} (A : KahlerCover (fun y => (f y).rep) ι)
        (B₀ : KahlerCover (fun y => (f' y).rep) η),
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
      let projR := complexPointMap (π ≫ s') s' π rfl ∘ lab
      ModelsCover A lab AR ∧ ModelsCover B₀ projR BR ∧
      (∀ A₁ : Form E R 2, ModelsCover A lab A₁ → A₁ = AR) ∧
      (∀ B₁ : Form E R 2, ModelsCover B₀ projR B₁ → B₁ = BR) ∧
      AV = DifferentialForm.pullback b b.contMDiff AR ∧
      BV = DifferentialForm.pullback b b.contMDiff BR ∧
      ∀ ℓ : ℕ, 0 < ℓ →
      let vK := fun x : X => (ℓ : ℤ) * KX x
      (∀ x : X, ∃ d, LocalEquation vK x d) →
      (∃ (U : X → X.Opens) (d₀ : X → X.functionField), (∀ x, x ∈ U x) ∧ (∀ x, d₀ x ≠ 0) ∧
        ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = vK x) ∧
      ∃ P : AlgebraicCycle M ℤ, PullbackOrders p₀ e vK P ∧
        (∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z₀ j} (fun _ => α j) y) ∧
        (∀ j, ∀ d, LocalEquation vK (p₀ (z₀ j)) d →
          α j = (KM (z₀ j) : ℝ) - (Scheme.ord (e d) (z₀ j) : ℝ) / ℓ) ∧
      ∀ {κ : Type*} (U : κ → X.Opens) (d₀ : κ → X.functionField)
        (_ : ∀ x : X, ∃ j, x ∈ U j) (_ : ∀ j, d₀ j ≠ 0),
      (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = vK x) →
      ∀ B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ h : ∀ q : Xc, CartierNorm vK q.val,
      (∀ j (y : Xc), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        AmbientSmoothGerm (fun t => (f t).rep) y (fun t => cartierNormValue (h t) (d₀ j))) →
      letI : MeasurableSpace V := borel V
      letI : MeasurableSpace R := borel R
      let S := metricWeights (π ≫ s') vK d₀ h
      let volR := HermitianVolume (Subtype.val ∘ lab) Q B ℓ U d₀ S
      ∀ C : ℝ, 0 < C →
      WeightTransitions (Subtype.val : Xc → _) U d₀ S ∧
      (∃! ν : Measure R, volR C ν) ∧
      ∀ ν : Measure R, volR C ν →
      let L := ambientDdc (F := E) (Subtype.val : Xc → _) f hf (Subtype.val ∘ lab)
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T) (A' χ' : Form E R 2),
      L.mkQ AR = L.mkQ A' → L.mkQ BR = L.mkQ A' + T • L.mkQ χ' →
      DensitySlope ν B χ' →
      ∃ (a₁ b₁ : C^∞⟮𝓘(ℝ, E), R; ℝ⟯) (h' : ∀ q : Xc, CartierNorm vK q.val),
      (∃ a₀ b₀ : (Sℂ ⟶ X) → ℝ,
        (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (a₀ ∘ Subtype.val)) ∧
        (∀ y, AmbientSmoothGerm (fun t => (f t).rep) y (b₀ ∘ Subtype.val)) ∧
        ⇑a₁ = a₀ ∘ (Subtype.val ∘ lab) ∧ ⇑b₁ = b₀ ∘ (Subtype.val ∘ lab) ∧
        (∀ q, h' q = gaugeNorm ℓ (b₀ q.val) (h q)) ∧
        let J := canonicalRealTangentJ (E := E) (M := R)
        AR = A' + manifoldDdc J a₁ a₁.contMDiff ∧
        BR = A' + T • χ' + manifoldDdc J (a₁ + T • b₁) (a₁ + T • b₁).contMDiff) ∧
      let S' := metricWeights (π ≫ s') vK d₀ h'
      let ν' := gaugeVolume ν b₁
      WeightTransitions (Subtype.val : Xc → _) U d₀ S' ∧
      HermitianVolume (Subtype.val ∘ lab) Q B ℓ U d₀ S' C ν' ∧
      DensitySlope ν' B (T⁻¹ • (BR - AR)) ∧
      ∀ (Φ : ℝ → C^∞⟮𝓘(ℝ, E), R; ℝ⟯) (gR : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) R)
        (u : R → ℝ), AmbientSolution (fun y => (f y).rep) lab T A' χ' ν Φ gR u →
      let φR := gaugePotential a₁ b₁ Φ
      let uR := fun x => u x - a₁ x
      RegularMeasureSolution T AR BR ν' φR gR uR ∧
      let μ := ν'.map b.symm
      let φ := fun s => (⟨φR s ∘ b, (φR s).contMDiff.comp b.contMDiff⟩ : C^∞⟮𝓘(ℝ, E), V; ℝ⟯)
      let g := fun s => Diffeomorph.pullbackMetricCross (gR s) b
      DensitySlope μ B (T⁻¹ • (BV - AV)) ∧ RegularMeasureSolution T AV BV μ φ g (uR ∘ b) ∧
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
              q H₁ iV AV BV T τ g (fun s y => φR s (b y)) W O k ∧
              letI : MeasurableSpace N := borel N
              let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
              let ι := fun x : W => q x.val.val
              let i := fun x : W => iV x
              MeasurableEmbedding ι ∧
              (∃ G : X'.Opens, Nonempty G ∧
                ∀ y : N, underlyingPoint s' y ∈ G → ∃ x : W, ι x = y) ∧
              ∃ Ψ : N → ℝ, Continuous Ψ ∧
              MarkedTrace Ω q J (b ∘ iV) T (fun s y => φR s y) Ψ ∧
              (∀ x : Ω, Tendsto (fun s => Φ s (b (iV x))) (𝓝[<] T)
                (𝓝 (Ψ (q x.val) + a₁ (b (iV x)) + T * b₁ (b (iV x))))) ∧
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
  intro d r t 𝒢 ℬ 𝒞 M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  let N := ptsℂ s'
  let Y := ptsℂ (p' ≫ s')
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_affine_trace.{uChart} d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ Ω E _ _ _ _ n hn hd sm ho hc z₀
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  have : IsProper (p₀ ≫ π ≫ s') := by rw [← Category.assoc]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (π ≫ s')
  have heq : p₀ ≫ π ≫ s' = p' ≫ s' := (Category.assoc p₀ π s').symm
  have res := (smooth_resolution_iff p₀ (p' ≫ s') (π ≫ s') heq ho n hd).mp hc
  obtain ⟨D₀, hD, hz, hr, hparam⟩ :=
    crossing_resolution p₀ (p' ≫ s') (π ≫ s') heq z₀ n hd res
  refine ⟨D₀, hz, ?_⟩
  intro hnX
  let : Fintype δ := exceptionalFintype p₀
  obtain ⟨e, he, hu⟩ := resolution_field res
  refine ⟨e, he, hu, ?_⟩
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
  have hd' : Order.krullDim X = ↑(Module.finrank ℂ E) := by rw [hn]; simpa using hd
  refine ⟨nonzero_rational_top (π ≫ s') _ hd', ?_⟩
  intro α klt vol₀ hvol₀
  obtain ⟨hfin, hdim⟩ := rational_rank (π ≫ s') (n + 2) hd
  have hw : ∃ Q : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
      (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) Q = vol₀ := by
    revert hvol₀ vol₀
    rw [hn]
    exact top_frame hdim
  obtain ⟨Q, hQ⟩ := hw
  obtain ⟨KX, KM, hKX, hKM, hα, hcart, hindex⟩ :=
    metric_cycles (π ≫ s') res (fun i => (hz i).1) hnX e he α klt Q
  refine ⟨Q, hQ, KX, KM, hKX, hKM, hα, hcart, ?_⟩
  intro hπ htgt
  obtain ⟨cY, hY, H⟩ := H α D₀ (fun y => hD (m y)) n hn hd z₀ res.distinct hz hr
    (fun x hx => (hparam x hx).2) hα hπ htgt
  obtain ⟨U₀, hu₀, hiso⟩ := hπ
  obtain ⟨G₀, hn₀, _, hπ₀, hp₀, hcp, hx₀⟩ :=
    regular_target p₀ π (π ≫ s') hr res.nonempty U₀ hu₀ hiso
  refine ⟨G₀, hn₀, hπ₀, hp₀, hcp, hx₀, regular_on_target π s' G₀ hx₀, cY, hY, ?_⟩
  obtain ⟨f, aX, hf, hl, HX⟩ := cover_projective_atlas (π ≫ s') i hi
  obtain ⟨f', aY, hf', hl', HY⟩ := cover_projective_atlas s' i' ht
  refine ⟨f, hf, hl, f', hf', hl', ?_⟩
  intro ι η A B₀
  obtain ⟨PX, hpx, hx⟩ := HX A
  obtain ⟨PY, hpy, hy⟩ := HY B₀
  obtain ⟨e', he', H⟩ := H hnX aX PX aY PY hpx hpy
  have eqe := hu e' he'
  subst e'
  intro V
  obtain ⟨op, cV, hV, H⟩ := H
  refine ⟨op, cV, hV, ?_⟩
  intro rV z
  obtain ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, H⟩ := H
  refine ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, ?_⟩
  obtain ⟨compat, hcy, hΩ, hΩm, hprin, AV, BV, hA, hB, f₁, _, hl₁, H⟩ := H
  refine ⟨compat, hcy, hΩ, hΩm, hprin, ?_⟩
  intro inc projV
  have eq := atlas_lines_unique (π ≫ s') i f₁ f hl₁ hl
  subst f₁
  have hinc : Continuous inc := continuous_subtype_val
  have hq : Continuous projV :=
    (ordinary_projective_morphism (π ≫ s') s' π rfl i i' hi ht).comp hinc
  have germs := ambient_pair_germs s' π i i' hi ht aX aY PX PY
    A.atCenter B₀.atCenter hx hy inc hinc
  have ha : ModelsCover A inc AV := by
    refine cover_form A inc hinc ?_ ?_
    · intro x g hg
      exact ambient_holomorphic (π ≫ s') (𝟙 X) i hi f hl rV hc.1 inc
        (fun y => (Category.comp_id (rV y)).symm) hinc hg
    exact ambient_model_germ hA (fun x => (germs x).1)
  have hb : ModelsCover B₀ projV BV := by
    refine cover_form B₀ projV hq ?_ ?_
    · intro x g hg
      exact ambient_holomorphic s' π i' ht f' hl' rV hc.1 projV (fun _ => rfl) hq hg
    exact ambient_model_germ hB (fun x => (germs x).2)
  have hgV : AnalyticGerms E (fun y => (f y).rep) inc :=
    (analytic_germs_iff_immersion (π ≫ s') i hi f hf hl inc).mpr ⟨hinc, hc.2.1⟩
  refine ⟨AV, BV, ha, hb, fun _ h => cover_form_unique hinc h ha,
    fun _ h => cover_form_unique hq h hb, hgV, ?_⟩
  intro Z
  obtain ⟨opZ, cZ, hZ, hsZ, htZ, H⟩ := H
  refine ⟨opZ, cZ, hZ, hsZ, htZ, ?_⟩
  intro rZ incZ
  obtain ⟨hcZ, BZ, hBZ, kZ, hkZ, H⟩ := H
  have hincZ : Continuous incZ := continuous_subtype_val
  have hgZ : AnalyticGerms E (fun y => (f' y).rep) incZ :=
    (analytic_germs_iff_immersion s' i' ht f' hf' hl' incZ).mpr ⟨hincZ, hcZ.2.1⟩
  have hcovZ : ModelsCover B₀ incZ BZ := by
    refine cover_form B₀ incZ hincZ ?_ (ambient_model_germ hBZ ?_)
    · intro x g hg
      exact ambient_holomorphic s' (𝟙 X') i' ht f' hl' rZ hcZ.1 incZ
        (fun y => (Category.comp_id (rZ y)).symm) hincZ hg
    intro y
    filter_upwards [hincZ.continuousAt.eventually (hy (incZ y))] with z hz
    exact hz.2
  refine ⟨hcZ, hgZ, BZ, hcovZ, fun _ h => cover_form_unique hincZ h hcovZ, kZ, hkZ, ?_⟩
  intro R _ _ _ lab hp hrange hg
  obtain ⟨a, hlab, hR, hσ, hconR, b, hbc, hi', hab, ha', H⟩ := H lab hp hrange hg
  refine ⟨a, hlab, hR, hσ, hconR, b, hbc, hi', hab, ha', ?_⟩
  intro AR BR projR
  obtain ⟨_, _, eA, eB, H⟩ := H
  have hAR := models_cover_pullback b.symm hi' hinc ha
  have hBR := models_cover_pullback b.symm hi' hq hb
  have hincR : inc ∘ b.symm = lab := funext fun x => (congrArg inc (ha' x)).trans (hlab x)
  have hprR : projV ∘ b.symm = projR :=
    congrArg (fun l => complexPointMap (π ≫ s') s' π rfl ∘ l) hincR
  have hcont : Continuous lab := hincR ▸ (hinc.comp b.symm.continuous)
  have hcont' : Continuous projR := hprR ▸ (hq.comp b.symm.continuous)
  rw [hincR] at hAR
  rw [hprR] at hBR
  refine ⟨hAR, hBR, fun _ h => cover_form_unique hcont h hAR,
    fun _ h => cover_form_unique hcont' h hBR, eA, eB, ?_⟩
  intro ℓ hℓ vK hlK
  obtain ⟨P, hP, hdsc, hcoeff, hcharts⟩ := hindex ℓ hℓ hlK
  refine ⟨local_equation_cover vK hlK, P, hP, hdsc, hcoeff, ?_⟩
  intro κ U d₀ cover hd₀ hord B
  obtain ⟨ht₀, ep, ho⟩ := hcharts U d₀ cover hd₀ hord
  rw [← ep] at hdsc
  intro h hsm
  let : MeasurableSpace V := borel V
  let : MeasurableSpace R := borel R
  intro S volR C hC
  obtain ⟨twt, unique, H⟩ := H U d₀ cover hd₀ ht₀ ℓ hℓ KX KM ho hdsc Q hKX hKM B h hsm C hC
  refine ⟨twt, unique, ?_⟩
  intro ν hν L T τ hτ A' χ' eA' eB' hsl
  obtain ⟨a₁, b₁, h', corr, H⟩ := H ν hν T τ hτ A' χ' eA' eB' hsl
  refine ⟨a₁, b₁, h', corr, ?_⟩
  intro S' ν'
  obtain ⟨twt', hν', hsl', H⟩ := H
  refine ⟨twt', hν', hsl', ?_⟩
  intro Φ gR u sol φR uR
  obtain ⟨sol', H⟩ := H Φ gR u sol
  refine ⟨sol', ?_⟩
  intro μ φ g
  obtain ⟨sl, sv, H⟩ := H
  refine ⟨sl, sv, ?_⟩
  intro πC q
  obtain ⟨hcq, hquot, hsame, H⟩ := H
  refine ⟨hcq, hquot, hsame, ?_⟩
  intro J
  let c := fun p : Y => chartAt E p
  let H₁ := fun (p : Y) (z : E) => PY (q p).val
    (schemeRatios (p₀ ≫ π ≫ i') (aY (q p).val) (pts ((c p).symm z)).val)
  have hgerm (p : Y) : H₁ p =ᶠ[𝓝 (chartAt E p p)] J p := by
    have hp := mem_chart_source E p
    have hsym : Tendsto (c p).symm (𝓝 (c p p)) (𝓝 p) := by
      simpa only [ContinuousAt, (c p).left_inv hp] using
        (c p).continuousAt_symm ((c p).map_source hp)
    filter_upwards [hsym.eventually (hcq.1.continuousAt.eventually (hy (q p)))] with z hz
    have heval : schemeRatios (p₀ ≫ π ≫ i') (aY (q p).val) (pts ((c p).symm z)).val =
        schemeRatios i' (aY (q p).val) (q ((c p).symm z)).val := by
      rw [← Category.assoc]
      funext l
      let hv := MvPolynomial.isHomogeneous_X ℂ (σ := Fin (t + 1))
      exact atlas_patch (gradeℂ t) p' i' (pts ((c p).symm z)).val _
        (Away.isLocalizationElem (𝒜 := gradeℂ t) (hv (aY (q p).val)) (hv l))
    exact (congrArg (PY (q p).val) heval).trans hz.2
  refine ⟨H₁, hgerm, ?_⟩
  obtain ⟨hmap, W, hW, mem, dense, O, hO, hdo, pcO, k, heat, proper, mark, hdens⟩ := H
  refine ⟨hmap, W, hW, mem, dense, O, hO, hdo, pcO, k, heat, proper, mark, ?_⟩
  let : MeasurableSpace N := borel N
  intro _ ι ξ
  obtain ⟨hemb, hG, Ψ, hΨ, tr, rest⟩ := hdens
  exact ⟨hemb, hG, Ψ, hΨ, trace_germ tr hgerm, rest⟩

end DifferentialGeometry.PDE.RicciFlow
end
