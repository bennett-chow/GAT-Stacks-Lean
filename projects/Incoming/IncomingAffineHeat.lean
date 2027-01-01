/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation for affine backgrounds.
-/
import IncomingCommonHeat
import AffineAdjustment

/-! # The incoming heat distance from endpoint classes

The first regular atlas supplies an actual instance of the labelled source.
The second comparison uses exactly the same labelled manifold, original
forms, metric family and measure normalization as in the scalar problem.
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

set_option maxHeartbeats 1600000 in
-- Unfold the geometric conclusion for the two choices of metric on the same fibers.
/-- Use arbitrary smooth affine representatives in the two prescribed
classes. Only the curvature and scalar law for the original measure are
assumed. The conclusions use the original metric and labels. -/
theorem _root_.MMPCheck.incoming_affine_heat :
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
      (∀ i, Order.coheight (z₀ i) = 1) ∧
      ∀ _ : (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)),
      (∃ U : X'.Opens, Nonempty U ∧ IsIso (π ∣_ U)) →
      ∃ G₀ : X'.Opens, Nonempty G₀ ∧ IsIso (π ∣_ G₀) ∧
      IsIso (p₀ ∣_ π ⁻¹ᵁ G₀) ∧ IsIso (p' ∣_ G₀) ∧
      (∀ x : Xc, π (underlyingPoint (π ≫ s') x) ∈ G₀ →
        IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s') x))) ∧
      (∀ y : N, underlyingPoint s' y ∈ G₀ →
        IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))) ∧
      ∃ e : X.functionField ≃+* M.functionField,
      ∃ he : respects_stalks p₀ e,
      (∀ f : X.functionField ≃+* M.functionField, respects_stalks p₀ f → f = e) ∧
      letI : Algebra ℂ X.functionField :=
        ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
      (∃ volStar : ⋀[X.functionField]^(Module.finrank ℂ E)
        (KaehlerDifferential ℂ X.functionField), volStar ≠ 0) ∧
      ∀ vol₀ : ⋀[X.functionField]^(Module.finrank ℂ E) (KaehlerDifferential ℂ X.functionField),
      vol₀ ≠ 0 →
      ∃ Q : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
        (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) Q = vol₀ ∧
      ∀ R : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
        (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) R = vol₀ →
      ∀ (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ),
      IsCanonicalDivisorOf (π ≫ s') (RingEquiv.refl X.functionField) (fun _ => rfl) R KX →
      IsCanonicalDivisorOf (p₀ ≫ π ≫ s') e (field_pullback_constants p₀ (π ≫ s') e he) R KM →
      ∀ ℓ : ℕ, 0 < ℓ →
      let v := fun x : X => (ℓ : ℤ) * KX x
      (∀ x : X, ∃ d, LocalEquation v x d) →
      (∃ (U : X → X.Opens) (d₀ : X → X.functionField), (∀ x, x ∈ U x) ∧ (∀ x, d₀ x ≠ 0) ∧
        ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = v x) ∧
      (∃! P : AlgebraicCycle M ℤ, PullbackOrders p₀ e v P) ∧
      ∀ (P : AlgebraicCycle M ℤ) (α : δ → ℝ), PullbackOrders p₀ e v P →
      (∀ i, -1 < α i) →
      (∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z₀ j} (fun _ => α j) y) →
      ∀ {κ : Type*} (U : κ → X.Opens) (d₀ : κ → X.functionField)
        (cover : ∀ x : X, ∃ j, x ∈ U j) (hd₀ : ∀ j, d₀ j ≠ 0),
      (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = v x) →
      ∃ ht₀ : ∀ j k, ∀ x ∈ U j, x ∈ U k →
        ∃ u : X.presheaf.stalk x, IsUnit u ∧
          d₀ j = algebraMap (X.presheaf.stalk x) X.functionField u * d₀ k,
      (cartier_pullback_cycle p₀ e he U d₀ cover hd₀ ht₀).exists.choose = P ∧
      (∀ i j, p₀ (z₀ i) ∈ U j →
        α i = (KM (z₀ i) : ℝ) - (Scheme.ord (e (d₀ j)) (z₀ i) : ℝ) / ℓ) ∧
      ∀ (_ : ∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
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
      (∀ H : κ → (Sℂ ⟶ X) → ℝ,
        (WeightTransitions (Subtype.val : OverPoint (π ≫ s') → _) U d₀ H ∧
          ∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
          0 < H j y.val) ↔
        ∃! h : ∀ q : OverPoint (π ≫ s'), CartierNorm v q.val,
          FrameSquares v Subtype.val U d₀ H h) ∧
      ∀ h : ∀ q : OverPoint (π ≫ s'), CartierNorm v q.val,
      let H := metricWeights (π ≫ s') v d₀ h
      FrameSquares v Subtype.val U d₀ H h ∧
      WeightTransitions (Subtype.val : OverPoint (π ≫ s') → _) U d₀ H ∧
      (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        0 < H j y.val) ∧
      ∀ _ : (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        AmbientSmoothGerm (fun a => (f a).rep) y (fun a => cartierNormValue (h a) (d₀ j))),
      ∀ {ι η : Type*} (A : KahlerCover (fun y => (f y).rep) ι)
        (B₀ : KahlerCover (fun y => (f' y).rep) η),
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      (∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        AnalyticGerms E (fun y => (f y).rep) (Subtype.val : V → Xc)) ∧
      ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
        (lab : Z → Xc), Function.Injective lab →
      Set.range lab = {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} →
      AnalyticGerms E (fun y => (f y).rep) lab →
      ∃ _ : T2Space Z, ∃ _ : SigmaCompactSpace Z, ∃ _ : ConnectedSpace Z,
      let qZ := complexPointMap (π ≫ s') s' π rfl ∘ lab
      ∃ AZ BZ : Form E Z 2, ModelsCover A lab AZ ∧ ModelsCover B₀ qZ BZ ∧
        (∀ R : Form E Z 2, ModelsCover A lab R → R = AZ) ∧
        (∀ R : Form E Z 2, ModelsCover B₀ qZ R → R = BZ) ∧
      ∀ B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      letI : MeasurableSpace Z := borel Z
      let volZ := HermitianVolume (Subtype.val ∘ lab) Q B ℓ U d₀ H
      ∀ C : ℝ, 0 < C →
      (∃! ν : Measure Z, volZ C ν) ∧
      ∀ ν : Measure Z, volZ C ν →
      (∀ χ : Form E Z 2, FrameSlope (Subtype.val ∘ lab) U H ℓ χ ↔ DensitySlope ν B χ) ∧
      let L := ambientDdc (F := E) (Subtype.val : Xc → _) f hf
        (Subtype.val ∘ lab)
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T) (A' χ' : Form E Z 2),
      L.mkQ AZ = L.mkQ A' → L.mkQ BZ = L.mkQ A' + T • L.mkQ χ' →
      DensitySlope ν B χ' →
      ∀ (φ : ℝ → C^∞⟮𝓘(ℝ, E), Z; ℝ⟯) (gZ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Z)
        (u : Z → ℝ), AffineSolution T A' χ' ν φ gZ u →
      let I := RealTimeInterval.openInterval 0 T τ hτ
      let πC := fun x : Xc => (⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩ : N)
      IsSolutionOn ({ base.metric := gZ } : SolutionOn (I := 𝓘(ℝ, E)) (M := Z) I) ∧
      nativeDiscPointSource gZ T lab πC ∧
      ∃ ρ D, CommonHeat hτ gZ lab πC ρ D ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        nativeDiscPointCompatible d i E rV ∧
        nativeDiscPointStalkJets (π ≫ s') E rV ∧
        ∃ _ : SigmaCompactSpace V, ∃ _ : T2Space V, ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        nativeDiscPointForward E iV ∧
      ∃ aZ : Z ≃ₜ V, (∀ x, (aZ x).val = lab x) ∧
      ∃ bZ : V ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z,
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ bZ ∧ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ bZ.symm ∧
      (∀ v, aZ (bZ v) = v) ∧ (∀ x, bZ.symm x = aZ x) ∧
      letI : MeasurableSpace V := borel V
      let g := fun s => Diffeomorph.pullbackMetricCross (gZ s) bZ
      (∀ s ∈ Ioo 0 T,
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
        let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
        let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
        let : PseudoMetricSpace Z := (gZ s).toPseudoMetricSpace
        MeasurePreserving bZ (riemannianVolumeMeasure 𝓘(ℝ, E) V (g s))
          (riemannianVolumeMeasure 𝓘(ℝ, E) Z (gZ s)) ∧
        Isometry (bZ : V → Z) ∧
        (∃! e : UniformSpace.Completion V ≃ᵢ UniformSpace.Completion Z,
          ∀ x : V, e x = (bZ x : UniformSpace.Completion Z)) ∧
        ∀ μ ν : Measure V, nativeDiscCompletedGap (μ.map bZ) (ν.map bZ) =
          nativeDiscCompletedGap μ ν) ∧
      nativeDiscPointConnectedMap πC ∧
      ∃ W : TopologicalSpace.Opens Ω, Nonempty W ∧
        (∀ x : Ω, x ∈ W ↔ ∃ U : X'.Opens, π (p₀ (m x.val)) ∈ U ∧ IsIso (π ∣_ U)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ O : TopologicalSpace.Opens V,
          (∀ x, x ∈ O ↔ ∃ U : X'.Opens, π (z x) ∈ U ∧ IsIso (π ∣_ U)) ∧
          Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ k,
            IncomingOnOpen hτ g π rV Subtype.val πC (fun x : W => πC (iV x.val).val)
              (fun x : W => iV x.val) O k ∧
            let onTarget := fun G : X'.Opens =>
              (∀ y : N, underlyingPoint s' y ∈ G →
                IsRegularLocalRing (X'.presheaf.stalk (underlyingPoint s' y))) ∧
              let S₀ := underlyingPoint s' ⁻¹' (G : Set X')
              Dense S₀ ∧ ∃ _ : ConnectedSpace S₀, ∃ _ : ChartedSpace E S₀,
              ∃ _ : IsManifold 𝓘(ℂ, E) ∞ S₀,
              nativeDiscPointCompatible t i' E (fun y : S₀ => y.val.val) ∧
              AnalyticGerms E (fun y => (f' y).rep) (Subtype.val : S₀ → N) ∧
              ∃ D₁ : TopologicalSpace.Opens O,
                (∀ x : O, x ∈ D₁ ↔ π (z x.val) ∈ G) ∧
                nativeDiscPointLimit (fun s => ((g s).restrictOpen O).restrictOpen D₁)
                  (k.restrictOpen D₁) T ∧
                ∃ b : D₁ ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ S₀, (∀ x, (b x).val = πC x.val.val.val) ∧
                let a : S₀ ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ D₁ :=
                  ⟨b.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex b.symm.contMDiff,
                    SchwarzPotential.contMDiff_real_of_complex b.contMDiff⟩
                let : T2Space S₀ := b.toHomeomorph.t2Space
                let g₀ := Diffeomorph.pullbackMetricCross (k.restrictOpen D₁) a
                let : LocallyCompactSpace S₀ :=
                  Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                let : PseudoMetricSpace S₀ := g₀.toPseudoMetricSpace
                let C₀ := UniformSpace.Completion S₀
                ChosenHeat hτ g Subtype.val πC (fun x : W => πC (iV x.val).val)
                  (fun x : W => iV x.val) (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) ∧
                PrescribedHeat hτ gZ lab πC
                  (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) ∧
                MarkedTarget T gZ lab πC
                  (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) D
            onTarget G₀ ∧
            ∀ (G : X'.Opens) [Nonempty G] [IsIso (π ∣_ G)],
            (∀ x : Xc, π (underlyingPoint (π ≫ s') x) ∈ G →
              IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s') x))) →
            onTarget G := by
  intro d r t 𝒢 ℬ 𝒞 M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_smooth_resolution d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ Ω E _ _ _ _ n hn hd sm ho hcr z₀
  let : Fintype δ := exceptionalFintype p₀
  obtain ⟨height, HH⟩ := H n hn hd sm ho hcr
  refine ⟨height, ?_⟩
  intro hnX hπ
  obtain ⟨G₀, hn₀, hπ₀, hp₀, hcp, hx₀, hy₀, e, he, hu, H₀⟩ :=
    HH hnX hπ
  refine ⟨G₀, hn₀, hπ₀, hp₀, hcp, hx₀, hy₀, ?_⟩
  refine ⟨e, he, hu, ?_⟩
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
  refine ⟨H₀.1, ?_⟩
  intro vol₀ hvol₀
  obtain ⟨Q, hQ, H₁⟩ := H₀.2 vol₀ hvol₀
  refine ⟨Q, hQ, ?_⟩
  intro R hR KX KM hKX hKM ℓ hℓ v hlocal
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  have : IsProper (p₀ ≫ π ≫ s') := by rw [← Category.assoc]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (π ≫ s')
  obtain ⟨hc, hp, H₂⟩ := H₁ R hR KX KM hKX hKM ℓ hℓ hlocal
  refine ⟨hc, hp, ?_⟩
  intro P α hP ha hdisc κ U d₀ cover hd₀ hord
  obtain ⟨ht₀, heq, hα, H₃⟩ := H₂ P α hP ha hdisc U d₀ cover hd₀ hord
  refine ⟨ht₀, heq, hα, ?_⟩
  intro hnY
  obtain ⟨cs, mf, f, hf, hf₁, f', hf', hf₂, hw, H₄⟩ := H₃ hnY
  refine ⟨cs, mf, f, hf, hf₁, f', hf', hf₂, hw, ?_⟩
  intro h H'
  obtain ⟨hframe, htw, hpos, H₅⟩ := H₄ h
  refine ⟨hframe, htw, hpos, ?_⟩
  intro hs ι η A B₀ V
  obtain ⟨hop, atV, manV, hcompat, hjet, sc, t₂, conn, iV, hiV, hfor,
    AV, BV, hA, hB, uA, uB, H₆⟩ := H₅ hs A B₀
  let inc := (Subtype.val : V → OverPoint (π ≫ s'))
  have hg : AnalyticGerms E (fun y => (f y).rep) inc :=
    (analytic_germs_iff_immersion (π ≫ s') i hi f hf hf₁ inc).mpr
      ⟨continuous_subtype_val, hcompat.2.1⟩
  refine ⟨hop, ⟨atV, manV, hg⟩, ?_⟩
  intro Z _ _ _ lab hpZ hrange hgl
  obtain ⟨aZ, haZ, tz, sz, cz, _, _, _, _, _, AZ, BZ, hAZ, hBZ, uAZ, uBZ, _, _, H₇⟩ :=
    H₆ lab hpZ hrange hgl
  refine ⟨tz, sz, cz, AZ, BZ, hAZ, hBZ, uAZ, uBZ, ?_⟩
  intro B volZ C hC
  let : MeasurableSpace Z := borel Z
  obtain ⟨_, hμ, _, _, _, H₈⟩ := H₇ B C hC
  refine ⟨hμ, ?_⟩
  intro ν hν
  obtain ⟨hslope, _⟩ := H₈ ν hν
  refine ⟨hslope, ?_⟩
  intro L T τ hτ A' χ' eA eB hsl φ gZ u hsol I πC
  have hr : Continuous (fun y => (lab y).val (IsLocalRing.closedPoint ℂ)) := by
    have heval : (fun y => (lab y).val (IsLocalRing.closedPoint ℂ)) =
        (fun x : V => x.val.val (IsLocalRing.closedPoint ℂ)) ∘ aZ := by
      funext y
      rw [Function.comp_apply, haZ]
    rw [heval]
    exact hcompat.1.1.1.comp aZ.continuous
  let : CompactSpace (OverPoint (π ≫ s')) := cx
  obtain ⟨a, b, h', _, hs', hν', hsl', hadj⟩ :=
    affine_adjustment f hf lab hr h U d₀ hpos hs hℓ hν AZ BZ A' χ' (hτ.1.trans hτ.2) eA eB hsl
  have hsol' := (regular_measure_iff hτ).mp (hadj φ gZ u hsol)
  obtain ⟨_, _, _, H₅'⟩ := H₄ h'
  obtain ⟨_, atV', manV', hc', hj', sc', t₂', cn', iV', hiV', hfor',
    _, _, _, _, _, _, H₆'⟩ := H₅' hs' A B₀
  obtain ⟨aZ', haZ', _, _, _, bZ', hb₁, hb₂, hb₃, hb₄,
    AZ', BZ', hAZ', hBZ', _, _, _, _, H₇'⟩ := H₆' lab hpZ hrange hgl
  have ea := uAZ AZ' hAZ'
  have eb := uBZ BZ' hBZ'
  subst AZ' BZ'
  obtain ⟨_, _, _, _, _, H₈'⟩ := H₇' B C hC
  obtain ⟨_, H₉'⟩ := H₈' _ hν'
  obtain ⟨_, H₁₀⟩ := H₉' T τ hτ hsl' (gaugePotential a b φ) gZ (fun x => u x - a x)
  obtain ⟨_, _, hflow, hsource, hiso, hmap, W, hw₀, hw₁, hw₂, O, hO, hden,
    hpre, k, hk, hg₀, hall⟩ := H₁₀ hsol'
  have hex : ∃ ρ D, CommonHeat hτ gZ lab πC ρ D := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := hg₀
    exact common_heat hsource hh
  obtain ⟨ρ, D, hcom⟩ := hex
  refine ⟨hflow, hsource, ρ, D, hcom, atV', manV', hc', hj', sc', t₂', cn', iV', hiV', hfor',
    aZ', haZ', bZ', hb₁, hb₂, hb₃, hb₄, hiso, hmap, W, hw₀, hw₁, hw₂, O, hO, hden,
    hpre, k, hk, ?_, ?_⟩
  · obtain ⟨reg, hd₁, co, ac, am, compat, U₁, hU, hl, b₁, hb, hch, hh⟩ := hg₀
    refine ⟨reg, hd₁, co, ac, am, compat, ?_, U₁, hU, hl, b₁, hb, hch, hh, hcom.2.2.2 _ _ hh⟩
    exact (analytic_germs_iff_immersion s' i' ht f' hf' hf₂ _).mpr
      ⟨continuous_subtype_val, compat.2.1⟩
  intro G _ _ hreg
  obtain ⟨reg, hd₁, co, ac, am, compat, U₁, hU, hl, b₁, hb, hch, hh⟩ := hall G hreg
  refine ⟨reg, hd₁, co, ac, am, compat, ?_, U₁, hU, hl, b₁, hb, hch, hh, hcom.2.2.2 _ _ hh⟩
  exact (analytic_germs_iff_immersion s' i' ht f' hf' hf₂ _).mpr
    ⟨continuous_subtype_val, compat.2.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
