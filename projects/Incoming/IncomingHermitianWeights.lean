/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted geometric specialization of the higher-dimensional application.
-/
import IncomingPrimeTests
import HermitianWeights
import HermitianGerms
import HermitianSlope
import HermitianVolume
import NormalizedPotential

/-! # Incoming metric from the given local Hermitian weights

Use the given local pluricanonical generators on their original patches.
The frame used at a regular point can be chosen independently of the
frames used in the algebraic construction. One common positive volume
normalization is required throughout the regular locus.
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

set_option maxHeartbeats 1000000 in
-- Compare both measure predicates inside the nested choices of algebraic and analytic charts.
/-- Recover the prescribed measure and use its curvature as the slope
test in the scalar equation. The metric determining the squared norms
is fixed before the potential covers and the solution are given. -/
theorem _root_.MMPCheck.incoming_from_hermitian_weights :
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
      ∀ {δ : Type*} [Fintype δ],
      let Ω := nativeDiscPointDomain p₀ m
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, ResolutionCoordinates p₀ z₀ (n + 2) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∃ e : X.functionField ≃+* M.functionField,
      ∃ he : respects_stalks p₀ e,
      (∀ f : X.functionField ≃+* M.functionField, respects_stalks p₀ f → f = e) ∧
      letI : Algebra ℂ X.functionField :=
        ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
      ∀ vol₀ : ⋀[X.functionField]^(Module.finrank ℂ E) (KaehlerDifferential ℂ X.functionField),
      vol₀ ≠ 0 →
      ∃ Q : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
        (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) Q = vol₀ ∧
      ∀ {κ : Type*} (U : κ → X.Opens) (d₀ : κ → X.functionField)
        (cover : ∀ x : X, ∃ j, x ∈ U j) (hd₀ : ∀ j, d₀ j ≠ 0)
        (ht₀ : ∀ j k, ∀ x ∈ U j, x ∈ U k →
          ∃ u : X.presheaf.stalk x, IsUnit u ∧
            d₀ j = algebraMap (X.presheaf.stalk x) X.functionField u * d₀ k),
      ∀ ℓ : ℕ, 0 < ℓ →
      (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x =
        (ℓ : ℤ) * frameOrder (RingEquiv.refl X.functionField) Q x) →
      (∀ l, ∃ j, p₀ (z₀ l) ∈ U j ∧ -1 < (frameOrder e Q (z₀ l) : ℝ) -
        (Scheme.ord (e (d₀ j)) (z₀ l) : ℝ) / ℓ) →
      let P := (cartier_pullback_cycle p₀ e he U d₀ cover hd₀ ht₀).exists.choose
      ∃ (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ) (α : δ → ℝ),
      IsCanonicalDivisorOf (π ≫ s') (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX ∧
      IsCanonicalDivisorOf (p₀ ≫ π ≫ s') e (field_pullback_constants p₀ (π ≫ s') e he) Q KM ∧
      (∀ j, ∀ x ∈ U j, Scheme.ord (d₀ j) x = (ℓ : ℤ) * KX x) ∧
      (∀ l, -1 < α l) ∧
      (∀ l j, p₀ (z₀ l) ∈ U j →
        α l = (KM (z₀ l) : ℝ) - (Scheme.ord (e (d₀ j)) (z₀ l) : ℝ) / ℓ) ∧
      (∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z₀ j} (fun _ => α j) y) ∧
      ∀ (_ : ∃ W : X'.Opens, Nonempty W ∧ IsIso (π ∣_ W)),
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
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
      ∀ H : κ → (Sℂ ⟶ X) → ℝ,
      WeightTransitions (Subtype.val : OverPoint (π ≫ s') → _) U d₀ H →
      (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        0 < H j y.val) →
      (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        AmbientSmoothGerm (fun a => (f a).rep) y (H j ∘ Subtype.val)) →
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
      let inc := (Subtype.val : V → Xc)
      let q := complexPointMap (π ≫ s') s' π rfl ∘ inc
      ∃ AV BV : Form E V 2, ModelsCover A inc AV ∧ ModelsCover B₀ q BV ∧
        (∀ A₁ : Form E V 2, ModelsCover A inc A₁ → A₁ = AV) ∧
        (∀ B₁ : Form E V 2, ModelsCover B₀ q B₁ → B₁ = BV) ∧
      ∀ B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      letI : MeasurableSpace V := borel V
      let vol := HermitianVolume rV Q B ℓ U d₀ H
      (∀ C : ℝ, 0 < C →
        (∃! μ : Measure V, vol C μ) ∧
        (∀ R : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
            (KaehlerDifferential ℂ X.functionField),
          vol C = HermitianVolume rV R B ℓ U (fun j => Q.det R ^ ℓ * d₀ j) H C) ∧
        (∀ (a : ℝ), 0 < a → ∀ μ : Measure V,
          vol (a * C) (ENNReal.ofReal a • μ) ↔ vol C μ)) ∧
      ∀ μ : Measure V, (∃ C : ℝ, 0 < C ∧ vol C μ) →
      (∀ χ' : Form E V 2, FrameSlope rV U H ℓ χ' ↔ DensitySlope μ B χ') ∧
      let D := ambientDdc (F := E) (Subtype.val : OverPoint (π ≫ s') → _) f hf rV
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T) (A' χ' : Form E V 2),
      D.mkQ AV = D.mkQ A' →
      D.mkQ BV = D.mkQ A' + T • D.mkQ χ' →
      DensitySlope μ B χ' →
      ∀ (φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ x, |φ s x| ≤ L) →
      (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
        canonicalFundamentalForm (g s) =
          A' + s • χ' + manifoldDdc J (φ s) (φ s).contMDiff) →
      (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
        (fun v => ENNReal.ofReal (Real.exp (deriv (fun a => φ a v) s / 2)))) →
      ∀ u : V → ℝ, UpperSemicontinuous u → (∃ L, ∀ v, |u v| ≤ L) →
      WeakInitialForms (fun s => canonicalFundamentalForm (g s)) A' u →
      let πC := fun x : Xc => (⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩ : N)
      nativeDiscPointConnectedMap πC ∧
      ∃ W : TopologicalSpace.Opens Ω, Nonempty W ∧
        (∀ x : Ω, x ∈ W ↔ ∃ U : X'.Opens, π (p₀ (m x.val)) ∈ U ∧ IsIso (π ∣_ U)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ O : TopologicalSpace.Opens V,
          (∀ x, x ∈ O ↔ ∃ U : X'.Opens, π (z x) ∈ U ∧ IsIso (π ∣_ U)) ∧
          Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ k,
            IncomingOnOpen hτ g π rV Subtype.val πC (fun x : W => πC (iV x.val).val)
              (fun x : W => iV x.val) O k ∧
            ∀ (G : X'.Opens) [Nonempty G] [IsIso (π ∣_ G)],
            (∀ x : Xc, π (underlyingPoint (π ≫ s') x) ∈ G →
              IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s') x))) →
            let S₀ := underlyingPoint s' ⁻¹' (G : Set X')
            ∃ _ : ConnectedSpace S₀, ∃ _ : ChartedSpace E S₀, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ S₀,
            nativeDiscPointCompatible t i' E (fun y : S₀ => y.val.val) ∧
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
                (fun x : W => iV x.val) (fun x : S₀ => (x : C₀)) (Subtype.val : S₀ → N) := by
  intro d r t 𝒢 ℬ 𝒞 M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_from_prime_tests d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ _ Ω E _ _ _ _ n hn hd z₀ resolution hnX
  obtain ⟨e, he, hu, H₀⟩ := H n hn hd z₀ resolution hnX
  refine ⟨e, he, hu, ?_⟩
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
  intro vol₀ hvol₀
  obtain ⟨Q, hQ, H₁⟩ := H₀ vol₀ hvol₀
  refine ⟨Q, hQ, ?_⟩
  intro κ U d₀ cover hd₀ ht₀ ℓ hℓ hc hk P
  obtain ⟨KX, KM, α, hKX, hKM, hord, hα, ha, hdisc, H₂⟩ :=
    H₁ U d₀ cover hd₀ ht₀ ℓ hℓ hc hk
  refine ⟨KX, KM, α, hKX, hKM, hord, hα, ha, hdisc, ?_⟩
  intro hπ htgt
  obtain ⟨cY, hY, f, hf, hl, f', hf', hl', H₃⟩ := H₂ hπ htgt
  refine ⟨cY, hY, f, hf, hl, f', hf', hl', ?_⟩
  intro W htW hpW hsW
  obtain ⟨L, hL, heq⟩ :=
    hermitian_weights (Subtype.val : OverPoint (π ≫ s') → _) U d₀ cover hd₀ W hpW htW
  let S := cartierFrameWeight U d₀ cover L
  have hS := hermitian_germs (π ≫ s') U (fun a => (f a).rep) S W heq hsW
  intro ι η A B₀ V
  obtain ⟨op, cV, hV, H₄⟩ := H₃ A B₀
  refine ⟨op, cV, hV, ?_⟩
  intro rV z
  obtain ⟨hr, hjet, hs, h₂, hcon, iV, hiV, hfor, H₅⟩ := H₄
  refine ⟨hr, hjet, hs, h₂, hcon, iV, hiV, hfor, ?_⟩
  intro inc q
  obtain ⟨AV, BV, hA, hB, ha', hb', H₆⟩ := H₅
  refine ⟨AV, BV, hA, hB, ha', hb', ?_⟩
  intro B vol
  let : MeasurableSpace V := borel V
  let k := fun x => (cover x).choose
  have htV : WeightTransitions rV U d₀ W := fun j l v => htW j l v.val
  have hw (j : κ) (v : V) (hv : z v ∈ U j) : S j (rV v) = W j (rV v) :=
    heq j v.val hv
  have hvol (C : ℝ) : vol C =
      IsCanonicalVolume rV Q B ℓ (U ∘ k) (d₀ ∘ k) (S ∘ k) C :=
    hermitian_volume_eq rV Q B ℓ C hr.1.1.1 htV k (fun x => (cover x).choose_spec) hw
  constructor
  · intro C hC
    obtain ⟨_, hex, _⟩ := H₆ L hL hS B C hC
    refine ⟨by rw [hvol]; exact hex, fun R => hermitian_volume_rational rV Q R B ℓ U d₀ W C,
      ?_⟩
    intro a ha μ
    rw [hvol, hvol]
    exact canonical_volume_scale_iff ha
  rintro μ ⟨C, hC, hμ⟩
  rw [hvol] at hμ
  obtain ⟨hc', hflow⟩ := (H₆ L hL hS B C hC).2.2 μ hμ
  refine ⟨fun χ => (frame_slope_congr hr.1.1.1 hw ℓ χ).symm.trans (hc' χ), ?_⟩
  intro D T τ hτ A' χ' h₁ h₂' hχ
  exact hflow T τ hτ A' χ' h₁ h₂' ((hc' χ').mpr hχ)

end DifferentialGeometry.PDE.RicciFlow
end
