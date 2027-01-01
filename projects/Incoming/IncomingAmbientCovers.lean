/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted geometric specialization of the higher-dimensional application.
-/
import AmbientCoverForm
import AmbientHolomorphic
import AmbientProjectiveCover
import AtlasLines

/-! # Incoming metric and marking for the prescribed ambient Kähler forms

Start with arbitrary open covers on the source and the target. Compare
the actual forms in all patches, including above singular points of the
target. Use the same projective point map for the scalar data.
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

/-- The two model forms are uniquely specified on every patch by the
original ambient potentials. The frame data and the flow are supplied
after they have been identified on the regular source. -/
theorem _root_.MMPCheck.incoming_from_ambient_covers :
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
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ),
      let Ω := nativeDiscPointDomain p₀ m
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, ResolutionCoordinates p₀ z₀ (n + 2) →
      (∀ l, -1 < α l) → (∃ W : X'.Opens, Nonempty W ∧ IsIso (π ∣_ W)) →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y,
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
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
      ∃ e : X.functionField ≃+* M.functionField,
      ∃ he : respects_stalks p₀ e,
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
      ∀ {κ : Type*} (U : κ → X.Opens) (d₀ : κ → X.functionField)
        (cover : ∀ x : X, ∃ j, x ∈ U j) (hd₀ : ∀ j, d₀ j ≠ 0)
        (ht₀ : ∀ j k, ∀ x ∈ U j, x ∈ U k →
          ∃ u : X.presheaf.stalk x, IsUnit u ∧
            d₀ j = algebraMap (X.presheaf.stalk x) X.functionField u * d₀ k),
      ∀ L : (Sℂ ⟶ X) → ℝ, (∀ y : OverPoint (π ≫ s'), 0 < L y.val) →
      let S := cartierFrameWeight U d₀ cover L
      (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        AmbientSmoothGerm (fun a => (f a).rep) y (S j ∘ Subtype.val)) →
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
      ∀ (B : Module.Basis idx ℂ E) (C : ℝ), 0 < C →
      let k := fun x => (cover x).choose
      letI : MeasurableSpace V := borel V
      let canonical := IsCanonicalVolume rV Q B ℓ (U ∘ k) (d₀ ∘ k) (S ∘ k) C
      (∃! μ : Measure V, canonical μ) ∧
      ∀ μ : Measure V, canonical μ →
      (∀ χ' : Form E V 2, FrameSlope rV U S ℓ χ' ↔ DensitySlope μ B χ') ∧
      let D := ambientDdc (F := E) (Subtype.val : OverPoint (π ≫ s') → _) f hf rV
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T) (A' χ' : Form E V 2),
      D.mkQ AV = D.mkQ A' →
      D.mkQ BV = D.mkQ A' + T • D.mkQ χ' →
      FrameSlope rV U S ℓ χ' →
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
    incoming_from_endpoint_classes d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ _ α Ω E _ _ _ _ n hn hd z₀ resolution
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  intro hα hπ htgt
  obtain ⟨cY, hY, H⟩ := H α n hn hd z₀ resolution hα hπ htgt
  refine ⟨cY, hY, ?_⟩
  intro hnX
  obtain ⟨f, aX, hf, hl, HX⟩ := cover_projective_atlas (π ≫ s') i hi
  obtain ⟨f', aY, hf', hl', HY⟩ := cover_projective_atlas s' i' ht
  refine ⟨f, hf, hl, f', hf', hl', ?_⟩
  intro ι η A B₀
  obtain ⟨PX, hpx, hx⟩ := HX A
  obtain ⟨PY, hpy, hy⟩ := HY B₀
  obtain ⟨e, he, H⟩ := H hnX aX PX aY PY hpx hpy
  refine ⟨e, he, ?_⟩
  intro V
  obtain ⟨op, cV, hV, H⟩ := H
  refine ⟨op, cV, hV, ?_⟩
  intro rV z
  obtain ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, H⟩ := H
  refine ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, ?_⟩
  intro inc q
  obtain ⟨AV, BV, hA, hB, f₁, _, hl₁, H⟩ := H
  have eq := atlas_lines_unique (π ≫ s') i f₁ f hl₁ hl
  subst f₁
  have hinc : Continuous inc := continuous_subtype_val
  have hq : Continuous q :=
    (ordinary_projective_morphism (π ≫ s') s' π rfl i i' hi ht).comp hinc
  have germs := ambient_pair_germs s' π i i' hi ht aX aY PX PY
    A.atCenter B₀.atCenter hx hy inc hinc
  have ha : ModelsCover A inc AV := by
    refine cover_form A inc hinc ?_ ?_
    · intro x g hg
      exact ambient_holomorphic (π ≫ s') (𝟙 X) i hi f hl rV hc.1 inc
        (fun y => (Category.comp_id (rV y)).symm) hinc hg
    exact ambient_model_germ hA (fun x => (germs x).1)
  have hb : ModelsCover B₀ q BV := by
    refine cover_form B₀ q hq ?_ ?_
    · intro x g hg
      exact ambient_holomorphic s' π i' ht f' hl' rV hc.1 q (fun _ => rfl) hq hg
    exact ambient_model_germ hB (fun x => (germs x).2)
  exact ⟨AV, BV, ha, hb, fun _ h => cover_form_unique hinc h ha,
    fun _ h => cover_form_unique hq h hb, H⟩

end DifferentialGeometry.PDE.RicciFlow
end
