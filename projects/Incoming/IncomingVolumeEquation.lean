/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted geometric specialization of the higher-dimensional application.
-/
import IncomingCartierMetric
import MeasureCurvature
import TimeMeasure
/-! # The prescribed incoming flow on the ordinary points of the regular locus

The volume on the regular locus is specified in ordinary holomorphic
charts with the actual Cartier coefficient. The evolution equation is
an equality of measures on each proper slice. Both measures in the
completed heat gap are measures for the given solution.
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

set_option maxHeartbeats 1800000 in
-- Specialize the nested resolution and scalar applications with the same charts.
/-- Existence and uniqueness of the adapted Borel measure before choosing
the flow. Given this measure, its curvature as the affine slope and
the scalar Monge–Ampère measure equation, recover the incoming metric,
the heat formula and both marked estimates on the chosen completion. -/
theorem _root_.MMPCheck.incoming_with_volume_equation :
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
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
      ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (d + 1) → ℂ),
      Topology.IsClosedEmbedding f ∧
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (d + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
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
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T),
      (∀ v : V, ∃ P : E → ℝ, ContDiffAt ℝ ∞ P (chartAt E v v) ∧
        HasVolumeGerm μ B v (Real.exp ∘ P) ∧
        ∀ a b : TangentSpace 𝓘(ℝ, E) v,
          (T⁻¹ • (BV - AV)) v ![a, b] = 2 * modelDdc P (chartAt E v v) a b) →
      ∀ (φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ x, |φ s x| ≤ L) →
      (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
        canonicalFundamentalForm (g s) =
          AV + s • (T⁻¹ • (BV - AV)) + manifoldDdc J (φ s) (φ s).contMDiff) →
      (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
        (fun v => ENNReal.ofReal (Real.exp (deriv (fun a => φ a v) s / 2)))) →
      ∀ u : V → ℝ, UpperSemicontinuous u → (∃ L, ∀ v, |u v| ≤ L) →
      WeakInitialForms (fun s => canonicalFundamentalForm (g s)) AV u →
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
  intro d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv' M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_from_crossing_coordinates d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ _ α Ω E _ _ _ _ n hn hd z₀ resolution
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  intro hα hπ htgt
  obtain ⟨cY, hY, H⟩ := H α n hn hd z₀ resolution hα hπ htgt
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
  obtain ⟨AV, BV, hA, hB, f, hf, hl, H⟩ := H
  refine ⟨AV, BV, hA, hB, f, hf, hl, ?_⟩
  intro κ U d₀ cover hd₀ ht₀ L hL S hS ℓ hℓ KX KM hord hdisc idx Q hKX hKM B C hC k canonical
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
  let : MeasurableSpace V := borel V
  have hex : Nonempty (SmoothRiemannianMetric 𝓘(ℝ, E) V) := by
    let := InnerProductSpace.rclikeToReal ℂ E
    exact Geometry.nonempty_smoothRiemannianMetric (I := 𝓘(ℝ, E)) (M := V)
  obtain ⟨h⟩ := hex
  have hwf := ratio_patches_of_embedding f hf
  have hrV : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
  have hd' : Order.krullDim X = ↑(Module.finrank ℂ E) := by rw [hn]; simpa using hd
  have hdim := (rational_frame (π ≫ s') (Module.finrank ℂ E) hd').1
  obtain ⟨R, hR, hcont, hD, _⟩ := positive_ratio (π ≫ s') hnX i hi f hl hwf U d₀ cover hd₀ ht₀
    L hL hS ℓ hℓ KX hord rV hrV (fun x => x.property) hdim hc hjet B hC h Q hKX
  have hk (x) : x ∈ (U ∘ k) x := (cover x).choose_spec
  have hp (j : X) (v : V) (hv : z v ∈ (U ∘ k) j) : 0 < (S ∘ k) j (rV v) :=
    cartier_weight_pos U d₀ cover hd₀ ht₀ L (k j) (rV v) hv (hL v.val)
  have hm (μ : Measure V) : canonical μ ↔ μ = adaptedVolume h R :=
    canonical_measure_iff hc.1 hR hcont hℓ hk hp μ
  refine ⟨⟨adaptedVolume h R, (hm _).mpr rfl, fun μ hμ => (hm μ).mp hμ⟩, ?_⟩
  intro μ hμ T τ hτ hχ φ g hφ hslab hg speed
  rw [(hm μ).mp hμ] at hχ speed
  have hcurv (v : V) (a b : TangentSpace 𝓘(ℝ, E) v) :
      (T⁻¹ • (BV - AV)) v ![a, b] =
        2 * modelDdc (Real.log ∘ adaptedDensity B h R v) (chartAt E v v) a b := by
    obtain ⟨P, hP, he, hχv⟩ := hχ v
    rw [hχv, measure_curvature B h hcont v P hP he a b]
  have twt : WeightTransitions rV U d₀ S := cartier_weight_transitions rV U d₀ cover hd₀ ht₀ L
  exact H U d₀ S cover hd₀ ht₀
    (fun j y hy => ⟨cartier_weight_pos U d₀ cover hd₀ ht₀ L j y.val hy (hL y), hS j y hy⟩)
    ℓ hℓ KX KM hord hdisc Q hKX hKM B twt C hC (adaptedDensity B h R) hD T τ hτ
    hcurv φ g hφ hslab hg
    (fun s ht' v => volume_speed B h (g s) R v (hR v).1
      (scalar_speed_at h (g s) R hcont (fun y => (hR y).1)
        (fun a y => φ a y) ht' hφ (speed s ht') v))

end DifferentialGeometry.PDE.RicciFlow
end
