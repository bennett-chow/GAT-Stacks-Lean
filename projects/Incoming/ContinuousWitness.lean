/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted geometric specialization of the higher-dimensional application.
-/
import ContinuousProjective
import MarkedWitness
import IncomingScalarApplication

/-! # The prescribed regular scalar family and its continuous terminal trace

Use the ordinary topology on all three models. Recover the target
potential and the metric statement in one application, with zero
change of gauge on the positive-time interval. The additive constant
in the weak initial trace is confined to the initial condition.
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

set_option maxHeartbeats 2400000 in
-- Assemble the projective scalar data and retain both conclusions in one application.
/-- On the supplied family the same projection gives the scalar descent
and the marked limit of the heat distances. -/
theorem _root_.MMPCheck.continuous_scalar_witness :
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
      ∀ C : ℝ, 0 < C → ∀ D : V → E → ℝ, HasAdaptedChartDensity rV Q B ℓ U d₀ S C D →
      ∀ (T τ : ℝ) (hτ : τ ∈ Ioo 0 T),
      (∀ v, ∀ a b : TangentSpace 𝓘(ℝ, E) v,
        (T⁻¹ • (BV - AV)) v ![a, b] = 2 * modelDdc (Real.log ∘ D v) (chartAt E v v) a b) →
      ∀ (φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ x, |φ s x| ≤ L) →
      (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
        canonicalFundamentalForm (g s) =
          AV + s • (T⁻¹ • (BV - AV)) + manifoldDdc J (φ s) (φ s).contMDiff) →
      (∀ s ∈ Ioo 0 T, ∀ v, HasDerivAt (fun a => φ a v)
        (2 * Real.log ((((Module.finrank ℂ E).factorial : ℝ) *
          MixedTrace.chartGramDensity (g s) (chartAt E v) (complexRealBasis (E := E) B)
            (chartAt E v v)) / D v (chartAt E v v))) s) →
      ∀ u : V → ℝ, UpperSemicontinuous u → (∃ L, ∀ v, |u v| ≤ L) →
      WeakInitialForms (fun s => canonicalFundamentalForm (g s)) AV u →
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
            ∃ Ψ : N → ℝ, Continuous Ψ ∧
              MarkedTrace Ω q (fun p => P₁ p ∘ ρ p) iV T (fun s y => φ s y) Ψ := by
  intro d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv' M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  have cm : CompactSpace M := QuasiCompact.compactSpace_of_compactSpace (p' ≫ s')
  have embX : HasProjectiveEmbedding (π ≫ s') := ⟨d, i, inferInstance, hi⟩
  have embM : HasProjectiveEmbedding (p' ≫ s') := ⟨r, j, inferInstance, hj⟩
  have con := MMPCheck.original_connected (π ≫ s') embX
  have := MMPCheck.embedding_finite_type (π ≫ s') embX
  have := MMPCheck.embedding_finite_type (p' ≫ s') embM
  obtain ⟨hs', he'⟩ := (native_disc_point_compact_reduction (@ordinaryTopology)).2
    ordinary_compact_lines
  obtain ⟨hM, hX, cy, ty, tx, cx, tn, cn, H⟩ :=
    continuous_projective_descent.{uChart, _} (@ordinaryTopology)
      (he'.mpr native_exceptional_input) hs' d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ _ α D₀ Ω hD E _ _ _ _ n hn hd z₀ inj hz hr ha hα hπ htgt
  have hd₁ : Order.krullDim X = ↑(n + 2 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hd
  obtain ⟨ho₁, hp⟩ := resolution_inputs p₀ (p' ≫ s') (π ≫ s')
    (Category.assoc p₀ π s').symm z₀ D₀ n hd₁ hz hD hr ha
  obtain ⟨cY, hY, H⟩ := @H con δ _ α D₀ ho₁ E _ _ _ _ n hn hd z₀ inj hz hp hα
    ((native_disc_marking_pointbirational π).1 hπ) htgt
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
  obtain ⟨compat, hcy, hΩ, hΩm, hprin, AV, BV, hA, hB, geo, H⟩ := H
  obtain ⟨f, _, hf, hl, hwf, _⟩ := ordinary_atlas_base (π ≫ s') d i hi
  refine ⟨compat, hcy, hΩ, hΩm, hprin, AV, BV, hA, hB, f, hf, hl, ?_⟩
  intro κ U d₀ S cover hd₀ ht₀ hS ℓ hℓ KX KM hord hdisc idx Q hKX hKM B twt
    C hC D hden T τ hτ hχ φ g hφ hslab hg speed u hu hbound weak πC q
  obtain ⟨L, hL⟩ := hbound
  have hrV : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
  have hd' : Order.krullDim X = ↑(Module.finrank ℂ E) := by rw [hn]; simpa using hd
  have hdim := (rational_frame (π ≫ s') (Module.finrank ℂ E) hd').1
  obtain ⟨frame, c, initial⟩ :=
    scalar_inputs_fixed_frame (π ≫ s') p₀ hnX e he i hi f hl hwf U d₀ S cover hd₀ ht₀ hS ℓ hℓ
      KX KM hord z₀ α hdisc rV hrV (fun x => x.property) hdim hc hjet B twt hC D hA hB
      T hχ φ g hφ hslab hg speed Ω iV hfor geo hu hL (hτ.1.trans hτ.2) weak Q hKX hKM hden
  obtain ⟨h, hm, hh, ctr, hwit, src, hmap, hcq, hqm, _, W, hW, mem, dense, pc, sol, _, _, _, _,
    Z, f₀, k₀, _, _, _, heat, rows, htrace, prob, hlabel, _, hgap, _, larger, _, _, e₁,
    he₁, _, hmark, all⟩ :=
      H T τ hτ (fun s x => φ s x) (fun _ => 0) (fun _ => 0) frame (fun x => u x + c) initial
  have hsame (x : Ω) : q x.val = πC (iV x).val := by
    apply Subtype.ext
    change (pts x.val).val ≫ p' = rV (iV x) ≫ π
    exact ((congrArg (fun b => b ≫ π) (hiV x)).trans (Category.assoc _ _ _)).symm
  refine ⟨hcq, hqm, hsame, ?_⟩
  simp only [mul_zero, sub_zero] at hwit ctr
  obtain ⟨O, hO, _, hdo, pcO, k, hk, _, full, hext⟩ := larger
  refine ⟨hmap, W, hW, mem, dense, O, hO, hdo, pcO, k, ?_⟩
  let q₀ := fun x : W => q x.val.val
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
  let : PreconnectedSpace Z := f₀.surjective.denseRange.preconnectedSpace f₀.continuous
  let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let : PseudoMetricSpace Z := k₀.toPseudoMetricSpace
  obtain ⟨P, hP⟩ := heat
  have hdq : DenseRange q₀ := hqm.surjective.denseRange.comp dense hcq.1
  have hdp : DenseRange (fun x : V => πC x.val) := by
    intro y
    refine closure_mono ?_ (hdq y)
    rintro _ ⟨x, rfl⟩
    exact ⟨(f₀ x).val, hlabel x⟩
  have hv := native_disc_marking_pointrowvariation h T (fun x : V => πC x.val)
    e₁ _ hmark hdp ν rows P (by
      intro s hS
      obtain ⟨_, _, _, _, move⟩ := hm
      obtain ⟨_, _, hvol⟩ := move.1 s hS
      obtain ⟨hrow, _, hgrad⟩ := all P hP s hS
      exact ⟨(hvol s ⟨le_rfl, hS.2⟩).1, hrow.1, hgrad⟩)
  let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let : PseudoMetricSpace O := k.toPseudoMetricSpace
  have common := native_disc_marking_pointcommonlimit h T (fun x : V => πC x.val)
    e₁ _ ν rows hmark (hgap e₁ he₁) hv _ _ hext.1
  have hq : q₀ = fun x : W => πC (iV x.val).val := funext fun x => hsame x.val
  rw [← hq]
  have observed := incoming_on_open hτ hA hB hg hh src rows O k hk full common sol ⟨P, hP⟩
    ⟨htrace, prob, all⟩
  have hin (x : W) : iV x ∈ O := by
    apply (hO _).mpr
    have eq : z (iV x.val) = p₀ (m x.val.val) :=
      congrArg (fun a : Sℂ ⟶ X => a (IsLocalRing.closedPoint ℂ)) (hiV x.val)
    change ∃ D : X'.Opens, π (z (iV x.val)) ∈ D ∧ IsIso (π ∣_ D)
    rw [eq]
    exact (mem x.val).mp x.property
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  exact ⟨observed, marked_witness (Ω := Ω) hwit (hτ.1.trans hτ.2)
    (prescribed_metric_zero hA hB hg hh) W O (fun x hx => (mem x).mp hx) hin k observed.1, ctr⟩

end DifferentialGeometry.PDE.RicciFlow
end
