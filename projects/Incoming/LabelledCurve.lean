/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu's LinesProof and LinearProof in #2176.
-/
import IncomingCurve
import CurveLabels
import LabelledSource
import CurveOpenDistance
import LabelledCovers
import LabelledRetained

/-! # The incoming comparison on the specified analytic curve

The labelling determines a unique biholomorphism to the projective
model. Apply the scalar and heat arguments on the given manifold
itself. The same labelling extends to the proper completions.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
namespace DifferentialGeometry.PDE.RicciFlow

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

open MMPCheck _root_.Metric _root_.GromovHausdorff
open AlgebraicGeometry.AffineComplexCoordinates

/-- For every choice of base time inside the solution interval, use
one family of heat rows for both distance formulas. The terminal space
is the completion for the limiting metric. The signed time of a proper
slice at s is s - T. Retention uses the given scheme-point map m'. -/
def _root_.MMPCheck.Projective.LabelledHeat {F : Type uChart} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Y N : Type} [TopologicalSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    [CompactSpace Y] [TopologicalSpace N] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    {W : Type} [TopologicalSpace W] (p : Y → W) (r : W → N)
    (T : ℝ) {X' : Scheme.{0}} (m' : Y → X') : Prop :=
  let q := r ∘ p
  0 < T ∧ ∀ (t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
  let D := RealTimeInterval.openInterval 0 T t₀ ht
  let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
  nativeDiscPointSource g T p r ∧ IsSolutionOn S ∧ nativeDiscPointPropagation S T ∧
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
  ∃ h, nativeDiscPointLimit g h T ∧
  ∃ P, nativeDiscPointHeat S T P ∧
  ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
    let ν := fun s y => nativeRowMeasure (μ s) (k s y)
    nativeDiscPointCurveOrder S q T μ k ∧
    (∀ R, nativeDiscHeatEvolution S T R → ∀ s ∈ Ioo 0 T,
      let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
      nativeDiscPointProbability (μ s) q id T (R s) (k s) ∧
      nativeDiscPointDualGap (μ s) (k s)) ∧
    let G := fun s y z =>
      let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (ν s y) (ν s z)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
    nativeDiscPointGapOrder (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
    CurveRetained m' q h T G ∧
    let X₁ := UniformSpace.Completion Y
    ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
      nativeDiscPointRate g T (fun x : Y => (x : X₁)) ∧
      ∃ e₁ : X₁ ≃ₜ N, (∀ x : Y, e₁ x = q x) ∧
        (∀ u : X₁ → N, Continuous u → (∀ x : Y, u x = q x) → u = e₁) ∧
        nativeDiscPointJoint g T q e₁ G ∧
        CurveOpenDistance m' q h T G (fun x : Y => (x : X₁)) ∧
        (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (dist (e₁.symm y) (e₁.symm z))) ∧
        (∀ s ∈ Ioo 0 T,
          let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
          let C := UniformSpace.Completion Y
          letI : MeasurableSpace C := borel C
          let ρ := fun y => (ν s y).map (fun x : Y => (x : C))
          ∀ y z, IsGreatest {a : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
            |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = a} (G s y z)) ∧
        ∃ L : ℝ → MMPCheck.Slice.{0} X₁,
          (∀ t ∈ Ioo (-T) 0, MMPCheck.Represents (g (T + t)) p r e₁ (L t)) ∧
          let π := fun t => (L t).map
          let E := graphError π
          let H := fun t => ghDist (L t).space X₁
          let R := fun t => ⨆ y, diam ((π t) ⁻¹' {y})
          markedAt π (𝓝[<] 0) ∧ (∀ t, H t ≤ E t / 2 ∧ R t ≤ E t) ∧
            Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H (𝓝[<] 0) (𝓝 0) ∧
            Tendsto R (𝓝[<] 0) (𝓝 0)

set_option maxHeartbeats 1400000 in
-- Keep all witnesses on the same two complex point spaces.
/-- The incoming limit and both heat extrema for the given proper solution
on the separately labelled analytic manifold. The open in the retained limit can be any
nonempty algebraic open of the target. -/
theorem _root_.MMPCheck.Projective.incoming_labelled_curve
    {n t : ℕ} {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X']
    (π : X ⟶ X')
    (j : X ⟶ Proj (grading n)) [IsClosedImmersion j]
    (i' : X' ⟶ Proj (grading t)) [IsClosedImmersion i'] (s' : X' ⟶ Sℂ)
    (ht : i' ≫ projectiveBase t = s') (hj : j ≫ projectiveBase n = π ≫ s')
    (hd : Order.krullDim X = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hb : ∃ O : X'.Opens, Nonempty O ∧ IsIso (π ∣_ O))
    (hn' : ∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) :
    IsIso π ∧ (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧
    let Y := OverPoint (π ≫ s')
    let N := OverPoint s'
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    let q := complexPointMap (π ≫ s') s' π rfl
    let m := fun y : Y => π (underlyingPoint (π ≫ s') y)
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y, ∃ _ : ConnectedSpace Y,
    ∃ _ : CompactSpace N, ∃ _ : T2Space N, ∃ _ : ConnectedSpace N,
    ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
    ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (n + 1) → ℂ),
      Topology.IsClosedEmbedding f ∧
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
    ∃ f' : OverPoint s' → Projectivization ℂ (Fin (t + 1) → ℂ),
      Topology.IsClosedEmbedding f' ∧
      (∀ (y : OverPoint s') (P : MvPolynomial (Fin (t + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i' (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f' y).rep P = 0)) ∧
    ∀ (F : Type uChart) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
      Module.finrank ℂ F = 1 →
    ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y,
      nativeDiscPointCompatible n j F (fun y : Y => y.val) ∧
      ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]
        (p : Z → Y), Function.Bijective p → AnalyticGerms F (fun y => (f y).rep) p →
      ∃ a : Z ≃ₜ Y, (∀ z, a z = p z) ∧
        (∃! b : Z ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ Y, ∀ z, b z = p z) ∧
      ∃ _ : CompactSpace Z, ∃ _ : T2Space Z, ∃ _ : ConnectedSpace Z,
      ∀ {ι η : Type*} (A : KahlerCover (fun y => (f y).rep) ι)
        (B : KahlerCover (fun y => (f' y).rep) η),
      ∃ B₀ B₁ : Form F Z 2, ModelsCover A p B₀ ∧ ModelsCover B (q ∘ p) B₁ ∧
        (∀ C, ModelsCover A p C → C = B₀) ∧ (∀ C, ModelsCover B (q ∘ p) C → C = B₁) ∧
        letI : MeasurableSpace Z := borel Z
        letI : BorelSpace Z := ⟨rfl⟩
        ∀ T : ℝ, 0 < T → ∀ (ν : Measure Z)
          (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
          (φ : ℝ → C^∞⟮𝓘(ℝ, F), Z; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Z),
          DensitySlope ν E (T⁻¹ • (B₁ - B₀)) →
          CurveSolution T B₀ B₁ ν φ g → LabelledHeat g p q T (m ∘ p) := by
  let ℬ := gradeℂ n
  let 𝒞 := gradeℂ t
  let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let v₁ : Fin (t + 1) → MvPolynomial (Fin (t + 1)) ℂ := MvPolynomial.X
  let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
  let h₁ : ∀ i, v₁ i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
  have cn := native_disc_marking_pointgrading n
  have ct := native_disc_marking_pointgrading t
  have := ct.2.2.2.2.1
  have : IsProper s' := by
    rw [← ht]
    change IsProper (i' ≫ baseℂ t)
    infer_instance
  obtain ⟨hp, hp', _, _⟩ := cn.2.2.2.2.2 j π s' hj
  let c := Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n))
  have : IsIso c := cn.2.2.2.1
  have hbase : π ≫ s' ≫ inv c = j ≫ Proj.toSpecZero ℬ := by
    rw [← Category.assoc, ← hj]
    change (j ≫ Proj.toSpecZero ℬ ≫ c) ≫ inv c = _
    simp
  obtain ⟨hi, hcurve⟩ := (native_disc_iso_marking_pointkltinitial.{0, 0, 0, 0, _, 0, 0} ℬ).1
    w hw cn.2.1 π s' (inv c) j hbase hb ⟨hd.le, hn⟩ hn'
  have hcharts := native_disc_marking_pointcurvecharts.{uChart} n j (π ≫ s') hj hd hn
  refine ⟨hi, hcharts.2.1, ?_⟩
  intro Y N
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro r m₀
  obtain ⟨_, cy, ty, tn, cn', e₀, he₀, H₀⟩ := curve_heat_application.{uChart} n t π j i' s'
    ht hj hd hn ((native_disc_marking_pointbirational π).1 hb) hn'
  have chy : ConnectedSpace Y := original_connected (π ≫ s') ⟨n, j, inferInstance, hj⟩
  have chn : ConnectedSpace N := e₀.surjective.connectedSpace e₀.continuous
  obtain ⟨f, hf, hl, f', hf', hl', Hcov⟩ := labelled_covers.{uChart, _, _} π j i' s' ht hj
  refine ⟨cy, ty, chy, cn', tn, chn, e₀, he₀, f, hf, hl, f', hf', hl', ?_⟩
  intro F _ _ _ hF
  obtain ⟨cY, hm, hc, _⟩ := H₀ F hF
  refine ⟨cY, hm, hc, ?_⟩
  intro Z _ _ _ p hbij hgerm
  obtain ⟨a, ha, hZ, hdif, k, hw', hr⟩ :=
    curve_labels (F := F) (π ≫ s') j hj f hf hl hc p hbij hgerm
  have cz : CompactSpace Z := a.symm.compactSpace
  have tz : T2Space Z := a.symm.t2Space
  have chz : ConnectedSpace Z := a.symm.surjective.connectedSpace a.symm.continuous
  refine ⟨a, ha, hdif, cz, tz, chz, ?_⟩
  have hpz : Continuous p := a.continuous.congr ha
  let q := r ∘ p
  have hq : Continuous q := (e₀.continuous.congr he₀).comp hpz
  obtain ⟨e, he, _, H⟩ := hcurve (Equiv.ofBijective p hbij) (Equiv.refl N) hq
  let m := fun z : Z => (p z).val (IsLocalRing.closedPoint ℂ)
  let ε := fun z : Z => nativeDiscPointEvaluation (p z).val
  intro ι η A B
  obtain ⟨aX, PX, aY, PY, hx, hy, hcvr⟩ := Hcov A B
  have hx' := (native_disc_marking_pointatlas ℬ (𝟙 X) (π ≫ s') j w hw aX PX hx
    (fun x : Z => (p x).val) (fun x => by
      change ((p x).val ≫ 𝟙 X) ≫ π ≫ s' = 𝟙 _
      rw [Category.comp_id]
      exact (p x).property) hZ.1).1
  simp only [Category.id_comp] at hx'
  have hy' := (native_disc_marking_pointatlas 𝒞 π s' i' v₁ h₁ aY PY hy
    (fun x : Z => (p x).val) (fun x => by rw [Category.assoc]; exact (p x).property) hZ.1).1
  obtain ⟨B₀, h₀, _⟩ := native_disc_marking_pointcurveforms n j m ε
    (fun x => aX (p x).val) (fun x => PX (p x).val) hZ.1 hx'
  obtain ⟨B₁, h₁', _⟩ := native_disc_marking_pointcurveforms t (π ≫ i') m ε
    (fun x => aY ((p x).val ≫ π)) (fun x => PY ((p x).val ≫ π)) hZ.1 hy'
  obtain ⟨ha₀, ha₁⟩ := hcvr p hpz F hZ B₀ B₁ h₀ h₁'
  refine ⟨B₀, B₁, ha₀, ha₁, fun _ h => cover_form_unique hpz h ha₀,
    fun _ h => cover_form_unique hq h ha₁, ?_⟩
  as_aux_lemma =>
    let : MeasurableSpace Z := borel Z
    have : BorelSpace Z := ⟨rfl⟩
    intro T hT ν E φ g hχ hs
    have hmid : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    obtain ⟨_, _, _, hpot⟩ := curve_scalar_inputs hF hmid h₀.1 h₁'.1 E hχ hs
    refine ⟨hT, ?_⟩
    intro t₀ ht
    let χ := T⁻¹ • (B₁ - B₀)
    obtain ⟨_, _, _, _, _, _, _, _, _, hsol, _, _, H⟩ :=
      H T t₀ ht g B₀ χ B₀ B₁ φ hF hpot k hw' hr h₀.2 𝒞 i' v₁ h₁ ct.2.1 h₁'.2
    intro D S
    obtain ⟨h, h₀', _, _, _, _, P, hp, _, hc, k, hk, _, _, hlim⟩ := H
    have hprop := (native_disc_iso_marking_pointcompactsharp.{0, 0, uChart, 0}).2
      S T (fun _ h => h) hsol P hp hc
    have hsrc := (native_disc_marking_pointsource.{_, _, 0, 0, 0, _} g T).2 q e he
    refine ⟨labelled_source a p ha r hsrc, hsol, hprop, ?_⟩
    intro μ
    have hdq : DenseRange q := (funext he : ⇑e = q) ▸ e.surjective.denseRange
    obtain ⟨hall, hgap⟩ :=
      native_disc_marking_pointcurveorder S T (ht.1.trans ht.2) hprop q hdq μ k P hp hk
    refine ⟨h, h₀', P, hp, k, hk, ?_⟩
    intro ν
    refine ⟨hall, fun R hR => (hall R hR).2, ?_⟩
    let : PseudoMetricSpace Z := h.toPseudoMetricSpace
    obtain ⟨hc, hn, hr, hjoint⟩ :=
      native_disc_marking_pointmarkedcurve g h T (ht.1.trans ht.2) h₀'
    have horder := hgap h hlim.1
    obtain ⟨e₁, he₁, hu₁, hjt⟩ := hjoint q _ hlim.1
    have hret := labelled_retained π s' ⟨n, j, inferInstance, hj⟩ a p ha hlim.2
    refine ⟨hlim.1, horder, hret, hc, hn, hr, e₁, he₁, hu₁, hjt, ?_⟩
    obtain ⟨hlub, hmax, L, rep, hrest⟩ := curve_marked_family q S (ht.1.trans ht.2) hsrc hp k hall
      (fun y : Z => (y : UniformSpace.Completion Z)) horder e₁ he₁ hjt
    have hopen := curve_open_distance hret (fun z : Z => (z : UniformSpace.Completion Z))
      UniformSpace.Completion.denseRange_coe e₁ he₁ hjt.1 hlub
    exact ⟨hopen, hlub, hmax, L, fun t h => labelled_represents a p ha r _ e₁ (rep t h), hrest⟩

end DifferentialGeometry.PDE.RicciFlow
end
