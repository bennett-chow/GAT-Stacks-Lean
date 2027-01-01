/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu's LinesProof and LinearProof in #2176.
-/
import CurveApplication
import CurveFamily
import CurveRetained

/-! # The incoming heat formula for a prescribed metric on a curve

Use the curve isomorphism, projective charts and endpoint forms of the
ordinary curve application. Start the heat argument with the given
metric and potential so that both extrema and the marked family refer
to the same proper-time slices.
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

open private compact_target_test from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreduction
open private lift_transition from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlift

open MMPCheck _root_.Metric _root_.GromovHausdorff

/-- For every choice of base time inside the solution interval, use
one family of heat rows for both distance formulas. The terminal space
is the completion for the limiting metric. The signed time of a proper
slice at s is s - T. Retention uses the given scheme-point map m'. -/
def _root_.MMPCheck.Projective.CurveHeat {F : Type uChart} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Y N : Type} [TopologicalSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    [CompactSpace Y] [TopologicalSpace N] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (q : Y → N) (T : ℝ) {X' : Scheme.{0}} (m' : Y → X') : Prop :=
  0 < T ∧ ∀ (t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
  let D := RealTimeInterval.openInterval 0 T t₀ ht
  let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
  nativeDiscPointSource g T id q ∧ IsSolutionOn S ∧ nativeDiscPointPropagation S T ∧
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
        (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (dist (e₁.symm y) (e₁.symm z))) ∧
        (∀ s ∈ Ioo 0 T,
          let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
          let C := UniformSpace.Completion Y
          letI : MeasurableSpace C := borel C
          let ρ := fun y => (ν s y).map (fun x : Y => (x : C))
          ∀ y z, IsGreatest {a : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
            |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = a} (G s y z)) ∧
        ∃ L : ℝ → MMPCheck.Slice.{0} X₁,
          (∀ t ∈ Ioo (-T) 0, MMPCheck.Represents (g (T + t)) id q e₁ (L t)) ∧
          let π := fun t => (L t).map
          let E := graphError π
          let H := fun t => ghDist (L t).space X₁
          let R := fun t => ⨆ y, diam ((π t) ⁻¹' {y})
          markedAt π (𝓝[<] 0) ∧ (∀ t, H t ≤ E t / 2 ∧ R t ≤ E t) ∧
            Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H (𝓝[<] 0) (𝓝 0) ∧
            Tendsto R (𝓝[<] 0) (𝓝 0)

set_option maxHeartbeats 800000 in
-- The nested chart and heat witnesses share the same manifold instances.
/-- The normal curve isomorphism and ordinary topology provide the common
charts. For each pair of projective atlases, the unique endpoint forms
work for every solution of the corresponding affine potential equation. -/
theorem _root_.MMPCheck.Projective.curve_heat_application :
  ∀ n t : ℕ,
    let ℬ := gradeℂ n
    let 𝒞 := gradeℂ t
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let v₁ : Fin (t + 1) → MvPolynomial (Fin (t + 1)) ℂ := MvPolynomial.X
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let h₁ : ∀ i, v₁ i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X')
      (j : X ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Sℂ), i' ≫ baseℂ t = s' → j ≫ baseℂ n = π ≫ s' →
      Order.krullDim X = 1 → (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      nativeDiscPointBirational π → (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      IsIso π ∧
      let Y := ptsℂ (π ≫ s')
      let N := ptsℂ s'
      letI := ordinaryTopology (π ≫ s')
      letI := ordinaryTopology s'
      let m := fun y : Y => y.val (IsLocalRing.closedPoint ℂ)
      let ε := fun y : Y => nativeDiscPointEvaluation y.val
      let q := fun y : Y => (⟨y.val ≫ π, by rw [Category.assoc]; exact y.property⟩ : N)
      ∃ _ : CompactSpace Y, ∃ _ : T2Space Y, T2Space N ∧ CompactSpace N ∧
      ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
      ∀ [ConnectedSpace Y] (F : Type uChart) [NormedAddCommGroup F] [NormedSpace ℂ F]
        [FiniteDimensional ℂ F], Module.finrank ℂ F = 1 →
        ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y,
        nativeDiscPointCompatible n j F (fun y : Y => y.val) ∧
        ∀ (aX : (Sℂ ⟶ X) → Fin (n + 1)) (PX : ∀ g, ({l // l ≠ aX g} → ℂ) → ℝ)
          (aY : (Sℂ ⟶ X') → Fin (t + 1)) (PY : ∀ g, ({l // l ≠ aY g} → ℂ) → ℝ),
        nativeDiscPointAtlas ℬ (π ≫ s') j w hw aX PX →
        nativeDiscPointAtlas 𝒞 s' i' v₁ h₁ aY PY →
        let VX := nativeDiscPointCurveForms (F := F) n j m ε
          (fun x => aX x.val) (fun x => PX x.val)
        let VY := nativeDiscPointCurveForms (F := F) t (π ≫ i') m ε
          (fun x => aY (x.val ≫ π)) (fun x => PY (x.val ≫ π))
        ∃ B₀ B₁ : Form F Y 2, VX B₀ ∧ VY B₁ ∧
          (∀ B, VX B → B = B₀) ∧ (∀ B, VY B → B = B₁) ∧
        ∀ (T t₀ : ℝ) (_ht : t₀ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
          (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
          nativeDiscPointPotential g B₀ (T⁻¹ • (B₁ - B₀)) B₀ B₁ φ T →
          CurveHeat g q T (fun y => π (m y)) := by
  intro n t ℬ 𝒞 w v₁ hw h₁ X X' _ _ π j _ i' _ s' hi hj hd hn hπ hn'
  have cn := native_disc_marking_pointgrading n
  have ct := native_disc_marking_pointgrading t
  have := ct.2.2.2.2.1
  have : IsProper s' := by rw [← hi]; infer_instance
  obtain ⟨hp, hp', _, _⟩ := cn.2.2.2.2.2 j π s' hj
  let c := Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n))
  have : IsIso c := cn.2.2.2.1
  have hbase : π ≫ s' ≫ inv c = j ≫ Proj.toSpecZero ℬ := by
    rw [← Category.assoc, ← hj]
    change (j ≫ Proj.toSpecZero ℬ ≫ c) ≫ inv c = _
    simp
  have hopen :=
    ((native_disc_marking_pointbirational π).2.1 (inferInstance : IsSeparated π)).2.mp hπ
  obtain ⟨hiπ, hcurve⟩ := (native_disc_iso_marking_pointkltinitial.{0, 0, 0, 0, _, 0, 0} ℬ).1
    w hw cn.2.1 π s' (inv c) j hbase hopen ⟨hd.le, hn⟩ hn'
  refine ⟨hiπ, ?_⟩
  intro Y N
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro m ε q
  obtain ⟨hsep, _⟩ := (native_disc_point_compact_reduction (@ordinaryTopology)).2
    ordinary_compact_lines
  obtain ⟨ty, cy, hy⟩ := hsep (π ≫ s') n j hj
  obtain ⟨tn, cn', hnline⟩ := hsep s' t i' hi
  refine ⟨cy, ty, tn, cn', ?_⟩
  have ay (y : Y) : y.val ≫ j ≫ baseℂ n = 𝟙 _ := by rw [hj]; exact y.property
  have ax (x : N) : x.val ≫ i' ≫ baseℂ t = 𝟙 _ := by rw [hi]; exact x.property
  have vy := native_disc_marking_pointreduction.{0}.1 n j (fun y : Y => y.val) ay
    (native_disc_marking_pointlines n j _ ay hy)
  have vx := native_disc_marking_pointreduction.{0}.1 t i' (fun x : N => x.val) ax
    (native_disc_marking_pointlines t i' _ ax hnline)
  have hc : Continuous q := compact_target_test s' t i' q (lift_transition π _ vy) vx
  obtain ⟨e, he, _, H⟩ := hcurve (Equiv.refl Y) (Equiv.refl N) hc
  refine ⟨e, he, ?_⟩
  intro _ F _ _ _ hF
  obtain ⟨cY, hm, hch⟩ :=
    (native_disc_marking_pointcurvecharts n j (π ≫ s') hj hd hn).2.2 hy F hF
  obtain ⟨k, hw', hr⟩ := hch.2
  refine ⟨cY, hm, native_disc_marking_pointcompatible n j F (fun y : Y => y.val) ?_, ?_⟩
  · exact fun p => ⟨k p, hw' p, hr p⟩
  intro aX PX aY PY hx hy VX VY
  have hx' := (native_disc_marking_pointatlas ℬ (𝟙 X) (π ≫ s') j w hw aX PX hx
    (fun x : Y => x.val) (fun x => by
      change (x.val ≫ 𝟙 X) ≫ π ≫ s' = 𝟙 _
      rw [Category.comp_id]
      exact x.property) hch.1).1
  simp only [Category.id_comp] at hx'
  have hy' := (native_disc_marking_pointatlas 𝒞 π s' i' v₁ h₁ aY PY hy
    (fun x : Y => x.val) (fun x => by rw [Category.assoc]; exact x.property) hch.1).1
  obtain ⟨B₀, h₀, hu₀⟩ := native_disc_marking_pointcurveforms n j m ε
    (fun x => aX x.val) (fun x => PX x.val) hch.1 hx'
  obtain ⟨B₁, h₁', hu₁⟩ := native_disc_marking_pointcurveforms t (π ≫ i') m ε
    (fun x => aY (x.val ≫ π)) (fun x => PY (x.val ≫ π)) hch.1 hy'
  refine ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, ?_⟩
  as_aux_lemma =>
    intro T tstar hstar g φ hpot
    refine ⟨hstar.1.trans hstar.2, ?_⟩
    intro t₀ ht
    let χ := T⁻¹ • (B₁ - B₀)
    obtain ⟨_, _, _, _, _, _, _, _, _, hsol, _, _, H⟩ :=
      H T t₀ ht g B₀ χ B₀ B₁ φ hF hpot k hw' hr h₀.2 𝒞 i' v₁ h₁ ct.2.1 h₁'.2
    intro D S
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    obtain ⟨h, h₀', _, _, _, _, P, hp, _, hc, k, hk, _, _, hlim⟩ := H
    have hprop := (native_disc_iso_marking_pointcompactsharp.{0, 0, uChart, 0}).2
      S T (fun _ h => h) hsol P hp hc
    have hsrc := (native_disc_marking_pointsource.{_, _, 0, 0, 0, _} g T).2 q e he
    refine ⟨hsrc, hsol, hprop, ?_⟩
    intro μ
    have hdq : DenseRange q := (funext he : ⇑e = q) ▸ e.surjective.denseRange
    obtain ⟨hall, hgap⟩ :=
      native_disc_marking_pointcurveorder S T (ht.1.trans ht.2) hprop q hdq μ k P hp hk
    refine ⟨h, h₀', P, hp, k, hk, ?_⟩
    intro ν
    refine ⟨hall, fun R hR => (hall R hR).2, ?_⟩
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    obtain ⟨hc, hn, hr, hjoint⟩ :=
      native_disc_marking_pointmarkedcurve g h T (ht.1.trans ht.2) h₀'
    have horder := hgap h hlim.1
    obtain ⟨e₁, he₁, hu₁, hjt⟩ := hjoint q _ hlim.1
    have hret := curve_retained π s' ⟨n, j, inferInstance, hj⟩ hlim.2
    refine ⟨hlim.1, horder, hret, hc, hn, hr, e₁, he₁, hu₁, hjt, ?_⟩
    exact curve_marked_family q S (ht.1.trans ht.2) hsrc hp k hall
      (fun y : Y => (y : UniformSpace.Completion Y)) horder e₁ he₁ hjt

end DifferentialGeometry.PDE.RicciFlow
end
