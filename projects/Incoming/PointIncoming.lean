/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the incoming comparison for a point.
-/
import PointAtlas
import PointScheme
import ZeroFamily
import AtlasMetric
import ConnectedProjective
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbirational

/-! # The incoming theorem on the original zero-dimensional projective model

Construct the zero-dimensional manifolds on the actual ordinary complex
points. Every path of metrics is the stationary solution. The terminal
metric on the target gives the same completion under the supplied marking.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Manifold
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints
open Set Filter Metric GromovHausdorff MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "IC" => 𝓘(ℂ, PointModel)
local notation "II" => 𝓘(ℝ, PointModel)

/-- The heat rows and markings on the actual point carrier. The
proper-time maximum and time supremum both use the Dirac rows. -/
def PointHeat {Y N : Type} [TopologicalSpace Y] [TopologicalSpace N]
    [ConnectedSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace PointModel Y] [IsManifold IC ∞ Y]
    (q : Y → N) (h : SmoothRiemannianMetric II Y)
    {I : RealTimeInterval} (S : SolutionOn (I := II) (M := Y) I) (T : ℝ) : Prop :=
    let P := fun (_ _ : ℝ) (f : Y →ᵇ ℝ) => f
    nativeDiscPointHeat S T P ∧ nativeDiscPointSource S.family.metric T id q ∧
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let g := S.family.metric
    let μ := fun s => riemannianVolumeMeasure II Y (g s)
    ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
      (∀ s ∈ Ioo 0 T, ∀ y x, nativeRowMeasure (μ s) (k s y) = Measure.dirac x) ∧
      let ν := fun s y => nativeRowMeasure (μ s) (k s y)
      let G := fun s y z =>
        let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
        nativeDiscCompletedGap (ν s y) (ν s z)
      (∀ s y z, G s y z = 0) ∧
      let : PseudoMetricSpace Y := h.toPseudoMetricSpace
      let Z := UniformSpace.Completion Y
      letI : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
      nativeDiscMarkedLimit (fun y : Y => (y : Z)) q T G ∧
      ∃ hc : CompactSpace Z, let : CompactSpace Z := hc
      ∃ e : Z ≃ₜ N, (∀ x : Y, e x = q x) ∧
        (∀ y z, dist (e.symm y) (e.symm z) = 0) ∧ nativeDiscPointJoint g T q e G ∧
        (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (dist (e.symm y) (e.symm z))) ∧
        (∀ s ∈ Ioo 0 T,
          let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
          let C := UniformSpace.Completion Y
          letI : MeasurableSpace C := borel C
          let ρ := fun y => (ν s y).map (fun x : Y => (x : C))
          ∀ y z, IsGreatest {a : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
            |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = a} (G s y z)) ∧
        ∃ L : ℝ → Slice.{0} Z, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) id q e (L t)) ∧
          let π := fun t => (L t).map
          let E := graphError π
          let H := fun t => ghDist (L t).space Z
          let R := fun t => ⨆ y, diam ((π t) ⁻¹' {y})
          markedAt π (𝓝[<] 0) ∧ (∀ t ∈ Ioo (-T) 0, E t = 0) ∧
            (∀ t, H t ≤ E t / 2 ∧ R t ≤ E t) ∧
            Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H (𝓝[<] 0) (𝓝 0) ∧
            Tendsto R (𝓝[<] 0) (𝓝 0)

/-- A projective embedding over the complex numbers makes the supplied
structure morphism proper. -/
theorem point_proper {X : Scheme.{0}} (s : X ⟶ Sℂ) (hs : HasProjectiveEmbedding s) :
    IsProper s := by
  obtain ⟨n, i, hi, eq⟩ := hs
  have : IsProper (projectiveBase n) := relativeBase_proper (Fin (n + 1)) ℂ
  rw [← eq]
  infer_instance

set_option maxHeartbeats 600000 in
-- Keep the actual complex points, the two completions and the physical rows together.
/-- Every nonempty target open is the entire target. The same supplied
map identifies both completions, all heat rows and the signed slices. -/
theorem incoming_on_point {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X']
    (π : X ⟶ X') (s' : X' ⟶ Sℂ)
    (hp : HasProjectiveEmbedding (π ≫ s')) (hp' : HasProjectiveEmbedding s')
    (hd : Order.krullDim X = 0)
    (hb : ∃ G : X'.Opens, Nonempty G ∧ IsIso (π ∣_ G)) :
    IsIso π ∧ Order.krullDim X' = 0 ∧
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧
    (∀ y : X', IsRegularLocalRing (X'.presheaf.stalk y)) ∧
    (∀ G : X'.Opens, Nonempty G → G = ⊤) ∧
    let Y := OverPoint (π ≫ s')
    let N := OverPoint s'
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    let q := complexPointMap (π ≫ s') s' π rfl
    ∃ _ : Subsingleton Y, ∃ _ : Subsingleton N,
    ∃ _ : ConnectedSpace Y, ∃ _ : T2Space Y, ∃ _ : CompactSpace Y,
    ∃ _ : ConnectedSpace N, ∃ _ : T2Space N, ∃ _ : CompactSpace N,
    ∃ _ : ChartedSpace PointModel Y, ∃ _ : IsManifold IC ∞ Y,
    ∃ _ : ChartedSpace PointModel N, ∃ _ : IsManifold IC ∞ N,
    ∃ (h : SmoothRiemannianMetric II Y) (hN : SmoothRiemannianMetric II N),
    (∀ k : SmoothRiemannianMetric II Y, k = h) ∧
    (∀ k : SmoothRiemannianMetric II N, k = hN) ∧
    ∃ b : Y ≃ₘ⟮II, II⟯ N, (∀ x, b x = q x) ∧
    ContMDiff IC IC ∞ b ∧ ContMDiff IC IC ∞ b.symm ∧
    h = Diffeomorph.pullbackMetricCross hN b ∧
    (let : PseudoMetricSpace Y := h.toPseudoMetricSpace
     let : PseudoMetricSpace N := hN.toPseudoMetricSpace
     Isometry (q : Y → N) ∧
     ∃! e : UniformSpace.Completion Y ≃ᵢ UniformSpace.Completion N,
       ∀ x : Y, e x = (q x : UniformSpace.Completion N)) ∧
    ∀ (g : ℝ → SmoothRiemannianMetric II Y) (T τ : ℝ) (hτ : τ ∈ Ioo 0 T),
    g = (fun _ => h) ∧
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let S : SolutionOn (I := II) (M := Y) I := { base := { metric := g } }
    IsSolutionOn S ∧ nativeDiscPointLimit g h T ∧
    PointHeat q h S T := by
  have := point_proper _ hp
  have := point_proper _ hp'
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  obtain ⟨hi, hd', _hy, hy, _hn, hn, point⟩ :=
    zero_application.{0} ordinaryTopology π s' hd ((native_disc_marking_pointbirational π).1 hb)
  obtain ⟨hr, ho⟩ := point_scheme X' hd'
  refine ⟨hi, hd', (point_scheme X hd).1, hr, ho, ?_⟩
  intro Y N q
  obtain ⟨e, he⟩ := point.1
  obtain ⟨cy, ty, ky, H⟩ := zero_marked_family q point
  have cn := e.surjective.connectedSpace e.continuous
  have tn := e.t2Space
  have kn := e.compactSpace
  obtain ⟨ay, my, h, hu, hflow⟩ := point_atlas Y
  obtain ⟨an, mn, hN, hv, _⟩ := point_atlas N
  let b : Y ≃ₘ⟮II, II⟯ N :=
    ⟨e.toEquiv, contMDiff_of_discreteTopology, contMDiff_of_discreteTopology⟩
  have hq : (b : Y → N) = q := funext he
  have eh := (hu (Diffeomorph.pullbackMetricCross hN b)).symm
  refine ⟨hy, hn, cy, ty, ky, cn, tn, kn, ay, my, an, mn, h, hN, hu, hv, b, he,
    contMDiff_of_discreteTopology, contMDiff_of_discreteTopology, eh, ?_, ?_⟩
  · rw [eh, ← hq]
    have hf := atlas_completion b hN
    exact ⟨hf.1, hf.2.1⟩
  intro g T τ hτ
  obtain ⟨hg, hS, hlim⟩ := hflow g T τ hτ
  refine ⟨hg, ?_⟩
  intro I S
  exact ⟨hS, hlim, H S h T (hτ.1.trans hτ.2)⟩

end MMPCheck
end
