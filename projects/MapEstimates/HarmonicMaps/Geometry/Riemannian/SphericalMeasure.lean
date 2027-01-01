/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Topology.Connected.FiniteEDistance
import Mathlib.Topology.MetricSpace.Basic
import HarmonicMaps.MeasureTheory.SphericalHausdorff

/-! # Spherical measure in the original Riemannian distance

The canonical connected component has a metric with the original topology
and extended distance. Its spherical measure is exactly the ambient
geodesic-ball covering limit: centers and radii are unchanged, and balls
missing the component are discarded without positive-cost padding.
No global connectedness, completeness or finite-mass assumption is used.

Source: Chow--Jiang--Naber, Chapter2, c:spherical:riemannian_parameter_image,
working revision V198.
-/

noncomputable section

open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem ball_subset_connectedComponentOpen_of_mem
    (g : SmoothRiemannianMetric I M) (p : M) {x : M}
    (hx : x ∈ connectedComponentOpen (I := I) p) (r : ℝ) :
    riemannianBallOf g x r ⊆ connectedComponentOpen (I := I) p := by
  intro y hy
  have hyx := DifferentialGeometry.Geometry.Metric.edistOf_ball_subset_connCompOpen g x r hy
  change y ∈ connectedComponent p
  rw [connectedComponent_eq hx]
  exact hyx

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem center_mem_connectedComponentOpen_of_ball_meets
    (g : SmoothRiemannianMetric I M) (p : M) {x y : M} {r : ℝ}
    (hy : y ∈ connectedComponentOpen (I := I) p)
    (hyx : y ∈ riemannianBallOf g x r) :
    x ∈ connectedComponentOpen (I := I) p := by
  apply ball_subset_connectedComponentOpen_of_mem g p hy r
  change riemannianEDistOf g y x < ENNReal.ofReal r
  rw [riemannianEDistOf_comm g y x]
  exact hyx

/-- The canonical component admits its original finite distance as a metric,
with the original subtype topology and the same intrinsic open-component balls.
Finiteness is proved on this component before taking any real-valued distance. -/
theorem exists_metricSpace_connectedComponentOpen
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ m : MetricSpace (connectedComponentOpen (I := I) p),
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (connectedComponentOpen (I := I) p)) ∧
      (∀ x y : connectedComponentOpen (I := I) p,
        @edist _ m.toEDist x y = riemannianEDistOf g (x : M) (y : M)) ∧
      (∀ (x : connectedComponentOpen (I := I) p) (r : ℝ),
        @Metric.ball _ m.toPseudoMetricSpace x r =
          riemannianBallOf (g.restrictOpen (connectedComponentOpen (I := I) p)) x r) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let : RegularSpace M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : (x : M) → NormedAddCommGroup (TangentSpace I x) := fun x =>
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : (x : M) → InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    InnerProductSpace.ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let C := connectedComponentOpen (I := I) p
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I) p
  have hfinite : ∀ x y : C, edist x y ≠ ⊤ :=
    DifferentialGeometry.Analysis.edist_ne_top_of_preconnected
  let m : MetricSpace C := EMetricSpace.toMetricSpace hfinite
  refine ⟨m, rfl, fun _ _ => rfl, ?_⟩
  let : MetricSpace C := m
  intro x r
  rw [← Metric.eball_ofReal]
  ext y
  change riemannianEDistOf g (y : M) (x : M) < ENNReal.ofReal r ↔
    riemannianEDistOf (g.restrictOpen C) x y < ENNReal.ofReal r
  rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p x y,
    riemannianEDistOf_comm g (y : M) (x : M)]

/-- A ball in the canonical component is exactly the original ambient geodesic
ball. This statement concerns the actual restricted metric, not an artificial
path distance on a smaller carrier. All real radii, including zero, are allowed. -/
theorem image_riemannianBall_restrictOpen_connectedComponent
    (g : SmoothRiemannianMetric I M) (p : M)
    (x : connectedComponentOpen (I := I) p) (r : ℝ) :
    (Subtype.val : connectedComponentOpen (I := I) p → M) ''
        riemannianBallOf (g.restrictOpen (connectedComponentOpen (I := I) p)) x r =
      riemannianBallOf g (x : M) r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change riemannianEDistOf g (x : M) (z : M) < ENNReal.ofReal r
    rw [← DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p x z]
    exact hz
  · intro hy
    have hyC := ball_subset_connectedComponentOpen_of_mem g p x.property r hy
    refine ⟨⟨y, hyC⟩, ?_, rfl⟩
    change riemannianEDistOf
      (g.restrictOpen (connectedComponentOpen (I := I) p)) x ⟨y, hyC⟩ <
        ENNReal.ofReal r
    rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p x ⟨y, hyC⟩]
    exact hy

/-- A cover of a set in one component restricts by discarding exactly the balls
whose centers are outside that component. Centers, radii and all retained balls
are unchanged. No countability or positivity assumption is needed for the set
identity; countable positive-radius covers specialize directly without padding. -/
theorem riemannianBall_cover_restrictOpen_connectedComponent_iff
    (g : SmoothRiemannianMetric I M) (p : M) {ι : Type*}
    (x : ι → M) (r : ι → ℝ) {S : Set M}
    (hS : S ⊆ connectedComponentOpen (I := I) p) :
    (S ⊆ ⋃ i, riemannianBallOf g (x i) (r i)) ↔
      ((Subtype.val : connectedComponentOpen (I := I) p → M) ⁻¹' S ⊆
        ⋃ i : {i : ι // x i ∈ connectedComponentOpen (I := I) p},
          riemannianBallOf
            (g.restrictOpen (connectedComponentOpen (I := I) p))
            ⟨x i, i.property⟩ (r i)) := by
  constructor
  · intro hcover y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy)
    have hiC := center_mem_connectedComponentOpen_of_ball_meets g p y.property hi
    refine mem_iUnion.mpr ⟨⟨i, hiC⟩, ?_⟩
    change riemannianEDistOf
      (g.restrictOpen (connectedComponentOpen (I := I) p)) ⟨x i, hiC⟩ y <
        ENNReal.ofReal (r i)
    rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p ⟨x i, hiC⟩ y]
    exact hi
  · intro hcover y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (show
      (⟨y, hS hy⟩ : connectedComponentOpen (I := I) p) ∈
        (Subtype.val : connectedComponentOpen (I := I) p → M) ⁻¹' S from hy))
    refine mem_iUnion.mpr ⟨i.val, ?_⟩
    change riemannianEDistOf g (x i) y < ENNReal.ofReal (r i)
    rw [← DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p
      ⟨x i, i.property⟩ ⟨y, hS hy⟩]
    exact hi

end DifferentialGeometry.Geometry.Riemannian

end

noncomputable section

open Set Metric MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem component_metric_ball_eq_preimage
    (g : SmoothRiemannianMetric I M) (p : M)
    (m : MetricSpace (connectedComponentOpen (I := I) p))
    (hm : ∀ x y : connectedComponentOpen (I := I) p,
      @edist _ m.toEDist x y = riemannianEDistOf g (x : M) (y : M))
    (x : connectedComponentOpen (I := I) p) (r : ℝ) :
    @Metric.ball _ m.toPseudoMetricSpace x r =
      (Subtype.val : connectedComponentOpen (I := I) p → M) ⁻¹'
        riemannianBallOf g (x : M) r := by
  let : MetricSpace (connectedComponentOpen (I := I) p) := m
  let : TopologicalSpace (connectedComponentOpen (I := I) p) :=
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  rw [← Metric.eball_ofReal]
  ext y
  change edist y x < ENNReal.ofReal r ↔
    riemannianEDistOf g (x : M) (y : M) < ENNReal.ofReal r
  rw [hm y x, riemannianEDistOf_comm g (y : M) (x : M)]

/-- Fixed-scale locality is only a proof device for the measure identity.
Discarding outside-center indices does not add a cost at exponent zero. -/
private theorem component_sphericalContent_eq_ballCover
    (g : SmoothRiemannianMetric I M) (p : M)
    (m : MetricSpace (connectedComponentOpen (I := I) p))
    (hm : ∀ x y : connectedComponentOpen (I := I) p,
      @edist _ m.toEDist x y = riemannianEDistOf g (x : M) (y : M))
    (k : ℕ) (δ : ℝ) (S : Set M)
    (hS : S ⊆ connectedComponentOpen (I := I) p) :
    @Measure.sphericalHausdorffContent (connectedComponentOpen (I := I) p) m k δ
        ((Subtype.val : connectedComponentOpen (I := I) p → M) ⁻¹' S) =
      ⨅ (J : Set ℕ) (x : J → M) (r : J → ℝ) (_ : ∀ i, 0 < r i)
        (_ : ∀ i, r i ≤ δ) (_ : S ⊆ ⋃ i, riemannianBallOf g (x i) (r i)),
          ∑' i, ENNReal.ofReal (r i) ^ k := by
  classical
  let C := connectedComponentOpen (I := I) p
  let : MetricSpace C := m
  have hball (x : C) (r : ℝ) :
      ball x r = (Subtype.val : C → M) ⁻¹' riemannianBallOf g (x : M) r :=
    component_metric_ball_eq_preimage g p m hm x r
  refine le_antisymm ?_ ?_
  · refine le_iInf fun J => le_iInf fun x => le_iInf fun r =>
      le_iInf fun hr => le_iInf fun hrδ => le_iInf fun hcover => ?_
    let Jc := {i : J // x i ∈ C}
    let xc : Jc → C := fun i => ⟨x i, i.property⟩
    have hrestricted :=
      (riemannianBall_cover_restrictOpen_connectedComponent_iff g p x r hS).mp hcover
    have hcoverC : (Subtype.val : C → M) ⁻¹' S ⊆
        ⋃ i : Jc, ball (xc i) (r i) := by
      intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hrestricted hy)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [hball]
      change (y : M) ∈ riemannianBallOf g (x i) (r i)
      rw [← image_riemannianBall_restrictOpen_connectedComponent g p
        (xc i) (r i)]
      exact ⟨y, hi, rfl⟩
    calc
      Measure.sphericalHausdorffContent k δ ((Subtype.val : C → M) ⁻¹' S) ≤
          ∑' i : Jc, ENNReal.ofReal (r i) ^ k :=
        Measure.sphericalHausdorffContent_le_tsum_of_ball_cover k δ _ xc
          (fun i : Jc => r i) (fun i => hr i) (fun i => hrδ i) hcoverC
      _ ≤ ∑' i : J, ENNReal.ofReal (r i) ^ k :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (show Function.Injective (Subtype.val : Jc → J) from Subtype.coe_injective)
          (fun i => ENNReal.ofReal (r i) ^ k)
  · unfold Measure.sphericalHausdorffContent
    refine le_iInf fun J => le_iInf fun x => le_iInf fun r =>
      le_iInf fun hr => le_iInf fun hrδ => le_iInf fun hcover => ?_
    have hcoverM : S ⊆ ⋃ i : J, riemannianBallOf g (x i : M) (r i) := by
      intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp
        (hcover (show (⟨y, hS hy⟩ : C) ∈ (Subtype.val : C → M) ⁻¹' S from hy))
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [hball] at hi
      exact hi
    exact iInf_le_of_le J (iInf_le_of_le (fun i => (x i : M))
      (iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le hrδ (iInf_le _ hcoverM)))))

/-- The canonical spherical measure on the supplied original-distance component
metric is exactly the literal positive-radius original geodesic-ball covering
limit. The set need not be measurable or have finite mass. -/
theorem sphericalHausdorffMeasure_connectedComponent_apply
    (g : SmoothRiemannianMetric I M) (p : M)
    (m : MetricSpace (connectedComponentOpen (I := I) p))
    (hm : ∀ x y : connectedComponentOpen (I := I) p,
      @edist _ m.toEDist x y = riemannianEDistOf g (x : M) (y : M))
    (k : ℕ) (S : Set M) (hS : S ⊆ connectedComponentOpen (I := I) p) :
    let : MetricSpace (connectedComponentOpen (I := I) p) := m
    let : TopologicalSpace (connectedComponentOpen (I := I) p) :=
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let : MeasurableSpace (connectedComponentOpen (I := I) p) :=
      @borel (connectedComponentOpen (I := I) p)
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let : @BorelSpace (connectedComponentOpen (I := I) p)
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (@borel (connectedComponentOpen (I := I) p)
          m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) := ⟨rfl⟩
    Measure.sphericalHausdorffMeasure k
        ((Subtype.val : connectedComponentOpen (I := I) p → M) ⁻¹' S) =
      ⨆ (δ : ℝ) (_ : 0 < δ),
        ⨅ (J : Set ℕ) (x : J → M) (r : J → ℝ) (_ : ∀ i, 0 < r i)
          (_ : ∀ i, r i ≤ δ) (_ : S ⊆ ⋃ i, riemannianBallOf g (x i) (r i)),
            ∑' i, ENNReal.ofReal (r i) ^ k := by
  let : MetricSpace (connectedComponentOpen (I := I) p) := m
  let : TopologicalSpace (connectedComponentOpen (I := I) p) :=
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace (connectedComponentOpen (I := I) p) :=
    @borel (connectedComponentOpen (I := I) p)
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : @BorelSpace (connectedComponentOpen (I := I) p)
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@borel (connectedComponentOpen (I := I) p)
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) := ⟨rfl⟩
  change Measure.sphericalHausdorffMeasure k
      ((Subtype.val : connectedComponentOpen (I := I) p → M) ⁻¹' S) = _
  rw [Measure.sphericalHausdorffMeasure_apply]
  apply iSup_congr
  intro δ
  apply iSup_congr
  intro _hδ
  exact component_sphericalContent_eq_ballCover g p m hm k δ S hS

end DifferentialGeometry.Geometry.Riemannian

end
