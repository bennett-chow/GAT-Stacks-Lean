/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.NestedBallProbability
import CheegerColdingNaber.Geometry.Measure.BallProbabilityMap
import CheegerColdingNaber.MeasureTheory.WeakConditioning
import CheegerColdingNaber.MeasureTheory.WeakMovingRestriction

/-! Interior source restrictions through an actual common isometric embedding. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
open _root_.Metric Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The smaller actual source probability, mapped through the original larger
ball embedding, is exactly the corresponding ambient conditional measure. -/
theorem map_interior_riemannianBallProbability_eq_cond
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {a s R : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hmargin : a + s ≤ R)
    (x : riemannianClosedBallOf g o R)
    (hx : (x : M) ∈ riemannianClosedBallOf g o a)
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M)) :
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    let hsub := riemannianClosedBallOf_subset_of_add_radius_le g ha hs.le hmargin hx
    (riemannianBallProbability g hg (x : M) s hs : Measure (riemannianClosedBallOf g (x : M) s)).map
      (e ∘ Set.inclusion hsub) =
      ((riemannianBallProbability g hg o R (by linarith)).map e : Measure Z)[|
        ball (e x) s] := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hed (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso : Isometry e := fun x y => (he x y).trans (hed x y).symm
  dsimp only
  have hpre : e ⁻¹' ball (e x) s =
      (Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹' riemannianBallOf g (x : M) s := by
    ext y
    change dist (e y) (e x) < s ↔ riemannianEDistOf g (x : M) y < ENNReal.ofReal s
    rw [← edist_lt_ofReal, he, riemannianEDistOf_comm]
  have hh := congrArg (fun σ : Measure (riemannianClosedBallOf g o R) => σ.map e)
    (map_inclusion_riemannianBallProbability_of_center_mem g hg o (x : M)
      ha hs hmargin hx)
  have hi : Measurable (Set.inclusion (show riemannianClosedBallOf g (x : M) s ⊆
      riemannianClosedBallOf g o R from
        riemannianClosedBallOf_subset_of_add_radius_le g ha hs.le hmargin hx)) :=
    (continuous_inclusion _).measurable
  rw [Measure.map_map heiso.continuous.measurable hi] at hh
  rw [← hpre, ProbabilityTheory.map_cond_preimage _ heiso.continuous.measurable
    measurableSet_ball] at hh
  exact hh

open Filter _root_.Topology

/-- Smaller normalized source balls converge through the original embeddings
when the limiting inner sphere is null and the inner mass is positive. -/
theorem tendsto_interior_riemannianBallProbability
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {a s R : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hmargin : a + s ≤ R)
    (x : ∀ i, riemannianClosedBallOf (g i) (o i) R)
    (hxa : ∀ i, (x i : M i) ∈ riemannianClosedBallOf (g i) (o i) a)
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (ν : ProbabilityMeasure Z) (p : Z)
    (hnull : (ν : Measure Z) (sphere p s) = 0)
    (hpos : (ν : Measure Z) (ball p s) ≠ 0) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let : Nonempty Z := ⟨p⟩
    let hsub (i : ℕ) := riemannianClosedBallOf_subset_of_add_radius_le (g i)
      ha hs.le hmargin (hxa i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R
      (by linarith)).map (e i)) atTop (𝓝 ν) →
    Tendsto (fun i => e i (x i)) atTop (𝓝 p) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (x i : M i) s hs).map
      (e i ∘ Set.inclusion (hsub i))) atTop
      (𝓝 ((ν.toFiniteMeasure.restrict (ball p s)).normalize)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : Nonempty Z := ⟨p⟩
  dsimp only
  intro hν hp
  let μs (i : ℕ) := (riemannianBallProbability (g i) (hg i) (o i) R
    (by linarith)).map (e i)
  let ps (i : ℕ) := e i (x i)
  have hweak := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hν
  have hpos' : ν.toFiniteMeasure (ball p s) ≠ 0 := by
    intro hz
    apply hpos
    simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      ENNReal.coe_zero] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hz
  have ht := FiniteMeasure.tendsto_normalize_restrict_ball_of_sphere_null
    hweak hp tendsto_const_nhds hnull hpos'
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  have hmap := map_interior_riemannianBallProbability_eq_cond
    (g i) (hg i) (o i) ha hs hmargin (x i) (hxa i) (e i) (he i)
  have hm : (μs i).toFiniteMeasure (ball (ps i) s) ≠ 0 := by
    intro hz
    have hz' : (μs i : Measure Z) (ball (ps i) s) = 0 := by
      simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        ENNReal.coe_zero] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hz
    have hh := congrArg (fun μ : Measure Z => μ univ) hmap
    change _ = ((μs i : Measure Z)[|ball (ps i) s]) univ at hh
    have hzcond : (μs i : Measure Z)[|ball (ps i) s] = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hz', smul_zero]
    rw [hzcond] at hh
    change _ = 0 at hh
    let : TopologicalSpace.MetrizableSpace (M i) := Manifold.metrizableSpace I (M i)
    let : T3Space (M i) := inferInstance
    let : RiemannianBundle (fun x : M i => TangentSpace I x) := ⟨(g i).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
      ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : MetricSpace (M i) := HopfRinow.riemMetricSpace (I := I) (M := M i)
    have heiso : Isometry (e i) := fun x y =>
      (he i x y).trans (IsRiemannianManifold.out (I := I) (x : M i) (y : M i)).symm
    have hecont := heiso.continuous
    have hisub : riemannianClosedBallOf (g i) (x i : M i) s ⊆
        riemannianClosedBallOf (g i) (o i) R :=
      riemannianClosedBallOf_subset_of_add_radius_le (g i) ha hs.le hmargin (hxa i)
    rw [Measure.map_apply (hecont.comp (continuous_inclusion hisub)).measurable
      MeasurableSet.univ, preimage_univ, measure_univ] at hh
    exact one_ne_zero hh
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only [Function.comp_apply]
  change (((μs i).toFiniteMeasure.restrict (ball (ps i) s)).normalize : Measure Z) = _
  rw [FiniteMeasure.toMeasure_normalize_restrict_eq_cond _ _ hm]
  exact hmap.symm
end DifferentialGeometry
