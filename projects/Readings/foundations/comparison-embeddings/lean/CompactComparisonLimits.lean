/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSmoothness
import DifferentialGeometry.Geometry.Comparison.HalfSquaredDistance.Gradient
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Real.Sqrt
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Moments.Variance
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Comp
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Differential

section

/-! # The marked isometry of two compact comparison limits -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.CompactComparisonLimits

open Filter Topology

open DifferentialGeometry
open scoped Manifold ContDiff

/-- Two ways of carrying the same metric to a manifold differ by an isometry.
Its underlying diffeomorphism is given by the two identifications themselves. -/
theorem transported_metrics_isometric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X M : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (h : SmoothRiemannianMetric I X) (Φ Ψ : X ≃ₘ⟮I, I⟯ M) :
    Diffeomorph.pullbackMetricCross (Diffeomorph.pullbackMetricCross h Ψ.symm) (Φ.symm.trans Ψ) =
      Diffeomorph.pullbackMetricCross h Φ.symm := by
  rw [Diffeomorph.pullbackMetricCross_trans]
  congr 1
  ext x
  simp
-- End of transported_metrics_isometric

/-- Bijections of two compact metric spaces with uniformly vanishing distance
distortion determine an isometry. Every fixed mark whose images converge is
carried to that limit by the same isometry. -/
theorem isometry_of_vanishing_distortion {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (Φ : ℕ → X ≃ Y) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ᶠ i in atTop, ∀ x z : X, |dist (Φ i x) (Φ i z) - dist x z| ≤ δ i) :
    ∃ F : X ≃ᵢ Y, ∀ (x : X) (y : Y), Tendsto (fun i => Φ i x) atTop (𝓝 y) → F x = y := by
  classical
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let f (x : X) := (u.map (fun i => Φ i x)).lim
  have hf (x : X) : Tendsto (fun i => Φ i x) (u : Filter ℕ) (𝓝 (f x)) :=
    (u.map (fun i => Φ i x)).le_nhds_lim
  have hδu := hδ.mono_left hu
  have hdu := hdis.filter_mono hu
  have hiso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x z
    have hlim := (((hf x).dist (hf z)).sub_const (dist x z)).abs
    have hzero := le_of_tendsto_of_tendsto hlim hδu (hdu.mono fun i hi => hi x z)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  have honto : Function.Surjective f := by
    intro y
    let x := (u.map (fun i => (Φ i).symm y)).lim
    have hx : Tendsto (fun i => (Φ i).symm y) (u : Filter ℕ) (𝓝 x) :=
      (u.map (fun i => (Φ i).symm y)).le_nhds_lim
    refine ⟨x, dist_eq_zero.mp ?_⟩
    have hbound : ∀ᶠ i in (u : Filter ℕ),
        dist (Φ i x) y ≤ dist x ((Φ i).symm y) + δ i := by
      filter_upwards [hdu] with i hi
      have h := (abs_le.mp (hi x ((Φ i).symm y))).2
      simpa only [Equiv.apply_symm_apply, sub_le_iff_le_add, add_comm (δ i)] using h
    have hzero := le_of_tendsto_of_tendsto ((hf x).dist (tendsto_const_nhds (x := y)))
      (((tendsto_const_nhds (x := x)).dist hx).add hδu) hbound
    exact le_antisymm (by simpa only [dist_self, zero_add] using hzero) dist_nonneg
  let F : X ≃ᵢ Y :=
    { toEquiv := Equiv.ofBijective f ⟨hiso.injective, honto⟩, isometry_toFun := hiso }
  exact ⟨F, fun x _ hy => tendsto_nhds_unique (hf x) (hy.mono_left hu)⟩
-- End of isometry_of_vanishing_distortion

end RicciFlow.CompactComparisonLimits

end

end

section

/-! # Intrinsic distance under a relative perturbation of the metric -/

noncomputable section

namespace RicciFlow.MetricComparison

open DifferentialGeometry
open scoped ENNReal ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M]

/-- A uniform relative error of the metric tensors gives the two square-root
bounds for the ordinary finite distances between every pair of points. -/
theorem distances_between_square_roots (g h : SmoothRiemannianMetric I M) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (herr : ∀ x v, |h.inner x v v - g.inner x v v| ≤ ε * g.inner x v v) (x y : M) :
    √(1 - ε) * (riemannianEDistOf g x y).toReal ≤ (riemannianEDistOf h x y).toReal ∧
      (riemannianEDistOf h x y).toReal ≤ √(1 + ε) * (riemannianEDistOf g x y).toReal := by
  have lo := le_edistOf_of_quad g h (sub_pos.mpr hε₁) (fun z v => by
    have := (abs_le.mp (herr z v)).1
    linarith) x y
  have hi := edistOf_le_of_quad g h (by linarith : (0 : ℝ) < 1 + ε) (fun z v => by
    have := (abs_le.mp (herr z v)).2
    linarith) x y
  have lo' := ENNReal.toReal_mono (riemannianEDistOf_ne_top h x y) lo
  have hi' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top g x y)) hi
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
    And.intro lo' hi'
-- End of distances_between_square_roots

/-- The same relative error bounds the absolute difference by the reference
distance times that error. Coincident endpoints are allowed. -/
theorem relative_distance_error (g h : SmoothRiemannianMetric I M) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (herr : ∀ x v, |h.inner x v v - g.inner x v v| ≤ ε * g.inner x v v) (x y : M) :
    |(riemannianEDistOf h x y).toReal - (riemannianEDistOf g x y).toReal| ≤
      ε * (riemannianEDistOf g x y).toReal := by
  have ⟨lo, hi⟩ := distances_between_square_roots g h hε hε₁ herr x y
  have hs₀ : 1 - ε ≤ √(1 - ε) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hε₁.le)]
  have hs₁ : √(1 + ε) ≤ 1 + ε := by
    exact (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith [sq_nonneg ε]⟩
  have low := (mul_le_mul_of_nonneg_right hs₀ ENNReal.toReal_nonneg).trans lo
  have high := hi.trans (mul_le_mul_of_nonneg_right hs₁ ENNReal.toReal_nonneg)
  rw [abs_le]
  constructor <;> linarith
-- End of relative_distance_error

end RicciFlow.MetricComparison

end

end

section

/-! # Recognizing a compact smooth limit from uniform metric convergence -/

noncomputable section

namespace RicciFlow.CompactComparisonLimits

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H V : Type*} [TopologicalSpace H] [TopologicalSpace V]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F V}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold J ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- On a compact manifold zeroth-order convergence of Riemannian metrics
controls the relative errors of all actual intrinsic distances at once. -/
theorem uniform_distances_of_metric_convergence
    (h ref : SmoothRiemannianMetric I X) (Hseq : ℕ → SmoothRiemannianMetric I X)
    (hc : MetricCPConvergenceOn Set.univ 0 Hseq h ref) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ i in atTop, ∀ x z : X,
      |(riemannianEDistOf (Hseq i) x z).toReal - (riemannianEDistOf h x z).toReal| ≤
        ε * (riemannianEDistOf h x z).toReal := by
  filter_upwards [hc.eventually_quadratic_bounds isCompact_univ hε] with i hi x z
  apply MetricComparison.relative_distance_error h (Hseq i) hε.le hε₁ _ x z
  intro y v
  obtain ⟨lo, up⟩ := hi y (mem_univ y) v
  rw [abs_le]
  constructor <;> linarith
-- End of uniform_distances_of_metric_convergence

/-- Compact connected manifolds bearing two uniform metric limits of the same
sequence of metrics, identified through genuine diffeomorphisms, are joined by
a homeomorphism preserving the Riemannian distance and all convergent marks. -/
theorem isometry_of_uniform_metric_pullbacks
    (h hRef : SmoothRiemannianMetric I X) (g gRef : SmoothRiemannianMetric J M)
    (G : ℕ → SmoothRiemannianMetric J M) (Φ : ℕ → X ≃ₘ⟮I, J⟯ M)
    (hg : MetricCPConvergenceOn Set.univ 0 G g gRef)
    (hh : MetricCPConvergenceOn Set.univ 0
      (fun i => Diffeomorph.pullbackMetricCross (G i) (Φ i)) h hRef) :
    ∃ f : X ≃ₜ M, (∀ x z, riemannianEDistOf g (f x) (f z) = riemannianEDistOf h x z) ∧
      ∀ x y, Tendsto (fun i => Φ i x) atTop (𝓝 y) → f x = y := by
  classical
  let : PseudoMetricSpace X := h.toPseudoMetricSpace
  let : MetricSpace X := MetricSpace.ofT0PseudoMetricSpace X
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let e (i : ℕ) := 1 / ((i : ℝ) + 1) / 2
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have hsmall (i : ℕ) : 0 < e i ∧ e i < 1 := by
    dsimp [e]
    constructor
    · positivity
    · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i]
  let Xmetric := fun i => Diffeomorph.pullbackMetricCross (G i) (Φ i)
  have hf (i : ℕ) := (uniform_distances_of_metric_convergence g gRef G hg
    (hsmall i).1 (hsmall i).2).and (uniform_distances_of_metric_convergence h hRef Xmetric hh
      (hsmall i).1 (hsmall i).2)
  choose N hN using fun i => eventually_atTop.mp (hf i)
  let j := fun i => max i (N i)
  have hj : Tendsto j atTop atTop := tendsto_atTop_mono (fun i => le_max_left i (N i)) tendsto_id
  let D := Metric.diam (Set.univ : Set M) + Metric.diam (Set.univ : Set X)
  have hdis (i : ℕ) (x z : X) : |dist (Φ (j i) x) (Φ (j i) z) - dist x z| ≤ e i * D := by
    have hp := hN i (j i) (le_max_right i (N i))
    have h₁ := hp.1 (Φ (j i) x) (Φ (j i) z)
    have h₂ := hp.2 x z
    dsimp only [Xmetric] at h₂
    rw [riemannianEDistOf_pullbackMetricCross] at h₂
    let d := (riemannianEDistOf (G (j i)) (Φ (j i) x) (Φ (j i) z)).toReal
    change |d - dist (Φ (j i) x) (Φ (j i) z)| ≤ e i * dist (Φ (j i) x) (Φ (j i) z) at h₁
    change |d - dist x z| ≤ e i * dist x z at h₂
    rw [abs_sub_comm d] at h₁
    calc
      _ ≤ |dist (Φ (j i) x) (Φ (j i) z) - d| + |d - dist x z| := abs_sub_le _ _ _
      _ ≤ e i * dist (Φ (j i) x) (Φ (j i) z) + e i * dist x z := add_le_add h₁ h₂
      _ ≤ e i * D := by
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hsmall i).1.le
        exact add_le_add
          (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
          (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
  have hd : Tendsto (fun i => e i * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const D
  obtain ⟨f, hf⟩ := isometry_of_vanishing_distortion (fun i => (Φ (j i)).toEquiv) _ hd
    (Eventually.of_forall hdis)
  refine ⟨f.toHomeomorph, fun x z => f.isometry x z, ?_⟩
  intro x y hy
  exact hf x y (hy.comp hj)
-- End of isometry_of_uniform_metric_pullbacks

end RicciFlow.CompactComparisonLimits

end

end

section

/-! Squared-distance coordinates and the first variation at a prescribed center. -/
noncomputable section
open Bundle Manifold Set Metric Filter
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Half the squared intrinsic distance to a fixed point, with the extended-distance
convention used by the underlying Riemannian metric. -/
def halfSquaredEDistOf (g : SmoothRiemannianMetric I M) (a y : M) : ℝ :=
  (1 / 2 : ℝ) * (riemannianEDistOf g y a).toReal ^ 2

theorem exists_open_smooth_halfSquaredEDistOf (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ a ∈ U, ContMDiffOn I 𝓘(ℝ) ∞ (halfSquaredEDistOf g a) U := by
  obtain ⟨U, hU, hp, hs⟩ := exists_open_contMDiff_riemannianEDistOf_sq g p
  refine ⟨U, hU, hp, fun a ha y hy => ContMDiffAt.contMDiffWithinAt ?_⟩
  exact contMDiffAt_const.mul ((hs.contMDiffAt ((hU.prod hU).mem_nhds ⟨hy, ha⟩)).comp y
    (contMDiffAt_id.prodMk contMDiffAt_const))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem inner_neg_smul_model (g : SmoothRiemannianMetric I M) (p : M)
    (t : ℝ) (v w : E) : g.inner p (-(t • v) : E) w = -(t * g.inner p v w) := by
  let A : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
  change A (-(t • v)) w = -(t * A v w)
  simp

variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- Every nonzero tangent direction is, up to a negative factor, the metric dual of
the differential of squared distance to a point in any prescribed neighborhood. -/
theorem exists_landmark_mfderiv_of_tangent (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ≠ 0) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ a ∈ U, ∃ t > (0 : ℝ), ContMDiffAt I 𝓘(ℝ) ∞ (halfSquaredEDistOf g a) p ∧
      ∀ w, mfderiv I 𝓘(ℝ) (halfSquaredEDistOf g a) p w = -(t * g.inner p v w) := by
  obtain ⟨g', W, hc, hW, hpW, hinner, hdist⟩ :=
    exists_riemannianMetricComplete_local_distance_eq g p
  obtain ⟨D, hD, hpD, hs⟩ := exists_open_smooth_halfSquaredEDistOf g p
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hn : IsMetricNorm g' := fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x w
  obtain ⟨ρ, hρ, hgrad⟩ := grad_halfSqDist_of_complete_metric g' hc p
  let c := normalChartAt g' p
  have hzero : (0 : E) ∈ c.target := zero_mem_normalChartAt_target g' p
  have hline : Tendsto (fun t : ℝ => t • (v : E)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => t • (v : E)) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hparam : Tendsto (fun t : ℝ => c.symm (t • (v : E))) (𝓝[>] 0) (𝓝 p) := by
    have hp0 : c.symm 0 = p := normalChartAt_symm_zero g' p
    rw [← hp0]
    have hh := c.symm.contMDiffOn_toFun.contMDiffAt (c.open_target.mem_nhds hzero)
    exact hh.continuousAt.tendsto.comp hline
  have hsmall : Tendsto (fun t : ℝ => Real.sqrt (g'.inner p (t • v) (t • v))) (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => Real.sqrt (t * (t * g'.inner p v v)))
        (𝓝[>] 0) (𝓝 0) := by
      have C : Continuous (fun t : ℝ => Real.sqrt (t * (t * g'.inner p v v))) := by fun_prop
      simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [map_smul, smul_apply, smul_eq_mul] using H
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, c.symm (t • (v : E)) ∈ U ∩ W ∩ D :=
    hparam.eventually (inter_mem (inter_mem hU (hW.mem_nhds hpW)) (hD.mem_nhds hpD))
  obtain ⟨t, ⟨⟨htU, htW⟩, htD⟩, htT, htR, ht⟩ :=
    (hm.and ((hline.eventually (c.open_target.mem_nhds hzero)).and
      ((hsmall.eventually_lt_const hρ).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))))).exists
  let a := c.symm (t • (v : E))
  have ha : a ∈ c.source := c.map_target htT
  have hca : c a = t • (v : E) := c.right_inv htT
  have hne : a ≠ p := by
    intro he
    have ht0 : t • (v : E) = 0 := hca.symm.trans ((congrArg c he).trans (normalChartAt_centre g' p))
    exact (smul_ne_zero (ne_of_gt ht) hv) ht0
  have hsm := (hs a htD).contMDiffAt (hD.mem_nhds hpD)
  have hx : CenterOfMass.halfSqDist a =ᶠ[𝓝 p] halfSquaredEDistOf g a := by
    filter_upwards [hW.mem_nhds hpW] with y hy
    unfold CenterOfMass.halfSqDist halfSquaredEDistOf
    rw [HopfRinow.riemMetric_dist_eq (I := I), ← riemannianEDistOf_eq_riemannianEDist g' hn,
      (hdist y hy a htW).1]
  have hG := hgrad ha hne (show Real.sqrt (g'.inner p (c a : E) (c a : E)) < ρ by rwa [hca])
    ((hsm.mdifferentiableAt (by simp)).congr_of_eventuallyEq hx)
  refine ⟨a, htU, t, ht, hsm, fun w => ?_⟩
  have hDfun : (mfderiv I 𝓘(ℝ) (halfSquaredEDistOf g a) p w : ℝ) =
      mfderiv I 𝓘(ℝ) (CenterOfMass.halfSqDist a) p w := by
    rw [hx.mfderiv_eq]; rfl
  rw [hDfun, ← show g'.inner p (gradientFun g' (CenterOfMass.halfSqDist a) p) w =
    mfderiv I 𝓘(ℝ) (CenterOfMass.halfSqDist a) p w from inner_gradientFun g' _ p w]
  change gradientFun g' (CenterOfMass.halfSqDist a) p = -(c a : E) at hG
  rw [hG, hca]
  exact (inner_neg_smul_model g' p t (v : E) (w : E)).trans (by rw [hinner p hpW])

end DifferentialGeometry.Geometry.Riemannian

end

end

section

/-! A smooth cutoff inverse and an inner weight for matrices near the identity. -/

noncomputable section

open Filter Matrix Metric Set
open scoped Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry.HorizontalLift

/-- Matrix coordinates carry the pointwise supremum norm. -/
abbrev Parameters (k : ℕ) := Fin k → Fin k → ℝ

/-- The target carries its Euclidean, rather than coordinate supremum, norm. -/
abbrev Target (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The center for both nested cutoffs. -/
def identity (k : ℕ) : Parameters k := (1 : Matrix (Fin k) (Fin k) ℝ)

/-- The matrix acts on the Euclidean splitting target by its ordinary rows. -/
def operator (k : ℕ) : Parameters k →L[ℝ] (Target k →L[ℝ] Target k) :=
  ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap :
    Parameters k →ₗ[ℝ] (Target k →L[ℝ] Target k)).toContinuousLinearMap

@[simp] theorem operator_identity (k : ℕ) : operator k (identity k) = 1 :=
  (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).map_one

theorem operator_apply_coord {k : ℕ} (P : Parameters k) (v : Target k) (a : Fin k) :
    operator k P v a = ∑ b, P a b * v b := rfl

/-- The entrywise radius is chosen so that converting to operator norm costs at most θ. -/
def radius (k : ℕ) (θ : ℝ) : ℝ := θ / max 1 ‖operator k‖

theorem radius_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < radius k θ :=
  div_pos hθ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- The lift cutoff vanishes past the outer matrix radius. -/
def cutoff (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : ContDiffBump (identity k) :=
  ⟨radius k θ / 2, radius k θ, half_pos (radius_pos k hθ), half_lt_self (radius_pos k hθ)⟩

/-- The weight already vanishes before the lift cutoff begins to decrease. -/
def weight (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : ContDiffBump (identity k) :=
  ⟨radius k θ / 8, radius k θ / 3, by positivity [radius_pos k hθ], by
    linarith [radius_pos k hθ]⟩

/-- The actual coefficient operator, extended smoothly by zero across singular matrices. -/
def coefficient (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (P : Parameters k) : Target k →L[ℝ] Target k :=
  cutoff k hθ P • Ring.inverse (operator k P)

theorem norm_operator_sub_one_le {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {P : Parameters k}
    (hP : P ∈ tsupport (cutoff k hθ)) : ‖operator k P - 1‖ ≤ θ := by
  have h := (cutoff k hθ).tsupport_eq ▸ hP
  have hr : ‖P - identity k‖ ≤ radius k θ := mem_closedBall_iff_norm.mp h
  rw [← operator_identity k, ← map_sub]
  apply ((operator k).le_opNorm _).trans
  calc
    _ ≤ max 1 ‖operator k‖ * radius k θ :=
      mul_le_mul (le_max_right _ _) hr (norm_nonneg _) (le_max_left 1 _ |>.trans' zero_le_one)
    _ = θ := by
      unfold radius
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖operator k‖))]

theorem isUnit_operator_of_mem_tsupport {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    {P : Parameters k} (hP : P ∈ tsupport (cutoff k hθ)) : IsUnit (operator k P) := by
  have hh : ‖1 - operator k P‖ < 1 := by
    rw [norm_sub_rev]
    exact (norm_operator_sub_one_le hθ hP).trans_lt hθ1
  simpa only [sub_sub_cancel] using! isUnit_one_sub_of_norm_lt_one hh

theorem contDiff_coefficient {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ContDiff ℝ ∞ (coefficient k hθ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro P
  by_cases h : P ∈ tsupport (cutoff k hθ)
  · obtain ⟨a, ha⟩ := isUnit_operator_of_mem_tsupport hθ hθ1 h
    have hi : ContDiffAt ℝ ∞ Ring.inverse (operator k P) := ha ▸ contDiffAt_ringInverse ℝ a
    exact (cutoff k hθ).contDiffAt.smul (hi.comp P (operator k).contDiff.contDiffAt)
  · apply (contDiffAt_const (c := (0 : Target k →L[ℝ] Target k))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with A hA
    simp only [coefficient, hA, Pi.zero_apply, zero_smul]

theorem hasCompactSupport_coefficient {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    HasCompactSupport (coefficient k hθ) := (cutoff k hθ).hasCompactSupport.smul_right

theorem cutoff_eq_one_of_mem_weight_tsupport {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {P : Parameters k} (hP : P ∈ tsupport (weight k hθ)) : cutoff k hθ P = 1 := by
  apply (cutoff k hθ).one_of_mem_closedBall
  rw [(weight k hθ).tsupport_eq] at hP
  apply closedBall_subset_closedBall _ hP
  change radius k θ / 3 ≤ radius k θ / 2
  linarith [radius_pos k hθ]

theorem operator_coefficient_apply_of_weight_ne_zero {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) {P : Parameters k} (hP : weight k hθ P ≠ 0) (v : Target k) :
    operator k P (coefficient k hθ P v) = v := by
  have h1 := cutoff_eq_one_of_mem_weight_tsupport hθ (subset_tsupport _ hP)
  have hsup : P ∈ tsupport (cutoff k hθ) := subset_tsupport _ (by
    change cutoff k hθ P ≠ 0
    simp only [h1, ne_eq, one_ne_zero, not_false_eq_true])
  have hm := Ring.mul_inverse_cancel _ (isUnit_operator_of_mem_tsupport hθ hθ1 hsup)
  rw [coefficient, h1, one_smul]
  exact DFunLike.congr_fun hm v

end DifferentialGeometry.HorizontalLift

end

end

section

/-!
# Transfer of a Gram estimate from a reference measure

In the induction in Cheeger--Naber, Section 3.2, a different coordinate matrix
may normalize the prefix on each ball. The original prefix is normalized on
one reference ball. The two estimates below eliminate the resulting unknown
constant Gram matrix on a larger ball.
-/

open scoped ENNReal Matrix.Norms.Operator
open MeasureTheory

namespace MeasureTheory

/-- Compare errors around two constants by integrating the triangle inequality
on a dominated reference probability. Only the reference error needs to be
measurable. -/
theorem lintegral_edist_le_reference_add {X Y : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace Y] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : X → Y) (a b : Y) {D : ℝ≥0∞}
    (hν : ν ≤ D • μ) (hf : AEMeasurable (fun x => edist (f x) a) ν) :
    (∫⁻ x, edist (f x) a ∂μ) ≤ (∫⁻ x, edist (f x) a ∂ν) +
      (1 + D) * ∫⁻ x, edist (f x) b ∂μ := by
  have href : edist b a ≤ (∫⁻ x, edist (f x) a ∂ν) + D * ∫⁻ x, edist (f x) b ∂μ := calc
    edist b a = ∫⁻ _ : X, edist b a ∂ν := by simp
    _ ≤ ∫⁻ x, edist (f x) b + edist (f x) a ∂ν :=
      lintegral_mono fun x => by simpa only [edist_comm b (f x)] using edist_triangle b (f x) a
    _ = (∫⁻ x, edist (f x) b ∂ν) + ∫⁻ x, edist (f x) a ∂ν := lintegral_add_right' _ hf
    _ ≤ (∫⁻ x, edist (f x) b ∂(D • μ)) + ∫⁻ x, edist (f x) a ∂ν := by
      exact add_le_add (lintegral_mono' hν le_rfl) le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul, add_comm]
  calc
    _ ≤ ∫⁻ x, edist (f x) b + edist b a ∂μ := lintegral_mono fun x => edist_triangle (f x) b a
    _ = (∫⁻ x, edist (f x) b ∂μ) + edist b a := by
      rw [lintegral_add_right _ measurable_const, lintegral_const]; simp
    _ ≤ _ := by
      rw [add_mul, one_mul]
      simpa only [add_assoc, add_comm, add_left_comm] using
        add_le_add_right href (∫⁻ x, edist (f x) b ∂μ)

end MeasureTheory

namespace Matrix

/-- The integral of the row-sum norm is bounded by the sum of the entrywise
integrals. This lets scalar splitting errors control an entire Gram field. -/
theorem lintegral_opEnorm_le_sum_entries {X k l : Type*} [MeasurableSpace X]
    [Fintype k] [Fintype l] (μ : Measure X) (F : X → Matrix k l ℝ)
    (hf : ∀ i j, AEMeasurable (fun x => ‖F x i j‖ₑ) μ) :
    (∫⁻ x, ‖F x‖ₑ ∂μ) ≤ ∑ i, ∑ j, ∫⁻ x, ‖F x i j‖ₑ ∂μ := by
  classical
  calc
    _ ≤ ∫⁻ x, ∑ i, ∑ j, ‖F x i j‖ₑ ∂μ := by
      apply lintegral_mono
      intro x
      simp only [enorm_eq_nnnorm, linfty_opNNNorm_def, ← ENNReal.ofNNReal_finsetSum,
        ENNReal.coe_le_coe]
      exact Finset.sup_le fun i hi =>
        Finset.single_le_sum (f := fun a => ∑ j, ‖F x a j‖₊) (fun _ _ => zero_le) hi
    _ = _ := by
      rw [lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => hf i j]
      exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum' _ fun j _ => hf i j

/-- Each entry has extended norm bounded by the row-sum operator norm. -/
theorem enorm_entry_le_opEnorm {k l : Type*} [Fintype k] [Fintype l]
    (A : Matrix k l ℝ) (i : k) (j : l) : ‖A i j‖ₑ ≤ ‖A‖ₑ := by
  classical
  simp only [enorm_eq_nnnorm, linfty_opNNNorm_def, ENNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun a => ∑ j, ‖A a j‖₊) (Finset.mem_univ i))

/-- The change of a matrix congruence is bounded by the product of the two
row-sum operator norms of its factors. -/
theorem enorm_congruence_sub_le {k : Type*} [Fintype k]
    (C H K : Matrix k k ℝ) :
    ‖C * H * Cᵀ - C * K * Cᵀ‖ₑ ≤ (‖C‖ₑ * ‖Cᵀ‖ₑ) * ‖H - K‖ₑ := by
  classical
  rw [← sub_mul, ← mul_sub]
  simp only [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc
    _ ≤ (‖C‖₊ * ‖H - K‖₊) * ‖Cᵀ‖₊ :=
      (nnnorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (nnnorm_mul_le _ _) zero_le)
    _ = _ := by ac_rfl

/-- For a Gram field `H` of normalized coordinates, `C * H * Cᵀ` is the
Gram field in the original coordinates. Its error on a larger ball is bounded
by its reference-ball error and the normalized-coordinate error thereon and
on the larger ball. No convergence of coordinate matrices is needed. -/
theorem lintegral_congruence_sub_one_le_reference {X k : Type*} [MeasurableSpace X]
    [Fintype k] [DecidableEq k] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (H : X → Matrix k k ℝ) (C : Matrix k k ℝ) {D : ℝ≥0∞}
    (hν : ν ≤ D • μ) (hH : AEMeasurable (fun x => ‖C * H x * Cᵀ - 1‖ₑ) ν) :
    (∫⁻ x, ‖C * H x * Cᵀ - 1‖ₑ ∂μ) ≤ (∫⁻ x, ‖C * H x * Cᵀ - 1‖ₑ ∂ν) +
      (1 + D) * (‖C‖ₑ * ‖Cᵀ‖ₑ) * ∫⁻ x, ‖H x - 1‖ₑ ∂μ := by
  have herr := lintegral_edist_le_reference_add μ ν (fun x => C * H x * Cᵀ)
    1 (C * Cᵀ) hν (by simpa only [edist_eq_enorm_sub] using hH)
  simp only [edist_eq_enorm_sub] at herr
  apply herr.trans
  rw [mul_assoc (1 + D)]
  gcongr
  calc
    _ ≤ ∫⁻ x, (‖C‖ₑ * ‖Cᵀ‖ₑ) * ‖H x - 1‖ₑ ∂μ :=
      lintegral_mono fun x => by simpa only [mul_one] using enorm_congruence_sub_le C (H x) 1
    _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp))

end Matrix

end

section

/-!
# Conditioning from a common reference measure

The same row matrix must take a nearly orthonormal family to a nearly
orthonormal family on the reference ball. The diagonal entries of `C * Cᵀ`
control all entries of `C`, which gives a uniform bound for the product of
matrix norms in the reference-to-observation Gram estimate.
-/

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator ENNReal NNReal

namespace Matrix

/-- Both row and column sums of a real matrix are controlled by the largest
row length. In the row-sum operator norm this bounds the condition factor
of a congruence using the Gram matrix of its rows. -/
theorem opNorm_mul_transpose_opNorm_le (k : ℕ) (C : Matrix (Fin k) (Fin k) ℝ) :
    ‖C‖ * ‖Cᵀ‖ ≤ (k : ℝ) ^ 2 * ‖C * Cᵀ‖ := by
  let L := Real.sqrt ‖C * Cᵀ‖
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have he (a b : Fin k) : ‖C a b‖ ≤ L := by
    have hdiag : (C * Cᵀ) a a = ∑ j, (C a j) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    have hentry := enorm_entry_le_opEnorm (C * Cᵀ) a a
    have hd := ENNReal.toReal_mono (by simp) hentry
    simp only [toReal_enorm, Real.norm_eq_abs, hdiag,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (C a j))] at hd
    have hsq := (Finset.single_le_sum (f := fun j => (C a j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ b)).trans hd
    exact (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr (by simpa [Real.norm_eq_abs] using hsq)
  have hnorm (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ a b, ‖A a b‖ ≤ L) : ‖A‖ ≤ k * L := by
    let l : ℝ≥0 := ⟨L, hL⟩
    have hb : ‖A‖₊ ≤ k * l := by
      rw [linfty_opNNNorm_def]
      apply Finset.sup_le
      intro a _
      calc
        _ ≤ ∑ _b : Fin k, l := Finset.sum_le_sum fun b _ => hA a b
        _ = _ := by simp [nsmul_eq_mul]
    exact_mod_cast hb
  have hm := mul_le_mul (hnorm C he) (hnorm Cᵀ fun a b => he b a) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hL)
  have hs : L ^ 2 = ‖C * Cᵀ‖ := Real.sq_sqrt (norm_nonneg _)
  calc
    _ ≤ _ := hm
    _ = (k : ℝ) ^ 2 * L ^ 2 := by ring
    _ = _ := by rw [hs]

/-- Two mean Gram errors about the identity bound the size of the coordinate
change itself. The field can be singular at some points and the matrix `C`
can be singular. -/
theorem opNorm_product_le_of_reference_errors {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ)
    (H : X → Matrix (Fin k) (Fin k) ℝ) {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ)
    (hsmall : (k : ℝ) ^ 2 * η ≤ 1 / 2)
    (hH : (∫⁻ x, ‖H x - 1‖ₑ ∂ν) ≤ ENNReal.ofReal η)
    (hG : (∫⁻ x, ‖C * H x * Cᵀ - 1‖ₑ ∂ν) ≤ ENNReal.ofReal θ)
    (hm : AEMeasurable (fun x => ‖C * H x * Cᵀ - 1‖ₑ) ν) :
    ‖C‖ * ‖Cᵀ‖ ≤ 2 * (k : ℝ) ^ 2 * (1 + θ) := by
  by_cases hk : k = 0
  · subst k
    have hz : C = 0 := Subsingleton.elim _ _
    simp [hz]
  have : NeZero k := ⟨hk⟩
  let B := ‖C‖ₑ * ‖Cᵀ‖ₑ
  let G := fun x => C * H x * Cᵀ
  have hpt (x : X) : ‖C * Cᵀ - 1‖ₑ ≤ ‖G x - 1‖ₑ + B * ‖H x - 1‖ₑ := by
    have hdiff := enorm_congruence_sub_le C (H x) 1
    simp only [mul_one] at hdiff
    calc
      _ = ‖(G x - 1) + -(G x - C * Cᵀ)‖ₑ := by congr 1; abel
      _ ≤ ‖G x - 1‖ₑ + ‖-(G x - C * Cᵀ)‖ₑ := by
        simp only [enorm_eq_nnnorm, ← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact nnnorm_add_le _ _
      _ ≤ _ := by rw [enorm_neg]; exact add_le_add le_rfl hdiff
  have hb : ‖C * Cᵀ - 1‖ₑ ≤ ENNReal.ofReal θ + B * ENNReal.ofReal η := calc
    _ = ∫⁻ _ : X, ‖C * Cᵀ - 1‖ₑ ∂ν := by simp
    _ ≤ ∫⁻ x, ‖G x - 1‖ₑ + B * ‖H x - 1‖ₑ ∂ν := lintegral_mono hpt
    _ = (∫⁻ x, ‖G x - 1‖ₑ ∂ν) + B * ∫⁻ x, ‖H x - 1‖ₑ ∂ν := by
      rw [lintegral_add_left' hm, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp))]
    _ ≤ _ := add_le_add hG (mul_le_mul_right hH _)
  have hfin : B ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top⟩) hb
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, ENNReal.toReal_ofReal hθ,
    toReal_enorm] at hreal
  simp only [B, ENNReal.toReal_mul, toReal_enorm] at hreal
  have hone : ‖C * Cᵀ‖ ≤ 1 + ‖C * Cᵀ - 1‖ := by
    have h := norm_add_le (C * Cᵀ - 1) 1
    rwa [sub_add_cancel, norm_one, add_comm] at h
  have hnorm := (opNorm_mul_transpose_opNorm_le k C).trans
    (mul_le_mul_of_nonneg_left (hone.trans (add_le_add_right hreal 1)) (sq_nonneg _))
  have hpos : 0 ≤ ‖C‖ * ‖Cᵀ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hsmall hpos]

end Matrix

end

section

/-!
# Componentwise harmonic splitting on a Riemannian ball

The last step in the proof of Theorem 1.32 (Annals 182, p. 1133) verifies the
pointwise bound for the last scalar component after the previous components
have been treated. This is the componentwise reading of Definition 1.20.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Harmonic splitting data using a bound for each actual scalar gradient.
The original ball has positive finite volume. Extended nonnegative integrals
prevent nonintegrability from satisfying the error conditions by totalization.
This is an explicit internal variant, not a choice of the paper's vector norm. -/
structure IsComponentSplittingOnBall (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (o : M) (r ε : ℝ) : Prop where
  /-- The observation radius is positive. -/
  radius_pos : 0 < r
  /-- The target tolerance is positive. -/
  tolerance_pos : 0 < ε
  /-- The actual original volume does not vanish. -/
  mass_ne_zero : riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ 0
  /-- The actual original volume is finite. -/
  mass_ne_top : riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ ⊤
  /-- Each original coordinate is smooth on the original ball. -/
  smooth : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g o r)
  /-- Each coordinate solves the actual Levi-Civita harmonic equation. -/
  harmonic : ∀ a x, x ∈ riemannianBallOf g o r →
    laplacian (LeviCivita g) g (u a) x = 0
  /-- The pointwise gradient bound is componentwise. -/
  gradient : ∀ a x, x ∈ riemannianBallOf g o r →
    Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 1 + ε
  /-- Actual normalized squared Gram errors are small. -/
  gram : ∀ a b,
    (∫⁻ x, ENNReal.ofReal ((g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
      if a = b then 1 else 0) ^ 2)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) < ENNReal.ofReal (ε ^ 2)
  /-- Actual normalized Hessian energy includes its radius-squared factor. -/
  hessian : ∀ a, ENNReal.ofReal (r ^ 2) *
    (∫⁻ x, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x))
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) < ENNReal.ofReal (ε ^ 2)

/-- Increasing a positive tolerance preserves all actual splitting data. -/
theorem IsComponentSplittingOnBall.mono
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r δ ε : ℝ} (h : IsComponentSplittingOnBall g u o r δ) (hδε : δ ≤ ε) :
    IsComponentSplittingOnBall g u o r ε := by
  have hε : 0 < ε := h.tolerance_pos.trans_le hδε
  have hs : ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) :=
    ENNReal.ofReal_le_ofReal ((sq_le_sq₀ h.tolerance_pos.le hε.le).2 hδε)
  exact ⟨h.radius_pos, hε, h.mass_ne_zero, h.mass_ne_top, h.smooth, h.harmonic,
    fun a x hx => (h.gradient a x hx).trans (add_le_add_right hδε 1),
    fun a b => (h.gram a b).trans_le hs, fun a => (h.hessian a).trans_le hs⟩

/-- Selecting distinct coordinates preserves the splitting tolerance and the ball. -/
theorem IsComponentSplittingOnBall.reindex {g : SmoothRiemannianMetric I M}
    {k m : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε) (e : Fin m ↪ Fin k) :
    IsComponentSplittingOnBall g (u ∘ e) o r ε := by
  refine ⟨h.radius_pos, h.tolerance_pos, h.mass_ne_zero, h.mass_ne_top,
    fun a => h.smooth (e a), fun a => h.harmonic (e a), fun a => h.gradient (e a),
    ?_, fun a => h.hessian (e a)⟩
  intro a b
  simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using h.gram (e a) (e b)

end DifferentialGeometry

end

end

section

/-! Lower triangular positive-diagonal normalization of independent real vectors. -/
noncomputable section
open InnerProductSpace Module Finset Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ}

private theorem gramSchmidt_repr_diagonal (b : Basis (Fin n) ℝ E) (i : Fin n) :
    b.repr (gramSchmidt ℝ b i) i = 1 := by
  have h := congrArg (fun v : E => b.repr v i) (gramSchmidt_def'' ℝ b i)
  have hsum : (∑ j ∈ Iio i,
      (inner ℝ (gramSchmidt ℝ b j) (b i) / ‖gramSchmidt ℝ b j‖ ^ 2) *
        b.repr (gramSchmidt ℝ b j) i) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [gramSchmidt_triangular (mem_Iio.mp hj) b, mul_zero]
  simpa only [map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
    RCLike.ofReal_real_eq_id, id_eq, hsum, add_zero] using h.symm

/-- Every real basis can be orthonormalized by a lower triangular matrix whose
diagonal entries are strictly positive. The rows act on the original vectors. -/
theorem Module.Basis.exists_lower_triangular_positive_orthonormal (b : Basis (Fin n) ℝ E) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧
      Orthonormal ℝ (fun i => ∑ j, A i j • b j) := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => b.repr (gramSchmidtNormed ℝ b i) j
  have hrow (i : Fin n) : (∑ j, A i j • b j) = gramSchmidtNormed ℝ b i :=
    b.sum_repr _
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [A, gramSchmidtNormed, map_smul, Finsupp.smul_apply, smul_eq_mul,
      gramSchmidt_triangular hij b, mul_zero]
  have hpos (i : Fin n) : 0 < A i i := by
    change 0 < b.repr (gramSchmidtNormed ℝ b i) i
    rw [gramSchmidtNormed, map_smul, Finsupp.smul_apply, smul_eq_mul,
      gramSchmidt_repr_diagonal, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr (gramSchmidt_ne_zero i b.linearIndependent))
  refine ⟨A, htri, hpos, ?_, ?_⟩
  · rw [Matrix.det_of_isLowerTriangular A htri]
    exact prod_pos fun i _ => hpos i
  · simpa only [hrow] using gramSchmidtNormed_orthonormal b.linearIndependent

/-- Independent finite families, including families in an infinite-dimensional
real inner product space, admit the same triangular orthonormalization. -/
theorem LinearIndependent.exists_lower_triangular_positive_orthonormal
    {v : Fin n → E} (hv : LinearIndependent ℝ v) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧
      Orthonormal ℝ (fun i => ∑ j, A i j • v j) := by
  obtain ⟨A, htri, hpos, hdet, hon⟩ := (Basis.span hv).exists_lower_triangular_positive_orthonormal
  refine ⟨A, htri, hpos, hdet, ?_⟩
  have hh := hon.comp_linearIsometry (Submodule.subtypeₗᵢ (Submodule.span ℝ (Set.range v)))
  simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Function.comp_def,
    Submodule.coe_sum, Submodule.coe_smul, Basis.coe_span_apply] using hh

/-- An entrywise error from the identity below the reciprocal matrix size
forces a nonzero determinant. This estimate does not require symmetry. -/
theorem Matrix.det_ne_zero_of_entrywise_close {G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hsmall : (n : ℝ) * ε < 1)
    (hclose : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε) :
    G.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hn : 1 ≤ n := by have hh := i.isLt; omega
  have hdiag : 1 - ε ≤ ‖G i i‖ := by
    have hh := (abs_le.mp (hclose i i)).1
    simp only [ite_true] at hh
    rw [Real.norm_eq_abs]
    exact (by linarith : 1 - ε ≤ G i i).trans (le_abs_self _)
  calc
    ∑ j ∈ univ.erase i, ‖G i j‖ ≤ ∑ _j ∈ univ.erase i, ε := by
      apply sum_le_sum
      intro j hj
      have hne : i ≠ j := (mem_erase.mp hj).1.symm
      simpa only [Real.norm_eq_abs, hne, ite_false, sub_zero]
        using hclose i j
    _ = ((n : ℝ) - 1) * ε := by
      simp only [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
    _ < 1 - ε := by nlinarith
    _ ≤ ‖G i i‖ := hdiag

/-- Every positive definite real matrix has a lower triangular normalization
with positive diagonal and positive determinant. The row-action identity is
A G Aᵀ = 1, matching the normalization of averaged gradient Gram matrices. -/
theorem Matrix.PosDef.exists_lower_triangular_normalization
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ A * G * A.transpose = 1 := by
  let : SeminormedAddCommGroup (Fin n → ℝ) := G.toSeminormedAddCommGroup hG.posSemidef
  let : NormedAddCommGroup (Fin n → ℝ) := G.toNormedAddCommGroup hG
  let : InnerProductSpace ℝ (Fin n → ℝ) := G.toInnerProductSpace hG.posSemidef
  obtain ⟨A, htri, hpos, hdet, hon⟩ :=
    (Pi.basisFun ℝ (Fin n)).exists_lower_triangular_positive_orthonormal
  have hrow (i : Fin n) : (∑ j, A i j • Pi.basisFun ℝ (Fin n) j) = A i := by
    ext k
    simp [Pi.single_apply]
  have honA : Orthonormal ℝ (fun i => A i) := by simpa only [hrow] using hon
  refine ⟨A, htri, hpos, hdet, ?_⟩
  ext i j
  have hh := (orthonormal_iff_ite.mp honA) i j
  change (G *ᵥ A j) ⬝ᵥ A i = if i = j then 1 else 0 at hh
  rw [Matrix.one_apply]
  rw [← hh]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    sum_mul]
  rw [sum_comm]
  congr 1
  ext k
  apply sum_congr rfl
  intro l _
  ring

private theorem lower_triangular_orthogonal_off_diagonal
    {C : Matrix (Fin n) (Fin n) ℝ} (htri : C.IsLowerTriangular)
    (horth : C * C.transpose = 1) {i j : Fin n} (hij : i ≠ j) : C i j = 0 := by
  let : Invertible C := Matrix.invertibleOfIsUnitDet C (isUnit_det_of_right_inverse horth)
  have hinv := blockTriangular_inv_of_blockTriangular htri
  have ht : C.transpose.IsLowerTriangular := (inv_eq_right_inv horth) ▸ hinv
  rcases lt_or_gt_of_ne hij with h | h
  · exact htri h
  · exact ht h

/-- A positive lower triangular normalization of a real form is unique.
The row-action convention is A G Aᵀ = 1. No extra positive-definiteness hypothesis
is required once both normalizations have been supplied. -/
theorem Matrix.eq_of_lower_triangular_positive_normalizations
    {A B G : Matrix (Fin n) (Fin n) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : A * G * A.transpose = 1) (hB : B * G * B.transpose = 1) : A = B := by
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hAt]
    exact prod_pos fun i _ => hAp i
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  let C := B * A⁻¹
  have hCt : C.IsLowerTriangular := hBt.mul (blockTriangular_inv_of_blockTriangular hAt)
  have hCA : C * A = B := by
    dsimp only [C]
    rw [mul_assoc, inv_mul_of_invertible, mul_one]
  have hCorth : C * C.transpose = 1 := by
    calc
      C * C.transpose = C * 1 * C.transpose := by rw [mul_one]
      _ = C * (A * G * A.transpose) * C.transpose := by rw [hA]
      _ = (C * A) * G * (C * A).transpose := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = B * G * B.transpose := by rw [hCA]
      _ = 1 := hB
  let d : Fin n → ℝ := fun i => C i i
  have hCd : C = diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, d]
    · rw [diagonal_apply_ne _ hij]
      exact lower_triangular_orthogonal_off_diagonal hCt hCorth hij
  have hd (i : Fin n) : d i = 1 := by
    have hm := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hCA
    rw [hCd, diagonal_mul] at hm
    have hp : 0 < d i := by
      have hprod : d i * A i i = B i i := hm
      nlinarith [hAp i, hBp i]
    have hs := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hCorth
    rw [hCd, diagonal_transpose, diagonal_mul_diagonal] at hs
    simp only [diagonal_apply_eq, one_apply_eq] at hs
    nlinarith
  have hdOne : d = fun _ => 1 := funext hd
  have hC : C = 1 := by simpa only [hdOne, diagonal_one] using hCd
  simpa only [hC, one_mul] using hCA

end

end

section

/-! Exact normalization of averaged Gram matrices. The L¹ formulation is the
algebraic normalization in CN15 Claim 1, equations (3.50)--(3.52).
No estimate of the distance of the triangular matrix from the identity is claimed. -/

noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A squared error bound on a probability space controls the error of the mean. -/
theorem abs_integral_sub_le_of_sq_error [IsProbabilityMeasure μ]
    {f : X → ℝ} {c ε : ℝ} (hε : 0 ≤ ε)
    (hf : MemLp (fun x => f x - c) 2 μ)
    (herror : (∫ x, (f x - c) ^ 2 ∂μ) ≤ ε ^ 2) :
    |(∫ x, f x ∂μ) - c| ≤ ε := by
  have hi : Integrable (fun x => f x - c) μ := hf.integrable (by norm_num)
  have hfi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hi.add (integrable_const c)
  have heq : (∫ x, f x - c ∂μ) = (∫ x, f x ∂μ) - c := by
    rw [integral_sub hfi (integrable_const c)]
    simp
  have hv := variance_nonneg (fun x => f x - c) μ
  rw [variance_eq_sub hf] at hv
  change 0 ≤ (∫ x, (f x - c) ^ 2 ∂μ) - (∫ x, f x - c ∂μ) ^ 2 at hv
  rw [heq] at hv
  have hh : ((∫ x, f x ∂μ) - c) ^ 2 ≤ ε ^ 2 := by linarith
  nlinarith [sq_abs ((∫ x, f x ∂μ) - c), abs_nonneg ((∫ x, f x ∂μ) - c)]
end MeasureTheory

namespace Matrix
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Entrywise integrals preserve positive semidefiniteness of real matrices. -/
theorem posSemidef_integral_of_ae (F : X → Matrix (Fin n) (Fin n) ℝ)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ)
    (hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef) :
    Matrix.PosSemidef (fun i j => ∫ x, F x i j ∂μ) := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change (∫ x, F x j i ∂μ) = ∫ x, F x i j ∂μ
    apply integral_congr_ae
    filter_upwards [hpsd] with x hx
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hx.isHermitian
    simpa only [conjTranspose_apply, star_trivial] using hh
  · intro v
    have hterm (i j : Fin n) : Integrable (fun x => v i * (F x i j * v j)) μ :=
      ((hint i j).mul_const (v j)).const_mul (v i)
    have hrow (i : Fin n) : Integrable (fun x => ∑ j, v i * (F x i j * v j)) μ :=
      integrable_finsetSum _ fun j _ => hterm i j
    have hi : 0 ≤ ∫ x, star v ⬝ᵥ (F x *ᵥ v) ∂μ :=
      integral_nonneg_of_ae (hpsd.mono fun _ hx => hx.dotProduct_mulVec_nonneg v)
    have heq : (∫ x, star v ⬝ᵥ (F x *ᵥ v) ∂μ) =
        star v ⬝ᵥ ((fun i j => ∫ x, F x i j ∂μ) *ᵥ v) := by
      simp only [star_trivial, dotProduct, mulVec, mul_sum]
      rw [integral_finsetSum _ (fun i _ => hrow i)]
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      simp only [integral_const_mul, integral_mul_const]
    rwa [heq] at hi

/-- Small mean-square Gram errors give one positive lower triangular matrix
that normalizes the actual mean matrix exactly. The measure is normalized;
there is no absolute volume lower-bound input. -/
theorem exists_lower_triangular_normalization_of_mean_sq_error
    [IsProbabilityMeasure μ] (F : X → Matrix (Fin n) (Fin n) ℝ)
    (hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (n : ℝ) * ε < 1)
    (hmem : ∀ i j, MemLp (fun x => F x i j - if i = j then 1 else 0) 2 μ)
    (herror : ∀ i j, (∫ x, (F x i j - if i = j then 1 else 0) ^ 2 ∂μ) ≤ ε ^ 2) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, F x i j ∂μ
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ A * G * A.transpose = 1 := by
  have hint (i j : Fin n) : Integrable (fun x => F x i j) μ := by
    have hh := ((hmem i j).integrable (by norm_num)).add
      (integrable_const (if i = j then (1 : ℝ) else 0))
    simpa only [Pi.add_def, sub_add_cancel] using hh
  have hclose (i j : Fin n) : |(∫ x, F x i j ∂μ) - if i = j then 1 else 0| ≤ ε :=
    MeasureTheory.abs_integral_sub_le_of_sq_error hε (hmem i j) (herror i j)
  have hdet := Matrix.det_ne_zero_of_entrywise_close hsmall hclose
  exact Matrix.PosDef.exists_lower_triangular_normalization
    ((posSemidef_integral_of_ae F hint hpsd).posDef_iff_det_ne_zero.mpr hdet)
end Matrix

namespace Matrix
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- The L¹ formulation used for adjacent-ball Gram normalization in CN Claim 1. -/
theorem exists_lower_triangular_normalization_of_mean_abs_error
    [IsProbabilityMeasure μ] (F : X → Matrix (Fin n) (Fin n) ℝ)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ)
    (hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef) {ε : ℝ} (hsmall : (n : ℝ) * ε < 1)
    (herror : ∀ i j, (∫ x, |F x i j - if i = j then 1 else 0| ∂μ) ≤ ε) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, F x i j ∂μ
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ A * G * A.transpose = 1 := by
  have hclose (i j : Fin n) : |(∫ x, F x i j ∂μ) - if i = j then 1 else 0| ≤ ε := by
    have heq : (∫ x, F x i j - if i = j then 1 else 0 ∂μ) =
        (∫ x, F x i j ∂μ) - if i = j then 1 else 0 := by
      rw [integral_sub (hint i j) (integrable_const _)]
      simp
    rw [← heq]
    exact abs_integral_le_integral_abs.trans (herror i j)
  exact Matrix.PosDef.exists_lower_triangular_normalization
    ((posSemidef_integral_of_ae F hint hpsd).posDef_iff_det_ne_zero.mpr
      (Matrix.det_ne_zero_of_entrywise_close hsmall hclose))
end Matrix


namespace Matrix
open MeasureTheory Finset
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {k l : ℕ}

/-- Fixed matrix row operations commute with integrals of integrable Gram entries. -/
theorem integral_congruence (F : X → Matrix (Fin k) (Fin k) ℝ)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ)
    (A : Matrix (Fin l) (Fin k) ℝ) :
    (fun i j => ∫ x, (A * F x * A.transpose) i j ∂μ) =
      A * Matrix.of (fun i j => ∫ x, F x i j ∂μ) * A.transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_mul]
  have ht (a b) : Integrable (fun x => A i b * F x b a * A j a) μ :=
    ((hint b a).const_mul (A i b)).mul_const (A j a)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => ht a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => ht a b)]
  simp only [integral_mul_const, integral_const_mul]
end Matrix

end

end

section

/-! Positive triangular normalization for actual Riemannian gradient fields.
The measure may be any probability measure, including normalized ball volume.
The output acts on the functions themselves through the canonical gradient. -/

noncomputable section

namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory
open Geometry.Operator Geometry.Connection
open scoped Manifold ContDiff
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual metric Gram matrix of any finite family of tangent vectors is
positive semidefinite, including linearly dependent families. -/
theorem SmoothRiemannianMetric.gramMatrix_posSemidef
    (g : SmoothRiemannianMetric I M) (x : M) {k : ℕ}
    (v : Fin k → TangentSpace I x) :
    Matrix.PosSemidef (fun i j => g.inner x (v i) (v j)) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    exact g.symm x (v j) (v i)
  · intro c
    have h := metric_inner_self_nonneg g x (∑ i, c i • v i)
    have heq : star c ⬝ᵥ ((fun i j => g.inner x (v i) (v j)) *ᵥ c) =
        g.inner x (∑ i, c i • v i) (∑ i, c i • v i) := by
      simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply,
        smul_eq_mul, dotProduct, mulVec, star_trivial, mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [g.symm x (v j) (v i)]
      ring
    rwa [heq]

/-- Constant matrix row operations on differentiable functions induce the same
row operations on their gradients. -/
theorem gradFun_matrix_rows [Module.Finite ℝ E'] (g : SmoothRiemannianMetric I M)
    {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℝ) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℝ) (u j) x) (i : Fin l) :
    gradFun g (fun y => ∑ j, A i j * u j y) x = ∑ j, A i j • gradFun g (u j) x := by
  have hrows : (fun y => ∑ j, A i j * u j y) = ∑ j, A i j • u j := by
    funext y
    simp
  rw [hrows, gradFun_finset g _ _ (fun j _ => (hu j).const_smul (A i j))]
  exact Finset.sum_congr rfl fun j _ => Geometry.Connection.gradFun_const_smul g (A i j) (hu j)

/-- The row convention for transforming a metric Gram matrix is A G Aᵀ. -/
theorem SmoothRiemannianMetric.gramMatrix_matrix_rows
    (g : SmoothRiemannianMetric I M) (x : M) {k l : ℕ}
    (v : Fin k → TangentSpace I x) (A : Matrix (Fin l) (Fin k) ℝ) :
    (fun i j => g.inner x (∑ a, A i a • v a) (∑ b, A j b • v b)) =
      A * Matrix.of (fun a b => g.inner x (v a) (v b)) * A.transpose := by
  ext i j
  simp only [map_sum, _root_.sum_apply, map_smul,
    _root_.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.of_apply, Matrix.transpose_apply, mul_sum, sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
end DifferentialGeometry

namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory
open Geometry.Operator
open scoped Manifold ContDiff
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Module.Finite ℝ E']
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]

/-- Relative mean-square control of the actual gradient Gram entries produces
positive triangular row operations whose transformed functions have exactly
orthonormal averaged gradients. No absolute volume lower bound is used. -/
theorem exists_lower_triangular_averaged_gradient_normalization
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, MDifferentiable I 𝓘(ℝ, ℝ) (u i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (k : ℝ) * ε < 1)
    (hmem : ∀ i j, MemLp (fun x =>
      g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) 2 μ)
    (herror : ∀ i j, (∫ x,
      (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2
        ∂μ) ≤ ε ^ 2) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ ∀ i j,
      (∫ x, g.inner x (gradFun g (fun y => ∑ a, A i a * u a y) x)
        (gradFun g (fun y => ∑ b, A j b * u b y) x) ∂μ) = if i = j then 1 else 0 := by
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x i j => g.inner x (gradFun g (u i) x) (gradFun g (u j) x)
  have hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef :=
    Filter.Eventually.of_forall fun x => g.gramMatrix_posSemidef x _
  obtain ⟨A, hAt, hAp, hdet, hA⟩ :=
    Matrix.exists_lower_triangular_normalization_of_mean_sq_error F hpsd hε hsmall hmem herror
  have hint (i j) : Integrable (fun x => F x i j) μ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((hmem i j).integrable (by norm_num)).add (integrable_const (if i = j then 1 else 0))
  refine ⟨A, hAt, hAp, hdet, fun i j => ?_⟩
  have hm := congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T i j)
    (Matrix.integral_congruence F hint A)
  change A * Matrix.of (fun i j => ∫ x, F x i j ∂μ) * A.transpose = 1 at hA
  rw [hA] at hm
  change (∫ x, (A * F x * A.transpose) i j ∂μ) = if i = j then 1 else 0 at hm
  rw [← hm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    exact (congrArg₂ (fun v w => g.inner x v w)
      (gradFun_matrix_rows g A u (fun a => hu a x) i)
      (gradFun_matrix_rows g A u (fun b => hu b x) j)).trans
      (congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T i j)
        (g.gramMatrix_matrix_rows x (fun a => gradFun g (u a) x) A))
end DifferentialGeometry

end

end

section

/-! Local C² linearity of the actual Riemannian Hessian. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset Filter
open Geometry.Operator Tensor.Coordinates Geometry.Connection
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem partialDeriv_rows {k : ℕ} (c : Fin k → ℝ) (f : Fin k → E → ℝ)
    {z : E} (hf : ∀ b, DifferentiableAt ℝ (f b) z) (i : Fin (Module.finrank ℝ E)) :
    partialDeriv i (fun y => ∑ b, c b * f b y) z =
      ∑ b, c b * partialDeriv i (f b) z := by
  unfold partialDeriv
  rw [fderiv_fun_sum (fun b _ => (hf b).const_mul (c b))]
  simp only [_root_.sum_apply]
  apply sum_congr rfl
  intro b _
  rw [fderiv_const_mul (hf b)]
  rfl

private theorem iteratedPartialDeriv_rows {k : ℕ} (c : Fin k → ℝ) (f : Fin k → E → ℝ)
    {z : E} (hf : ∀ b, ContDiffAt ℝ 2 (f b) z) (i j : Fin (Module.finrank ℝ E)) :
    partialDeriv i (partialDeriv j (fun y => ∑ b, c b * f b y)) z =
      ∑ b, c b * partialDeriv i (partialDeriv j (f b)) z := by
  have he : ∀ᶠ y in 𝓝 z, ∀ b, DifferentiableAt ℝ (f b) y := by
    apply eventually_all.mpr
    intro b
    exact ((hf b).eventually (by decide)).mono fun y hy => hy.differentiableAt (by norm_num)
  have heq : partialDeriv j (fun y => ∑ b, c b * f b y) =ᶠ[𝓝 z]
      (fun y => ∑ b, c b * partialDeriv j (f b) y) :=
    he.mono fun y hy => partialDeriv_rows c f hy j
  have hdf (b : Fin k) : DifferentiableAt ℝ (partialDeriv j (f b)) z := by
    exact (((hf b).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  unfold partialDeriv at heq ⊢
  rw [heq.fderiv_eq]
  exact partialDeriv_rows c (fun b => partialDeriv j (f b)) hdf i

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Constant matrix row operations commute with the actual Hessian at a point
where the functions are C². No smoothness outside a neighborhood is needed. -/
theorem hessFun_matrix_rows (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (A : Matrix (Fin l) (Fin k) ℝ) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u b) x) (i : Fin l) :
    hessFun g (fun y => ∑ b, A i b * u b y) x = ∑ b, A i b • hessFun g (u b) x := by
  classical
  have hc (b : Fin k) :
      ContDiffAt ℝ 2 (scalarOnE (I := I) x (u b)) (extChartAt I x x) := by
    unfold Tensor.Coordinates.scalarOnE
    simpa only [contMDiffWithinAt_iff_contDiffWithinAt, I.range_eq_univ,
      contDiffWithinAt_univ, scalarOnE, Function.comp_def] using
      (contMDiffAt_iff_source.mp (hu b))
  have hscalar : scalarOnE (I := I) x (fun y => ∑ b, A i b * u b y) =
      (fun y => ∑ b, A i b * scalarOnE (I := I) x (u b) y) := rfl
  have hchart (a b : Fin (Module.finrank ℝ E)) :
      chartHessianTensor g x (fun y => ∑ j, A i j * u j y) a b x =
        ∑ j, A i j * chartHessianTensor g x (u j) a b x := by
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def, hscalar]
    rw [iteratedPartialDeriv_rows (A i) _ hc a b]
    simp_rw [partialDeriv_rows (A i) _ (fun j => (hc j).differentiableAt (by norm_num))]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro m _
    ring
  ext v w
  simp only [hessFun_apply, hchart, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
/-- The canonical covariant Hessian tensor has the same local C² row rule. -/
theorem hessTensorAt_matrix_rows (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (A : Matrix (Fin l) (Fin k) ℝ) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u b) x) (i : Fin l) :
    hessTensorAt g (fun y => ∑ b, A i b * u b y) x =
      ∑ b, A i b • hessTensorAt g (u b) x := by
  classical
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv]
  simp only [hessTensorAt_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul]
  have h := congrArg (fun B => B (v 0) (v 1)) (hessFun_matrix_rows g A u hu i)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h
end DifferentialGeometry

end

end

section

/-! Local integrability of the invariant Hessian energy of smooth functions. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold MeasureTheory Filter Set
open Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem hessTensorAt_eq_hessianSec (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessTensorAt g f x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) f hf x := by
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
    (leviCivitaConnectionOfMetric_isLeviCivita g).1,
    hessFun_eq_cov_grad g hf]
  rfl

omit [I.Boundaryless] [T2Space M] in
private theorem hessTensorAt_congr (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M} (heq : f =ᶠ[𝓝 x] h) :
    hessTensorAt g f x = hessTensorAt g h x := by
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g heq]

/-- Smoothness on a neighborhood gives continuity of the invariant squared
Hessian norm. The smooth germ used in the proof is constructed from a bump function. -/
theorem continuousAt_normSq_hessTensorAt_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hx : x ∈ U) :
    ContinuousAt (fun y => normSq0S g y 2 (hessTensorAt g f y)) x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  have hc : Continuous (fun y => normSq0S g y 2 (hessTensorAt g F y)) := by
    simp_rw [hessTensorAt_eq_hessianSec g hF]
    exact normSq0S_cont g _
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  rw [hessTensorAt_congr g hy]

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- Local smoothness supplies integrability of actual Hessian energy on any
subset of a compact buffer, for a measure finite on compact sets. -/
theorem integrableOn_normSq_hessTensorAt_of_contMDiffOn [IsFiniteMeasureOnCompacts μ]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g f x)) S μ := by
  have hc : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g f x)) K := by
    intro x hx
    exact (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hKU hx)).continuousWithinAt
  exact (hc.integrableOn_compact hK).mono_set hSK
end DifferentialGeometry

end

end

section

/-! Derivatives of actual gradient Gram entries.
Sources: Chow, Lectures on Differential Geometry, GSM245, chow-lecture04.tex,
`eq:metric compatibility LC`; chow-lecture07.tex,
`eq: covar deriv of metric g is zero`; chow-lecture08.tex, `eq: Hess of fcn u`.
Application: CN15 published Section 3.2, (3.57). -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Set Filter Finset
open Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [T2Space M] in
private theorem gradFun_germ (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) : gradFun g f x = gradFun g h x := by
  rw [gradFun_def, gradFun_def, heq.mfderiv_eq]
  rfl

private theorem mfderiv_inner_gradFun_global (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x v =
      hessFun g f x v (gradFun g h x) + hessFun g h x v (gradFun g f x) := by
  have hfg := (gradFun_contMDiff_total_section g hf x).mdifferentiableAt (by simp)
  have hhg := (gradFun_contMDiff_total_section g hh x).mdifferentiableAt (by simp)
  rw [(LeviCivita_isMetricCompatible g).apply hfg hhg v]
  rw [hessFun_eq_cov_grad g hf, hessFun_eq_cov_grad g hh]
  congr 1
  exact g.symm x _ _

/-- Pairings of actual gradients are smooth wherever the two functions are smooth. -/
theorem contMDiffOn_inner_gradFun (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (gradFun g f y) (gradFun g h y)) U := by
  intro x hx
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHh⟩ := exists_smooth_germ hU hx hh
  have hglobal := contMDiff_g_inner_of_smooth_sections g
    (gradG g (show C^∞⟮I, M; ℝ⟯ from ⟨F, hF⟩))
    (gradG g (show C^∞⟮I, M; ℝ⟯ from ⟨H, hH⟩))
  apply ContMDiffAt.contMDiffWithinAt
  apply hglobal.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds, hHh.eventuallyEq_nhds] with y hyF hyH
  exact congrArg₂ (fun v w => g.inner y v w) (gradFun_germ g hyF.symm) (gradFun_germ g hyH.symm)

/-- The derivative of a gradient pairing is the sum of the two actual Hessian
contractions, under smoothness only on the specified open neighborhood. -/
theorem mfderiv_inner_gradFun_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x v =
      hessFun g f x v (gradFun g h x) + hessFun g h x v (gradFun g f x) := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHh⟩ := exists_smooth_germ hU hx hh
  have hpair : (fun y => g.inner y (gradFun g F y) (gradFun g H y)) =ᶠ[𝓝 x]
      fun y => g.inner y (gradFun g f y) (gradFun g h y) := by
    filter_upwards [hFf.eventuallyEq_nhds, hHh.eventuallyEq_nhds] with y hyF hyH
    rw [gradFun_germ g hyF, gradFun_germ g hyH]
  have hformula := mfderiv_inner_gradFun_global g hF hH x v
  rw [hpair.mfderiv_eq] at hformula
  rw [hessFun_congr g hFf, hessFun_congr g hHh, gradFun_germ g hFf,
    gradFun_germ g hHh] at hformula
  exact hformula

omit [I.Boundaryless] [T2Space M] in
private theorem abs_hessFun_le (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    |hessFun g f x v w| ≤ Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
      (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have h := abs_apply_le_sqrt_normSq0S g x 2 basis hON (hessTensorAt g f x)
    (Geometry.Curvature.vec2 (I := I) v w)
  simpa [hessTensorAt_apply, Fin.prod_univ_two, Geometry.Curvature.vec2] using h

/-- The norm of the gradient of an actual Gram entry is bounded by invariant
Hessian norms times the two gradient norms. -/
theorem sqrt_inner_gradFun_pairing_le_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
    Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤
      Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
        Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) +
      Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) *
        Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) := by
  let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
  let V := gradFun g φ x
  have hV : 0 ≤ g.inner x V V := metric_inner_self_nonneg g x V
  have hdiff := mfderiv_inner_gradFun_of_contMDiffOn g hU hx hf hh V
  have hpair : g.inner x V V =
      hessFun g f x V (gradFun g h x) + hessFun g h x V (gradFun g f x) :=
    (inner_gradFun g φ x V).trans hdiff
  have hb : g.inner x V V ≤
      (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
        Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) +
      Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) *
        Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) * Real.sqrt (g.inner x V V) := by
    calc
      _ = |g.inner x V V| := (abs_of_nonneg hV).symm
      _ = |hessFun g f x V (gradFun g h x) + hessFun g h x V (gradFun g f x)| := by
        rw [hpair]
      _ ≤ |hessFun g f x V (gradFun g h x)| + |hessFun g h x V (gradFun g f x)| :=
        abs_add_le _ _
      _ ≤ _ := (add_le_add (abs_hessFun_le g f x V _) (abs_hessFun_le g h x V _)).trans_eq
        (by ring)
  change Real.sqrt (g.inner x V V) ≤ _
  generalize hB : Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
      Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) +
    Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) *
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = B at hb ⊢
  have hB0 : 0 ≤ B := by rw [← hB]; positivity
  nlinarith [Real.sqrt_nonneg (g.inner x V V), Real.sq_sqrt hV]
end DifferentialGeometry

end

end

section

/-!
# Riemannian gradient Gram estimates for a rescaled prefix

A triangular normalization on an observation ball can vary with the radius.
The reference ball at radius two in Cheeger--Naber, Section 3.2, controls the
original coordinates. Integrating on both balls removes the constant Gram
matrix introduced by changing back to the original coordinates.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Matrix Manifold ContDiff NNReal ENNReal ProbabilityTheory Matrix.Norms.Operator

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Gram matrix of the metric gradients of a real coordinate family. -/
def gradientGram (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (x : M) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)

/-- Row operations on smooth coordinates act by congruence on the gradient Gram matrix. -/
theorem gradientGram_matrix_rows (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (u : Fin k → M → ℝ) (C : Matrix (Fin l) (Fin k) ℝ) {x : M}
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x) :
    gradientGram g (fun a y => ∑ b, C a b * u b y) x = C * gradientGram g u x * Cᵀ := by
  ext a b
  exact (congrArg₂ (fun v w => g.inner x v w) (gradFun_matrix_rows g C u hu a)
    (gradFun_matrix_rows g C u hu b)).trans
    (congrArg (fun G : Matrix (Fin l) (Fin l) ℝ => G a b)
      (g.gramMatrix_matrix_rows x (fun j => gradFun g (u j) x) C))

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem error_aestronglyMeasurable {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε)
    (a b : Fin k) : AEStronglyMeasurable (fun x => (gradientGram g u x - 1) a b)
      ((riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) := by
  let U := riemannianBallOf g o r
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hc := (contMDiffOn_inner_gradFun g hU (h.smooth a) (h.smooth b)).continuousOn
  have hconst := continuousOn_const (s := U) (c := (1 : Matrix (Fin k) (Fin k) ℝ) a b)
  exact ((hc.sub hconst).aestronglyMeasurable hU.measurableSet).smul_measure _

private theorem l1_le_of_square {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : AEStronglyMeasurable f μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2 : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal (ε ^ 2)) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal ε := by
  rw [← eLpNorm_one_eq_lintegral_enorm hf]
  apply (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hpow
  rw [hpow, ← ENNReal.ofReal_pow hε]
  simpa only [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs] using h2

/-- An actual splitting gives an integrated operator-norm Gram error at most `k² ε`. -/
theorem IsComponentSplittingOnBall.lintegral_gradientGram_sub_one_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε) :
    (∫⁻ x, ‖gradientGram g u x - 1‖ₑ ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      k ^ 2 * ENNReal.ofReal ε := by
  let μ := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
  let : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.mass_ne_zero h.mass_ne_top
  calc
    _ ≤ ∑ a, ∑ b, ∫⁻ x, ‖(gradientGram g u x - 1) a b‖ₑ ∂μ :=
      Matrix.lintegral_opEnorm_le_sum_entries μ _ fun a b =>
        (error_aestronglyMeasurable h a b).aemeasurable.enorm
    _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, ENNReal.ofReal ε := by
      gcongr with a _ b _
      apply l1_le_of_square μ _ (error_aestronglyMeasurable h a b) h.tolerance_pos.le
      simpa only [gradientGram, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply] using
        (h.gram a b).le
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

/-- For two concentric balls, splitting on the larger ball in the `u` coordinates
and splitting on the reference ball in the `C u` coordinates control the
original Gram entries of `C u` on the larger ball. A relative volume bound
and a small enough tolerance suffice for arbitrary coordinate matrices. -/
theorem lintegral_gradientGram_entry_le_of_reference_splitting
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) {o : M} {s r δ ε : ℝ} (hsr : s ≤ r)
    (hr : IsComponentSplittingOnBall g u o r ε)
    (hs : IsComponentSplittingOnBall g (fun a y => ∑ b, C a b * u b y) o s δ)
    {D : ℝ} (hD : 0 ≤ D)
    (hvol : (riemannianVolumeMeasure I M g) (riemannianBallOf g o r) ≤
      ENNReal.ofReal D * (riemannianVolumeMeasure I M g) (riemannianBallOf g o s))
    (hsmall : (k : ℝ) ^ 2 * (D * ((k : ℝ) ^ 2 * ε)) ≤ 1 / 2) (a b : Fin k) :
    let vol := riemannianVolumeMeasure I M g
    let v := fun a y => ∑ b, C a b * u b y
    (∫⁻ x, ‖(gradientGram g v x - 1) a b‖ₑ ∂vol[|riemannianBallOf g o r]) ≤
      ENNReal.ofReal ((k : ℝ) ^ 2 * δ) +
        (1 + ENNReal.ofReal D) * ENNReal.ofReal (2 * (k : ℝ) ^ 2 * (1 + (k : ℝ) ^ 2 * δ)) *
          ENNReal.ofReal ((k : ℝ) ^ 2 * ε) := by
  let vol := riemannianVolumeMeasure I M g
  let S := riemannianBallOf g o s
  let R := riemannianBallOf g o r
  let μ := vol[|R]
  let ν := vol[|S]
  let v := fun a y => ∑ b, C a b * u b y
  let : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hr.mass_ne_zero hr.mass_ne_top
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hs.mass_ne_zero hs.mass_ne_top
  have hSR : S ⊆ R := riemannianBallOf_mono g o hsr
  have hR : IsOpen R := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hdom : ν ≤ ENNReal.ofReal D • μ := by
    change (vol S)⁻¹ • vol.restrict S ≤ ENNReal.ofReal D • ((vol R)⁻¹ • vol.restrict R)
    rw [smul_smul]
    have hc : (vol S)⁻¹ ≤ ENNReal.ofReal D * (vol R)⁻¹ := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl hr.mass_ne_zero) (Or.inl hr.mass_ne_top)).mpr
      calc
        (vol S)⁻¹ * vol R ≤ (vol S)⁻¹ * (ENNReal.ofReal D * vol S) := mul_le_mul_right hvol _
        _ = _ := by rw [mul_left_comm, ENNReal.inv_mul_cancel hs.mass_ne_zero hs.mass_ne_top,
            mul_one]
    gcongr
  have heq : ∀ᵐ x ∂μ, gradientGram g v x = C * gradientGram g u x * Cᵀ :=
    ProbabilityTheory.ae_cond_of_forall_mem hR.measurableSet fun x hx =>
      gradientGram_matrix_rows g u C fun i =>
        ((hr.smooth i).contMDiffAt (hR.mem_nhds hx)).mdifferentiableAt (by simp)
  have heqν : ∀ᵐ x ∂ν, gradientGram g v x = C * gradientGram g u x * Cᵀ :=
    (Measure.absolutelyContinuous_of_le_smul hdom).ae_le heq
  have hm (t : Finset (Fin k)) : AEMeasurable
      (fun x => t.sup fun i => ∑ j, ‖(gradientGram g v x - 1) i j‖₊) ν := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (aemeasurable_const (b := (⊥ : ℝ≥0)))
    | insert a t hat ih =>
      simp only [Finset.sup_insert]
      exact (Finset.aemeasurable_fun_sum _ fun j _ =>
        (error_aestronglyMeasurable hs a j).aemeasurable.nnnorm).max ih
  have hm' : AEMeasurable (fun x => ‖gradientGram g v x - 1‖ₑ) ν := by
    simp only [enorm_eq_nnnorm, Matrix.linfty_opNNNorm_def]
    exact ENNReal.continuous_coe.measurable.comp_aemeasurable (hm Finset.univ)
  have hmeas : AEMeasurable (fun x => ‖C * gradientGram g u x * Cᵀ - 1‖ₑ) ν :=
    hm'.congr (heqν.mono fun x hx => congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => ‖T - 1‖ₑ) hx)
  have h := Matrix.lintegral_congruence_sub_one_le_reference μ ν (gradientGram g u) C hdom hmeas
  have hμeq := lintegral_congr_ae (heq.mono fun x hx =>
    congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => ‖T - 1‖ₑ) hx)
  have hνeq := lintegral_congr_ae (heqν.mono fun x hx =>
    congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => ‖T - 1‖ₑ) hx)
  have hright : (∫⁻ x, ‖gradientGram g u x - 1‖ₑ ∂μ) ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * ε) := by
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using hr.lintegral_gradientGram_sub_one_le
  have hleft : (∫⁻ x, ‖gradientGram g v x - 1‖ₑ ∂ν) ≤ ENNReal.ofReal ((k : ℝ) ^ 2 * δ) := by
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using hs.lintegral_gradientGram_sub_one_le
  have hη := mul_nonneg hD (mul_nonneg (sq_nonneg (k : ℝ)) hr.tolerance_pos.le)
  have hθ := mul_nonneg (sq_nonneg (k : ℝ)) hs.tolerance_pos.le
  have hcoef := Matrix.opNorm_product_le_of_reference_errors ν C (gradientGram g u) hη hθ
    hsmall (calc
      _ ≤ ∫⁻ x, ‖gradientGram g u x - 1‖ₑ ∂(ENNReal.ofReal D • μ) := lintegral_mono' hdom le_rfl
      _ ≤ _ := by
        rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hD]
        exact mul_le_mul_right hright _) (hνeq.symm.le.trans hleft) hmeas
  have hc := ENNReal.ofReal_le_ofReal hcoef
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm] at hc
  change (∫⁻ x, ‖(gradientGram g v x - 1) a b‖ₑ ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ‖gradientGram g v x - 1‖ₑ ∂μ := lintegral_mono fun x =>
      Matrix.enorm_entry_le_opEnorm _ a b
    _ ≤ _ := by
      rw [← hμeq, ← hνeq] at h
      apply h.trans
      gcongr

end DifferentialGeometry

end

end

section

/-! Smoothness and all-direction derivative control of the actual gradient Gram matrix. -/

noncomputable section

open Bundle Manifold Set Filter Finset
open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Sum of invariant Hilbert--Schmidt Hessian lengths of the original tuple. -/
def hessianSum (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) : ℝ :=
  ∑ a, Real.sqrt (normSq0S g x 2 (hessTensorAt g (u a) x))

omit [I.Boundaryless] [T2Space M] in
theorem hessianSum_nonneg (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (x : M) : 0 ≤ hessianSum g u x :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- The existing gradient Gram matrix in the parameter norm of the cutoffs. -/
def gram (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) : Parameters k :=
  gradientGram g u x

/-- Smooth Gram coefficients, bundled in the coordinate parameter norm. -/
theorem contMDiffOn_gradientGram (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, Parameters k) ∞ (gram g u) U := by
  apply contMDiffOn_pi_space.mpr
  intro a
  exact contMDiffOn_pi_space.mpr fun b => contMDiffOn_inner_gradFun g hU (hu a) (hu b)

/-- The matrix derivative in every tangent direction is bounded by the sum
of Hessian lengths of the splitting components times the metric speed. -/
theorem norm_mfderiv_gradientGram_apply_le (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) {x : M} (hx : x ∈ U)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (w : TangentSpace I x) :
    ‖mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w‖ ≤
      (4 * hessianSum g u x) * Real.sqrt (g.inner x w w) := by
  have hb : 0 ≤ (4 * hessianSum g u x) * Real.sqrt (g.inner x w w) :=
    mul_nonneg (mul_nonneg (by norm_num) (hessianSum_nonneg g u x)) (Real.sqrt_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro b
  let L : Parameters k →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin k → ℝ) a)
  let φ := fun y => g.inner y (gradFun g (u a) y) (gradFun g (u b) y)
  have hd := ((contMDiffOn_gradientGram g u hU hu).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hp : mfderiv I 𝓘(ℝ, ℝ) φ x w = (mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w) a b :=
    DFunLike.congr_fun ((L.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv) w
  have hH (i : Fin k) : Real.sqrt (normSq0S g x 2 (hessTensorAt g (u i) x)) ≤ hessianSum g u x :=
    Finset.single_le_sum (f := fun j => Real.sqrt (normSq0S g x 2 (hessTensorAt g (u j) x)))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
  have hpair := sqrt_inner_gradFun_pairing_le_of_contMDiffOn g hU hx (hu a) (hu b)
  have hgrad : Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ 4 * hessianSum g u x := by
    apply hpair.trans
    have h₁ := mul_le_mul (hH a) (hG b) (Real.sqrt_nonneg _) (hessianSum_nonneg g u x)
    have h₂ := mul_le_mul (hH b) (hG a) (Real.sqrt_nonneg _) (hessianSum_nonneg g u x)
    linarith
  calc
    _ = |g.inner x (gradFun g φ x) w| :=
      congrArg (fun t : ℝ => |t|) (hp.symm.trans (inner_gradFun g φ x w).symm)
    _ ≤ _ := (abs_inner_le_sqrt_mul_sqrt g x (gradFun g φ x) w).trans
      (mul_le_mul_of_nonneg_right hgrad (Real.sqrt_nonneg _))

end DifferentialGeometry.HorizontalLift

end

end

section

/-! Uniform size and derivative estimates for the two nested matrix profiles. -/

noncomputable section

open Filter Matrix Metric Set
open scoped Topology ContDiff

namespace DifferentialGeometry.HorizontalLift

theorem operator_coefficient_apply {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (P : Parameters k) (v : Target k) :
    operator k P (coefficient k hθ P v) = cutoff k hθ P • v := by
  by_cases hz : cutoff k hθ P = 0
  · simp [coefficient, hz]
  have h := isUnit_operator_of_mem_tsupport hθ hθ1 (subset_tsupport _ hz)
  have hmul := DFunLike.congr_fun (Ring.mul_inverse_cancel (operator k P) h) v
  change operator k P (cutoff k hθ P • Ring.inverse (operator k P) v) = _
  rw [map_smul, show operator k P (Ring.inverse (operator k P) v) = v from hmul]

/-- The cutoff inverse has operator action norm at most 1+2θ near the identity. -/
theorem norm_coefficient_apply_le {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (P : Parameters k) (v : Target k) : ‖coefficient k hθ P v‖ ≤ (1 + 2 * θ) * ‖v‖ := by
  by_cases hz : cutoff k hθ P = 0
  · simp only [coefficient, hz, zero_smul, _root_.zero_apply, norm_zero]
    positivity
  let w := coefficient k hθ P v
  have hclose := norm_operator_sub_one_le hθ (subset_tsupport _ hz)
  have hww : ‖w - operator k P w‖ ≤ θ * ‖w‖ := by
    change ‖(1 - operator k P : Target k →L[ℝ] Target k) w‖ ≤ _
    apply ((1 - operator k P : Target k →L[ℝ] Target k).le_opNorm w).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
  have hT : ‖operator k P w‖ ≤ ‖v‖ := by
    rw [show operator k P w = _ from operator_coefficient_apply hθ (by linarith) P v,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff k hθ).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff k hθ).le_one
  have htri := norm_add_le (w - operator k P w) (operator k P w)
  rw [sub_add_cancel] at htri
  have hw : (1 - θ) * ‖w‖ ≤ ‖v‖ := by linarith
  have hfac : (1 - θ) * (1 + 2 * θ) ≥ 1 := by
    nlinarith [mul_nonneg hθ.le (by linarith : 0 ≤ 1 - 2 * θ)]
  apply le_of_mul_le_mul_left (a := 1 - θ) _ (by linarith)
  rw [← mul_assoc]
  exact hw.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (norm_nonneg v))

/-- Entrywise supremum error squared is bounded by the squared Gram errors
that occur in the definition of a splitting map. -/
theorem norm_sub_identity_sq_le (k : ℕ) (P : Parameters k) :
    ‖P - identity k‖ ^ 2 ≤ ∑ a, ∑ b, (P a b - identity k a b) ^ 2 := by
  let S := ∑ a, ∑ b, (P a b - identity k a b) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : ‖P - identity k‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro b
    have hab : (P a b - identity k a b) ^ 2 ≤ S :=
      (Finset.single_le_sum (f := fun j => (P a j - identity k a j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (P i j - identity k i j) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    exact Real.le_sqrt_of_sq_le (by simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hab)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hP).trans_eq (Real.sq_sqrt hS)

/-- A single constant controls the mass lost by the inner weight using the
same elementwise squared error appearing in the splitting assumption. -/
theorem exists_one_sub_weight_le_sq_errors (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Parameters k,
      1 - weight k hθ P ≤ C * ∑ a, ∑ b, (P a b - identity k a b) ^ 2 := by
  let t := (weight k hθ).rIn
  have ht : 0 < t := (weight k hθ).rIn_pos
  refine ⟨(t ^ 2)⁻¹, by positivity, ?_⟩
  intro P
  by_cases h : ‖P - identity k‖ ≤ t
  · rw [(weight k hθ).one_of_mem_closedBall (mem_closedBall_iff_norm.mpr h), sub_self]
    positivity
  have hP : t ^ 2 ≤ ∑ a, ∑ b, (P a b - identity k a b) ^ 2 :=
    ((sq_le_sq₀ ht.le (norm_nonneg _)).mpr (le_of_not_ge h)).trans (norm_sub_identity_sq_le k P)
  apply (sub_le_self _ (weight k hθ).nonneg).trans
  rw [← div_eq_inv_mul, one_le_div (sq_pos_of_pos ht)]
  exact hP

/-- The first derivatives of both smooth profiles are globally bounded by a
single finite constant depending only on the rank and the cutoff parameter. -/
theorem exists_profile_derivative_bound (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Parameters k,
      ‖fderiv ℝ (coefficient k hθ) P‖ ≤ C ∧ ‖fderiv ℝ (weight k hθ) P‖ ≤ C := by
  have hK : ContDiff ℝ ∞ (coefficient k hθ) := contDiff_coefficient hθ hθ1
  have hq : ContDiff ℝ ∞ (weight k hθ) := (weight k hθ).contDiff
  obtain ⟨A, hA⟩ := (hK.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hasCompactSupport_coefficient hθ).fderiv ℝ)
  obtain ⟨B, hB⟩ := (hq.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((weight k hθ).hasCompactSupport.fderiv ℝ)
  exact ⟨max 1 (max A B), (le_max_left _ _).trans_lt' zero_lt_one, fun P =>
    ⟨(hA P).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB P).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

end DifferentialGeometry.HorizontalLift

end

end

section

/-! The smooth horizontal lift, its exact projected velocity, and metric speed. -/

noncomputable section

open Bundle Manifold Set Filter Finset
open scoped _root_.Manifold ContDiff _root_.Topology RealInnerProductSpace

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coefficient of the ath lifted gradient in the direction v. -/
def component (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (v : Target k) (a : Fin k) (x : M) : ℝ :=
  coefficient k hθ (gram g u x) v a

/-- The horizontal lift obtained from the cutoff inverse of the original Gram matrix. -/
def field (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (v : Target k) (x : M) : TangentSpace I x :=
  ∑ a, component g u hθ v a x • gradFun g (u a) x

/-- The inner weight for the original tuple. -/
def goodWeight (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : M) : ℝ := weight k hθ (gram g u x)

/-- The projected lift is the cutoff scalar times the prescribed vector, at every point. -/
theorem mfderiv_field_coord (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) (a : Fin k) (x : M) :
    mfderiv I 𝓘(ℝ, ℝ) (u a) x (field g u hθ v x) = cutoff k hθ (gram g u x) * v a := by
  have hh := congrArg (fun y : Target k => y a) (operator_coefficient_apply hθ hθ1 (gram g u x) v)
  rw [← inner_gradFun g (u a) x, field, map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ b, component g u hθ v b x * gram g u x a b) = _
  rw [show (∑ b, component g u hθ v b x * gram g u x a b) =
      operator k (gram g u x) (coefficient k hθ (gram g u x) v) a by
    rw [operator_apply_coord]
    exact sum_congr rfl fun b _ => mul_comm _ _]
  exact hh

/-- The projected velocity is exactly v wherever the inner weight is nonzero. -/
theorem mfderiv_field_coord_of_weight_ne_zero (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) {x : M}
    (hq : goodWeight g u hθ x ≠ 0) (a : Fin k) :
    mfderiv I 𝓘(ℝ, ℝ) (u a) x (field g u hθ v x) = v a := by
  rw [mfderiv_field_coord g u hθ hθ1 v a x,
    cutoff_eq_one_of_mem_weight_tsupport hθ (subset_tsupport _ hq), one_mul]

/-- The lift has speed at most (1+2θ) times the prescribed target speed. -/
theorem speed_field_le (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) (v : Target k) (x : M) :
    Real.sqrt (g.inner x (field g u hθ v x) (field g u hθ v x)) ≤ (1 + 2 * θ) * ‖v‖ := by
  let X := field g u hθ v x
  let c := coefficient k hθ (gram g u x) v
  let χ := cutoff k hθ (gram g u x)
  have hat (a : Fin k) : g.inner x (gradFun g (u a) x) X = χ * v a :=
    (inner_gradFun g (u a) x X).trans (mfderiv_field_coord g u hθ (by linarith) v a x)
  have he : g.inner x X X = inner ℝ c (χ • v) := by
    change g.inner x (∑ a : Fin k, c a • gradFun g (u a) x) X = _
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, hat,
      PiLp.inner_apply, PiLp.smul_apply, Real.inner_apply]
  have hn : ‖χ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff k hθ).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff k hθ).le_one
  have hnon : 0 ≤ (1 + 2 * θ) * ‖v‖ := by positivity
  apply Real.sqrt_le_iff.mpr ⟨hnon, ?_⟩
  change g.inner x X X ≤ _
  rw [he]
  apply (real_inner_le_norm c (χ • v)).trans
  apply (mul_le_mul (norm_coefficient_apply_le hθ hθh _ v) hn (norm_nonneg _) hnon).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hθ.le (norm_nonneg v)]) hnon

variable [I.Boundaryless] [T2Space M]

/-- The gradient section is smooth on the open set where its scalar is smooth. -/
theorem contMDiffOn_gradFun_section (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (gradFun g f x)) U := by
  intro x hx
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  apply ContMDiffAt.contMDiffWithinAt
  apply (gradFun_contMDiff_total_section g hF x).congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  congr 1
  rw [gradFun_def, gradFun_def, hy.mfderiv_eq]
  rfl

/-- Every scalar coefficient is smooth on the original smoothness domain. -/
theorem contMDiffOn_component (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) (a : Fin k) {U : Set M}
    (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (component g u hθ v a) U := by
  let L := (EuclideanSpace.proj a : Target k →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Target k) v)
  exact (L.contDiff.comp (contDiff_coefficient hθ hθ1)).contMDiff.comp_contMDiffOn
    (contMDiffOn_gradientGram g u hU hu)

/-- The actual vector field is a smooth local section on the original smoothness region. -/
theorem contMDiffOn_field (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => TotalSpace.mk' E x (field g u hθ v x)) U := by
  apply ContMDiffOn.sum_section (s := univ)
  intro a _
  exact (contMDiffOn_component g u hθ hθ1 v a hU hu).smul_section
    (contMDiffOn_gradFun_section g hU (hu a))

/-- The inner weight is smooth on the same region. -/
theorem contMDiffOn_goodWeight (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (goodWeight g u hθ) U := by
  have hq : ContDiff ℝ ∞ (weight k hθ) := (weight k hθ).contDiff
  exact hq.contMDiff.comp_contMDiffOn (contMDiffOn_gradientGram g u hU hu)

end DifferentialGeometry.HorizontalLift

end

end

section

/-! Differentiating the cutoff profiles along the actual manifold Gram map. -/

noncomputable section

open Bundle Manifold Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem profile_chain {k : ℕ} (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Q : Parameters k → Z}
    (hQ : ContDiff ℝ ∞ Q) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, Z) (Q ∘ gram g u) x w =
      fderiv ℝ Q (gram g u x) (mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w) := by
  have hd := ((contMDiffOn_gradientGram g u hU hu).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  exact DFunLike.congr_fun
    (((hQ.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv) w

/-- Directional derivatives of all lifted scalar coefficients are uniformly
controlled by the metric speed, target length and original Hessian sum. -/
theorem abs_mfderiv_component_le {k : ℕ} (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {θ C : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 ≤ C) {x : M} (hx : x ∈ U)
    (hD : ‖fderiv ℝ (coefficient k hθ) (gram g u x)‖ ≤ C)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (v : Target k) (a : Fin k) (w : TangentSpace I x) :
    |mvfderiv I (component g u hθ v a) x w| ≤
      C * ((4 * hessianSum g u x) * Real.sqrt (g.inner x w w)) * ‖v‖ := by
  let L : (Target k →L[ℝ] Target k) →L[ℝ] ℝ :=
    (EuclideanSpace.proj a : Target k →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ (Target k) v)
  let Q := coefficient k hθ
  let P := gram g u x
  let dP := mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w
  let B := fderiv ℝ Q P dP
  have hq : ContDiff ℝ ∞ Q := contDiff_coefficient hθ hθ1
  have hcomp : fderiv ℝ (L ∘ Q) P = L.comp (fderiv ℝ Q P) :=
    (L.hasFDerivAt.comp P (hq.differentiable (by simp) P).hasFDerivAt).fderiv
  have he : mfderiv I 𝓘(ℝ, ℝ) (component g u hθ v a) x w = (B v) a := by
    rw [show component g u hθ v a = (L ∘ Q) ∘ gram g u from rfl,
      profile_chain g u hU hu (L.contDiff.comp hq) hx w, hcomp]
    rfl
  have hb : ‖B‖ ≤ C * ((4 * hessianSum g u x) * Real.sqrt (g.inner x w w)) :=
    ((fderiv ℝ Q P).le_opNorm dP).trans
      (mul_le_mul hD (norm_mfderiv_gradientGram_apply_le g u hU hu hx hG w) (norm_nonneg _) hC)
  have he' := congrArg (fun t : ℝ => |t|) he
  apply he'.le.trans
  exact ((PiLp.norm_apply_le (B v) a).trans (B.le_opNorm v)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Directional derivative of the inner good-set weight obeys the same
Hessian bound, including throughout its transition annulus. -/
theorem abs_mfderiv_goodWeight_le {k : ℕ} (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) {x : M} (hx : x ∈ U)
    (hD : ‖fderiv ℝ (weight k hθ) (gram g u x)‖ ≤ C)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (w : TangentSpace I x) :
    |mvfderiv I (goodWeight g u hθ) x w| ≤
      C * ((4 * hessianSum g u x) * Real.sqrt (g.inner x w w)) := by
  let L := fderiv ℝ (weight k hθ) (gram g u x)
  let dP := mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w
  have hq : ContDiff ℝ ∞ (weight k hθ) := (weight k hθ).contDiff
  have he : mfderiv I 𝓘(ℝ, ℝ) (goodWeight g u hθ) x w = L dP :=
    profile_chain g u hU hu hq hx w
  apply (congrArg (fun t : ℝ => |t|) he).le.trans
  exact (L.le_opNorm dP).trans
    (mul_le_mul hD (norm_mfderiv_gradientGram_apply_le g u hU hu hx hG w) (norm_nonneg _) hC)

end DifferentialGeometry.HorizontalLift

end

end

section

/-!
# Divergence and weight transport of the horizontal lift

Harmonicity cancels each coefficient times the divergence of the corresponding
gradient. The remaining terms are controlled by bounded derivatives of the
smooth cutoff inverse and by the actual component Hessians.
-/

noncomputable section

open Bundle Manifold Set Finset
open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem divergence_finset {ι : Type*} (g : SmoothRiemannianMetric I M)
    (Y : ι → (x : M) → TangentSpace I x) (x : M) (s : Finset ι)
    (hY : ∀ a, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => TotalSpace.mk' E y (Y a y)) x) :
    divergence (LeviCivita g) (∑ a ∈ s, Y a) x = ∑ a ∈ s, divergence (LeviCivita g) (Y a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact divergence_zero _ _
  | insert a s ha ih =>
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y => TotalSpace.mk' E y ((∑ i ∈ s, Y i) y)) x := by
      simp only [Finset.sum_apply]
      exact MDifferentiableAt.sum_section (fun i _ => hY i)
    rw [sum_insert ha, sum_insert ha, divergence_add _ inferInstance (hY a) hsum, ih]

/-- The divergence reduces to the sum of the genuinely varying coefficient
derivatives, under harmonicity of the components at the point in question. -/
theorem divergence_field_eq (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (v : Target k) {x : M} (hx : x ∈ U)
    (hh : ∀ a, laplacian (LeviCivita g) g (u a) x = 0) :
    divergence (LeviCivita g) (field g u hθ v) x =
      ∑ a, mvfderiv I (component g u hθ v a) x (gradFun g (u a) x) := by
  let Y := fun a : Fin k => component g u hθ v a • gradFun g (u a)
  have hc a := (contMDiffOn_component g u hθ hθ1 v a hU hu).contMDiffAt (hU.mem_nhds hx)
    |>.mdifferentiableAt (by simp)
  have hg a := (contMDiffOn_gradFun_section g hU (hu a)).contMDiffAt (hU.mem_nhds hx)
    |>.mdifferentiableAt (by simp)
  have hY : field g u hθ v = ∑ a, Y a := by
    funext y
    simp only [Y, field, Finset.sum_apply]
    rfl
  rw [hY, divergence_finset g Y x univ (fun a => (hc a).smul_section (hg a))]
  apply sum_congr rfl
  intro a _
  rw [show divergence (LeviCivita g) (Y a) x = _ from
    divergence_smul (LeviCivita g) inferInstance (hc a) (hg a)]
  have hz : divergence (LeviCivita g) (gradFun g (u a)) x = 0 := hh a
  rw [hz, mul_zero, zero_add]

/-- The common transport-cost constant depends only on the target rank and
matrix tolerance. The choice takes place in finite-dimensional coefficient space. -/
def transportConstant (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) : ℝ :=
  (k + 1) * (8 * (exists_profile_derivative_bound k hθ (by linarith)).choose)

theorem transportConstant_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) :
    0 < transportConstant k hθ hθh := by
  have hD := (exists_profile_derivative_bound k hθ (by linarith)).choose_spec.1
  unfold transportConstant
  positivity

/-- A single rank- and tolerance-dependent constant bounds both the actual
divergence and the change of the good weight along unit target translations. -/
theorem transport_cost_le {k : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) {x : M} (hx : x ∈ U)
    (hh : ∀ a, laplacian (LeviCivita g) g (u a) x = 0)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (v : Target k) (hv : ‖v‖ ≤ 1) :
    |mvfderiv I (goodWeight g u hθ) x (field g u hθ v x)| +
      |divergence (LeviCivita g) (field g u hθ v) x| ≤
        transportConstant k hθ hθh * hessianSum g u x := by
  have hθ1 : θ < 1 := by linarith
  let D := (exists_profile_derivative_bound k hθ hθ1).choose
  obtain ⟨hD, hprof⟩ := (exists_profile_derivative_bound k hθ hθ1).choose_spec
  change 0 < D at hD
  let H := hessianSum g u x
  have hH : 0 ≤ H := hessianSum_nonneg g u x
  have hC (a : Fin k) :
      |mvfderiv I (component g u hθ v a) x (gradFun g (u a) x)| ≤ 8 * D * H := by
    apply (abs_mfderiv_component_le g u hU hu hθ hθ1 hD.le hx (hprof _).1 hG v a _).trans
    calc
      _ ≤ D * ((4 * H) * 2) * 1 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG a) (by positivity)) hD.le)
          hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hdiv : |divergence (LeviCivita g) (field g u hθ v) x| ≤ k * (8 * D * H) := by
    rw [divergence_field_eq g u hU hu hθ hθ1 v hx hh]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin k, 8 * D * H := sum_le_sum (fun a _ => hC a)
      _ = _ := by simp [nsmul_eq_mul]
  have hspeed := speed_field_le g u hθ hθh v x
  have hX : Real.sqrt (g.inner x (field g u hθ v x) (field g u hθ v x)) ≤ 2 := by
    apply hspeed.trans
    calc
      _ ≤ (1 + 2 * θ) * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ _ := by linarith
  have hq := (abs_mfderiv_goodWeight_le g u hU hu hθ hD.le hx (hprof _).2 hG
    (field g u hθ v x)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hX (show 0 ≤ 4 * H by positivity)) hD.le)
  exact (add_le_add hq hdiv).trans_eq (by dsimp [H, D, transportConstant]; ring)

end DifferentialGeometry.HorizontalLift

end

end

section

/-! Relative-volume comparison for conditional probability measures. -/
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Nested normalized restrictions are controlled by the relative mass ratio.
No absolute lower bound on either mass occurs. -/
theorem cond_le_smul_cond_of_mass_le {A B : Set X} (hAB : A ⊆ B)
    (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D : ℝ≥0∞} (hmass : μ B ≤ D * μ A) : μ[|A] ≤ D • μ[|B] := by
  have hB0 : μ B ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hA0) (measure_mono hAB))
  have hscale : (μ A)⁻¹ ≤ D * (μ B)⁻¹ := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBfin)).mpr
    calc
      (μ A)⁻¹ * μ B ≤ (μ A)⁻¹ * (D * μ A) := by gcongr
      _ = D := by
        rw [← mul_assoc, mul_comm (μ A)⁻¹ D, mul_assoc,
          ENNReal.inv_mul_cancel hA0 hAfin, mul_one]
  unfold cond
  rw [smul_smul]
  calc
    (μ A)⁻¹ • μ.restrict A ≤ (μ A)⁻¹ • μ.restrict B := by
      gcongr
    _ ≤ (D * (μ B)⁻¹) • μ.restrict B := by gcongr

/-- Relative doubling transfers a normalized nonnegative error bound to a
smaller set, independently of collapse. Extended integrals need no measurability. -/
theorem lintegral_cond_le_of_mass_le {A B : Set X} (hAB : A ⊆ B)
    (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D η : ℝ≥0∞} (hmass : μ B ≤ D * μ A) (f : X → ℝ≥0∞)
    (hf : (∫⁻ x, f x ∂μ[|B]) ≤ η) : (∫⁻ x, f x ∂μ[|A]) ≤ D * η := by
  calc
    (∫⁻ x, f x ∂μ[|A]) ≤ ∫⁻ x, f x ∂(D • μ[|B]) :=
      lintegral_mono' (cond_le_smul_cond_of_mass_le hAB hA0 hAfin hBfin hmass) le_rfl
    _ = D * ∫⁻ x, f x ∂μ[|B] := lintegral_smul_measure D f
    _ ≤ D * η := by gcongr
end ProbabilityTheory

namespace ProbabilityTheory
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The real-integral version of relative conditional averaging, suitable for
nonnegative Gram errors and Hessian energies. -/
theorem integral_cond_le_of_mass_le {A B : Set X} (hAB : A ⊆ B)
    (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D η : ℝ} (hD : 0 ≤ D) (hmass : μ B ≤ ENNReal.ofReal D * μ A)
    (f : X → ℝ) (hnonneg : ∀ x, 0 ≤ f x) (hf : Integrable f μ[|B])
    (hbound : (∫ x, f x ∂μ[|B]) ≤ η) : (∫ x, f x ∂μ[|A]) ≤ D * η := by
  have hfi : Integrable f (ENNReal.ofReal D • μ[|B]) := hf.smul_measure (by simp)
  calc
    (∫ x, f x ∂μ[|A]) ≤ ∫ x, f x ∂(ENNReal.ofReal D • μ[|B]) :=
      integral_mono_measure (cond_le_smul_cond_of_mass_le hAB hA0 hAfin hBfin hmass)
        (Filter.Eventually.of_forall hnonneg) hfi
    _ = D * ∫ x, f x ∂μ[|B] := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hD, smul_eq_mul]
    _ ≤ D * η := mul_le_mul_of_nonneg_left hbound hD
end ProbabilityTheory

end

section

/-! Conditional mean oscillation controlled by actual pairwise differences. -/
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The distance from a probability mean is bounded by the average distance. -/
theorem enorm_sub_integral_le_lintegral_enorm_sub [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ‖c - ∫ x, f x ∂μ‖ₑ ≤ ∫⁻ x, ‖c - f x‖ₑ ∂μ := by
  have h : (∫ x, c - f x ∂μ) = c - ∫ x, f x ∂μ := by
    rw [integral_sub (integrable_const c) hf]
    simp
  rw [← h]
  exact enorm_integral_le_lintegral_enorm _

/-- Mean oscillation on a positive finite-mass set is controlled by its
pair-difference integral divided by its mass. -/
theorem lintegral_enorm_sub_cond_le_pair_integral [SFinite μ]
    {A : Set X} (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞)
    {f : X → ℝ} (hf : IntegrableOn f A μ) :
    (∫⁻ x in A, ‖f x - ∫ y, f y ∂μ[|A]‖ₑ ∂μ) ≤
      (μ A)⁻¹ * ∫⁻ xy in A ×ˢ A, ‖f xy.1 - f xy.2‖ₑ ∂μ.prod μ := by
  let : IsProbabilityMeasure μ[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfin
  have hfn : Integrable f μ[|A] := hf.smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hpair : AEMeasurable (fun xy : X × X => ‖f xy.1 - f xy.2‖ₑ)
      ((μ.prod μ).restrict (A ×ˢ A)) := by
    rw [← Measure.prod_restrict]
    exact (hf.aemeasurable.comp_fst.sub hf.aemeasurable.comp_snd).enorm
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y, ‖f x - f y‖ₑ ∂μ[|A] ∂μ :=
      lintegral_mono (fun x => enorm_sub_integral_le_lintegral_enorm_sub hfn (f x))
    _ = ∫⁻ x in A, (μ A)⁻¹ * ∫⁻ y in A, ‖f x - f y‖ₑ ∂μ ∂μ := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ = (μ A)⁻¹ * ∫⁻ x in A, ∫⁻ y in A, ‖f x - f y‖ₑ ∂μ ∂μ :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hA0)
    _ = _ := by rw [setLIntegral_prod _ hpair]
/-- A set-integral estimate and a relative mass bound yield a normalized
estimate, without any absolute noncollapse or integrability assumption. -/
theorem lintegral_cond_le_of_setLIntegral_le_of_mass_le
    {A B : Set X} (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞)
    (hB0 : μ B ≠ 0) (hBfin : μ B ≠ ∞) {C D : ℝ≥0∞}
    {f g : X → ℝ≥0∞} (hmass : μ B ≤ D * μ A)
    (hfg : (∫⁻ x in A, f x ∂μ) ≤ C * ∫⁻ x in B, g x ∂μ) :
    (∫⁻ x, f x ∂μ[|A]) ≤ C * D * ∫⁻ x, g x ∂μ[|B] := by
  have hscaled : (μ A)⁻¹ * μ B ≤ D := by
    calc
      _ ≤ (μ A)⁻¹ * (D * μ A) := mul_le_mul' le_rfl hmass
      _ = D := by rw [mul_left_comm, ENNReal.inv_mul_cancel hA0 hAfin, mul_one]
  have hrecover : (∫⁻ x in B, g x ∂μ) = μ B * ∫⁻ x, g x ∂μ[|B] := by
    simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hB0 hBfin, one_mul]
  calc
    _ = (μ A)⁻¹ * ∫⁻ x in A, f x ∂μ := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ ≤ (μ A)⁻¹ * (C * ∫⁻ x in B, g x ∂μ) := mul_le_mul' le_rfl hfg
    _ = C * ((μ A)⁻¹ * μ B) * ∫⁻ x, g x ∂μ[|B] := by rw [hrecover]; ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hscaled) le_rfl
end MeasureTheory

end

section

/-! Nonnegative mean-square and conditional-variance estimates. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Cauchy--Schwarz for a nonnegative probability integral, including infinite
values and requiring only almost-everywhere measurability. -/
theorem sq_lintegral_le_lintegral_sq [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  norm_num only [Pi.mul_apply, ENNReal.rpow_two, one_pow, lintegral_one,
    measure_univ, ENNReal.one_rpow, mul_one] at h
  have hc (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [hc] using pow_le_pow_left' h 2

/-- Squared distance from a probability mean is bounded by mean squared distance. -/
theorem enorm_sub_integral_sq_le_lintegral_enorm_sub_sq [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ‖c - ∫ x, f x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖c - f x‖ₑ ^ 2 ∂μ := by
  apply (pow_le_pow_left' (enorm_sub_integral_le_lintegral_enorm_sub hf c) 2).trans
  exact sq_lintegral_le_lintegral_sq (aemeasurable_const.sub hf.aemeasurable).enorm

/-- The conditional variance is controlled by the actual pairwise squared
oscillation, without requiring square-integrability. -/
theorem lintegral_enorm_sub_cond_sq_le_pair_integral [SFinite μ]
    {A : Set X} (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞)
    {f : X → ℝ} (hf : IntegrableOn f A μ) :
    (∫⁻ x in A, ‖f x - ∫ y, f y ∂μ[|A]‖ₑ ^ 2 ∂μ) ≤
      (μ A)⁻¹ * ∫⁻ xy in A ×ˢ A, ‖f xy.1 - f xy.2‖ₑ ^ 2 ∂μ.prod μ := by
  let : IsProbabilityMeasure μ[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfin
  have hfn : Integrable f μ[|A] := hf.smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hpair : AEMeasurable (fun xy : X × X => ‖f xy.1 - f xy.2‖ₑ ^ 2)
      ((μ.prod μ).restrict (A ×ˢ A)) := by
    rw [← Measure.prod_restrict]
    exact (hf.aemeasurable.comp_fst.sub hf.aemeasurable.comp_snd).enorm.pow_const 2
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 ∂μ[|A] ∂μ :=
      lintegral_mono (fun x => enorm_sub_integral_sq_le_lintegral_enorm_sub_sq hfn (f x))
    _ = ∫⁻ x in A, (μ A)⁻¹ * ∫⁻ y in A, ‖f x - f y‖ₑ ^ 2 ∂μ ∂μ := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ = (μ A)⁻¹ * ∫⁻ x in A, ∫⁻ y in A, ‖f x - f y‖ₑ ^ 2 ∂μ ∂μ :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hA0)
    _ = _ := by rw [setLIntegral_prod _ hpair]
end MeasureTheory

end

end

section

/-!
# Average cost of the horizontal lift

The two original splitting averages control loss of the initial weight and
the total transport cost, with no assumed estimate on flows or images.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Finset ProbabilityTheory
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrated first Hessian lengths are small under the original squared
splitting averages on B₂. The estimate uses extended integrals throughout. -/
theorem lintegral_hessianSum_le {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ : ℝ} (hu : IsComponentSplittingOnBall g u p 2 δ) :
    (∫⁻ x, ENNReal.ofReal (hessianSum g u x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]) ≤ k * ENNReal.ofReal δ := by
  let U := riemannianBallOf g p 2
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|U]
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hu.mass_ne_zero hu.mass_ne_top
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  let h := fun a x => Real.sqrt (normSq0S g x 2 (hessTensorAt g (u a) x))
  have hm (a : Fin k) : AEMeasurable (fun x => ENNReal.ofReal (h a x)) ν := by
    have hc : ContinuousOn (h a) U := fun x hx =>
      (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU (hu.smooth a) hx).sqrt
        |>.continuousWithinAt
    exact ((hc.aestronglyMeasurable hU.measurableSet).smul_measure _).aemeasurable.ennreal_ofReal
  have hbound (a : Fin k) : (∫⁻ x, ENNReal.ofReal (h a x) ∂ν) ≤ ENNReal.ofReal δ := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow hu.tolerance_pos.le]
    apply (sq_lintegral_le_lintegral_sq (hm a)).trans
    have he x : (ENNReal.ofReal (h a x)) ^ 2 = ENNReal.ofReal
        (normSq0S g x 2 (hessTensorAt g (u a) x)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (normSq0S_nonneg g x 2 _)]
    simp_rw [he]
    apply le_trans _ (hu.hessian a).le
    calc
      _ = 1 * ∫⁻ x, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x)) ∂ν := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ 2)) le_rfl
  calc
    _ = ∫⁻ x, ∑ a, ENNReal.ofReal (h a x) ∂ν := lintegral_congr fun x =>
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
    _ = ∑ a, ∫⁻ x, ENNReal.ofReal (h a x) ∂ν := lintegral_finsetSum' _ fun a _ => hm a
    _ ≤ ∑ _ : Fin k, ENNReal.ofReal δ := sum_le_sum fun a _ => hbound a
    _ = _ := by simp [nsmul_eq_mul]

/-- The dimensional constant for the loss of the initial good-set weight. -/
def deficitConstant (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : ℝ :=
  (exists_one_sub_weight_le_sq_errors k hθ).choose

theorem deficitConstant_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < deficitConstant k hθ :=
  (exists_one_sub_weight_le_sq_errors k hθ).choose_spec.1

/-- A splitting map has small mean loss of good-set weight. -/
theorem lintegral_goodWeight_deficit_le {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ : ℝ} (hθ : 0 < θ) (hu : IsComponentSplittingOnBall g u p 2 δ) :
    (∫⁻ x, ENNReal.ofReal (1 - goodWeight g u hθ x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]) ≤
        ENNReal.ofReal (deficitConstant k hθ) * (k ^ 2 * ENNReal.ofReal (δ ^ 2)) := by
  let U := riemannianBallOf g p 2
  let ν := (riemannianVolumeMeasure I M g)[|U]
  let F := fun (a b : Fin k) x => (gram g u x a b - identity k a b) ^ 2
  let C := deficitConstant k hθ
  have hC : 0 ≤ C := (deficitConstant_pos k hθ).le
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hm a b : AEMeasurable (fun x => ENNReal.ofReal (F a b x)) ν := by
    have hc := (contMDiffOn_inner_gradFun g hU (hu.smooth a) (hu.smooth b)).continuousOn
    have he : ContinuousOn (F a b) U := (hc.sub (continuousOn_const (c := identity k a b))).pow 2
    exact ((he.aestronglyMeasurable hU.measurableSet).smul_measure _).aemeasurable.ennreal_ofReal
  have he a b : (∫⁻ x, ENNReal.ofReal (F a b x) ∂ν) ≤ ENNReal.ofReal (δ ^ 2) := by
    simpa only [F, gram, gradientGram, Matrix.of_apply, identity, Matrix.one_apply] using!
      (hu.gram a b).le
  have hs x : ENNReal.ofReal (∑ a, ∑ b, F a b x) = ∑ a, ∑ b, ENNReal.ofReal (F a b x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _]
    exact sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ∑ a, ∑ b, ENNReal.ofReal (F a b x) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← hs, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal ((exists_one_sub_weight_le_sq_errors k hθ).choose_spec.2 _)
    _ = ENNReal.ofReal C * ∑ a, ∑ b, ∫⁻ x, ENNReal.ofReal (F a b x) ∂ν := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum' _ (fun a _ => Finset.aemeasurable_fun_sum _ (fun b _ => hm a b))]
      congr 1
      exact sum_congr rfl fun a _ => lintegral_finsetSum' _ fun b _ => hm a b
    _ ≤ ENNReal.ofReal C * ∑ _ : Fin k, ∑ _ : Fin k, ENNReal.ofReal (δ ^ 2) :=
      mul_le_mul' le_rfl (sum_le_sum fun a _ => sum_le_sum fun b _ => he a b)
    _ = _ := by simp [C, nsmul_eq_mul, sq, mul_assoc]

/-- The expected cost per unit time, including the divergence and motion of the
inner weight, follows directly from the original radius-two splitting data. -/
theorem lintegral_transport_cost_le {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hδ : δ ≤ 1) (v : Target k) (hv : ‖v‖ ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (|mvfderiv I (goodWeight g u hθ) x (field g u hθ v x)| +
      |divergence (LeviCivita g) (field g u hθ v) x|)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]) ≤
        ENNReal.ofReal (transportConstant k hθ hθh) * (k * ENNReal.ofReal δ) := by
  let U := riemannianBallOf g p 2
  let ν := (riemannianVolumeMeasure I M g)[|U]
  let C := transportConstant k hθ hθh
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (hessianSum g u x) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_cond_mem (μ := riemannianVolumeMeasure I M g) hU.measurableSet] with x hx
      rw [← ENNReal.ofReal_mul (transportConstant_pos k hθ hθh).le]
      exact ENNReal.ofReal_le_ofReal (transport_cost_le hθ hθh g u hU hu.smooth hx
        (fun a => hu.harmonic a x hx) (fun a => (hu.gradient a x hx).trans (by linarith)) v hv)
    _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (hessianSum g u x) ∂ν :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_hessianSum_le hu)

end DifferentialGeometry.HorizontalLift

end

end

section

/-! Euclidean image outer volume under a matrix change of coordinates. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry

/-- The Euclidean-valued map corresponding to an ordered family of scalar functions. -/
def euclideanTuple {X : Type*} {k : ℕ} (u : Fin k → X → ℝ) (x : X) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun a => u a x)

/-- Euclidean volume of an arbitrary image equals ordinary product Lebesgue
outer measure of the corresponding coordinate image. -/
theorem volume_image_euclideanTuple_eq_pi {X : Type*} {k : ℕ} (u : Fin k → X → ℝ) (S : Set X) :
    volume (euclideanTuple u '' S) = volume ((fun x a => u a x) '' S) := by
  let e := (MeasurableEquiv.toLp 2 (Fin k → ℝ))
  have he := e.measurableEmbedding
  have hm : Measure.map e volume = volume := (PiLp.volume_preserving_toLp (Fin k)).map_eq
  have hs : euclideanTuple u '' S = e '' ((fun x a => u a x) '' S) := by
    rw [image_image]
    rfl
  rw [hs, ← hm, he.map_apply, e.injective.preimage_image]

/-- Equation (4.17) for the Euclidean image of every subset. The outer
measure identity needs no measurability assumption on the input subset. -/
theorem volume_image_euclideanTuple_matrix_rows {X : Type*} {k : ℕ}
    (u : Fin k → X → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (S : Set X) :
    volume (euclideanTuple (fun i x => ∑ a, A i a * u a x) '' S) =
      ENNReal.ofReal |A.det| * volume (euclideanTuple u '' S) := by
  rw [volume_image_euclideanTuple_eq_pi, volume_image_euclideanTuple_eq_pi]
  have hset : (fun x i => ∑ a, A i a * u a x) '' S =
      (Matrix.toLin' A) '' ((fun x a => u a x) '' S) := by
    rw [image_image]
    rfl
  rw [hset, Measure.addHaar_image_linearMap, LinearMap.det_toLin']

/-- Componentwise radial variation by at most R places the coordinate image in
a cube of side 2R. In particular this is valid in rank zero. -/
theorem volume_image_euclideanTuple_le_of_coord_bound {X : Type*} {k : ℕ}
    (u : Fin k → X → ℝ) (S : Set X) (c : Fin k → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ S, ∀ a, |u a x - c a| ≤ R) :
    volume (euclideanTuple u '' S) ≤ ENNReal.ofReal ((2 * R) ^ k) := by
  rw [volume_image_euclideanTuple_eq_pi]
  have hsub : ((fun x a => u a x) '' S) ⊆ Metric.closedBall c R := by
    rintro _ ⟨x, hx, rfl⟩
    apply (dist_pi_le_iff hR).2
    intro a
    exact h x hx a
  simpa only [Real.volume_pi_closedBall _ hR, Fintype.card_fin] using
    measure_mono (μ := volume) hsub

end DifferentialGeometry

end

end

section

/-! Euclidean-valued velocity and unnormalized reference-ball transport budgets. -/

noncomputable section

open Bundle Manifold Set MeasureTheory ProbabilityTheory
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Smooth scalar coordinates assemble to a smooth map into the Euclidean target. -/
theorem contMDiffOn_euclideanTuple {k : ℕ} {u : Fin k → M → ℝ} {U : Set M}
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, Target k) ∞ (euclideanTuple u) U :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap.contDiff
    |>.contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.mpr hu)

/-- The full Euclidean-valued differential translates by the prescribed
vector wherever the good weight is nonzero. -/
theorem mvfderiv_euclideanTuple_field_of_weight_ne_zero (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (v : Target k) {x : M} (hx : x ∈ U) (hq : goodWeight g u hθ x ≠ 0) :
    mvfderiv I (euclideanTuple u) x (field g u hθ v x) = v := by
  have hd := ((contMDiffOn_euclideanTuple hu).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  apply PiLp.ext
  intro a
  let L := (EuclideanSpace.proj a : Target k →L[ℝ] ℝ)
  have he := DFunLike.congr_fun (L.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv (field g u hθ v x)
  exact he.symm.trans (mfderiv_field_coord_of_weight_ne_zero g u hθ hθ1 v hq a)

theorem goodWeight_mem_Icc (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : M) : goodWeight g u hθ x ∈ Icc 0 1 :=
  ⟨(weight k hθ).nonneg, (weight k hθ).le_one⟩

theorem one_sub_goodWeight_le (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : M) : 1 - goodWeight g u hθ x ≤
      deficitConstant k hθ * ∑ a, ∑ b, (gram g u x a b - identity k a b) ^ 2 :=
  (exists_one_sub_weight_le_sq_errors k hθ).choose_spec.2 _

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem setLIntegral_le_of_cond_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {U : Set X} (hU : μ U ≠ 0) (hU' : μ U ≠ ⊤) {f : X → ℝ≥0∞} {A : ℝ≥0∞}
    (h : (∫⁻ x, f x ∂μ[|U]) ≤ A) : (∫⁻ x in U, f x ∂μ) ≤ A * μ U := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure] at h
  calc
    _ = ((μ U)⁻¹ * ∫⁻ x in U, f x ∂μ) * μ U := by
      rw [mul_right_comm, ENNReal.inv_mul_cancel hU hU', one_mul]
    _ ≤ _ := mul_le_mul' h le_rfl

/-- The original ball bounds the unnormalized losses for each target direction.
The constants are fixed before choosing the manifold, metric, ball and map. -/
theorem reference_ball_transport_budgets {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hδ : δ ≤ 1) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g p 2
    (∫⁻ x in U, ENNReal.ofReal (1 - goodWeight g u hθ x) ∂μ) ≤
      ENNReal.ofReal (deficitConstant k hθ) * (k ^ 2 * ENNReal.ofReal (δ ^ 2)) * μ U ∧
    ∀ v : Target k, ‖v‖ ≤ 1 →
      (∫⁻ x in U, ENNReal.ofReal (|mvfderiv I (goodWeight g u hθ) x (field g u hθ v x)| +
        |divergence (LeviCivita g) (field g u hθ v) x|) ∂μ) ≤
        ENNReal.ofReal (transportConstant k hθ hθh) * (k * ENNReal.ofReal δ) * μ U := by
  exact ⟨setLIntegral_le_of_cond_le _ hu.mass_ne_zero hu.mass_ne_top
    (lintegral_goodWeight_deficit_le hθ hu), fun v hv =>
    setLIntegral_le_of_cond_le _ hu.mass_ne_zero hu.mass_ne_top
      (lintegral_transport_cost_le hθ hθh hu hδ v hv)⟩

end DifferentialGeometry.HorizontalLift

end

end

section

/-! A chart given by the genuine squared distances to nearby landmarks. -/
noncomputable section
open Manifold Set Metric Filter
open scoped _root_.Manifold ContDiff _root_.Topology
namespace DifferentialGeometry.Geometry.Riemannian

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M] [NeZero (Module.finrank ℝ (Euc n))]

/-- Arbitrarily nearby landmarks yield a system of half squared distance functions whose
joint differential is invertible and which is smooth on a common open neighborhood. -/
theorem exists_distance_landmarks_invertible (g : SmoothRiemannianMetric (𝓡 n) M) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ a : Fin n → M, (∀ i, a i ∈ U) ∧ ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (euclideanTuple fun i => halfSquaredEDistOf g (a i)) W ∧
      (mfderiv (𝓡 n) (𝓡 n) (euclideanTuple fun i => halfSquaredEDistOf g (a i)) p).IsInvertible :=
      by
  obtain ⟨W, hW, hp, hsm⟩ := exists_open_smooth_halfSquaredEDistOf g p
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  choose a ha t ht _ hd using fun i => exists_landmark_mfderiv_of_tangent g p (b i)
    (b.ne_zero i) (inter_mem hU (hW.mem_nhds hp))
  let f := euclideanTuple (fun i => halfSquaredEDistOf g (a i))
  have hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f W :=
    HorizontalLift.contMDiffOn_euclideanTuple fun i => hsm _ (ha i).2
  have hdf := (hf.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  let D := mfderiv (𝓡 n) (𝓡 n) f p
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have horth (i : Fin n) : g.inner p (b i) w = 0 := by
      let P := (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ)
      have he := DFunLike.congr_fun (P.hasMFDerivAt.comp p hdf.hasMFDerivAt).mfderiv w
      change mfderiv (𝓡 n) 𝓘(ℝ) (halfSquaredEDistOf g (a i)) p w = P (D w) at he
      change D w = 0 at hw
      rw [hd i w, hw] at he
      change -(t i * g.inner p (b i) w) = 0 at he
      rw [neg_eq_zero, mul_eq_zero] at he
      exact he.resolve_left (ht i).ne'
    have hzero : (g.inner p w).toLinearMap = 0 := by
      apply b.ext
      intro i
      exact (g.symm p w (b i)).trans (horth i)
    by_contra hne
    exact (g.pos p w hne).ne' (DFunLike.congr_fun hzero w)
  refine ⟨a, fun i => (ha i).1, W, hW, hp, hf, ?_⟩
  exact ⟨(D.toLinearMap.linearEquivOfInjective hinj rfl).toContinuousLinearEquiv, rfl⟩

/-- Smooth inverse coordinates built from squared distance to n arbitrarily nearby points. -/
theorem exists_distance_landmark_chart (g : SmoothRiemannianMetric (𝓡 n) M) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ a : Fin n → M, (∀ i, a i ∈ U) ∧
      ∃ P : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Euc n) ∞, p ∈ P.source ∧
        EqOn (euclideanTuple fun i => halfSquaredEDistOf g (a i)) P P.source := by
  obtain ⟨a, ha, W, hW, hp, hF, hD⟩ := exists_distance_landmarks_invertible g p hU
  let f := euclideanTuple fun i => halfSquaredEDistOf g (a i)
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) 1 f p :=
    (hF.contMDiffAt (hW.mem_nhds hp)).of_le (by exact_mod_cast le_top)
  obtain ⟨P, hpP, he⟩ := Coordinates.contMDiffAt_isLocalDiffeomorphAt_of_mfderiv
    (n := 1) le_rfl (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤)) h1 hD
  let V := W ∩ P.source
  have hV : IsOpen V := hW.inter P.open_source
  have hfV := hF.mono (inter_subset_left (s := W) (t := P.source))
  obtain ⟨Q, hpQ, _, hQ⟩ := Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty hV
    (show p ∈ V from ⟨hp, hpP⟩) hfV (by
      intro z hz
      have hloc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) 1 f z := ⟨P, hz.2, he⟩
      have hmd := (hfV.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
      exact hmd.isInvertible_mfderiv_iff.mp (hloc.isInvertible_mfderiv (by norm_num)))
  exact ⟨a, ha, Q, hpQ, hQ⟩

end DifferentialGeometry.Geometry.Riemannian

end

end

section

/-! Local Myers–Steenrod for the intrinsic distances of smooth Riemannian metrics. -/
noncomputable section
open Manifold Set Metric Filter
open scoped _root_.Manifold ContDiff _root_.Topology
namespace DifferentialGeometry.Geometry.Riemannian

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Euc n) M] [ChartedSpace (Euc n) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [T2Space (TangentBundle (𝓡 n) N)] [ConnectedSpace N] [NeZero (Module.finrank ℝ (Euc n))]

/-- If an open partial homeomorphism locally preserves the smooth intrinsic distances
of two manifolds, then it is smooth at the center. Neither metric need be complete. -/
theorem contMDiffAt_of_local_riemannianEDistOf_eq (g : SmoothRiemannianMetric (𝓡 n) M)
    (h : SmoothRiemannianMetric (𝓡 n) N) (e : OpenPartialHomeomorph M N) {p : M}
    (hp : p ∈ e.source) {V : Set M} (hV : V ∈ 𝓝 p)
    (hd : ∀ x ∈ V, ∀ y ∈ V, riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ e p := by
  obtain ⟨D, hD, hpD, hs⟩ := exists_open_smooth_halfSquaredEDistOf g p
  obtain ⟨a, ha, P, hpP, hP⟩ := exists_distance_landmark_chart h (e p)
    (e.image_mem_nhds hp (inter_mem hV (hD.mem_nhds hpD)))
  choose b hb he using ha
  have htuple := HorizontalLift.contMDiffOn_euclideanTuple (I := 𝓡 n)
    (fun i => hs (b i) (hb i).2)
  have hpQ : ∀ᶠ x in 𝓝 p, e x ∈ P.source :=
    (e.continuousAt hp).tendsto.eventually (P.open_source.mem_nhds hpP)
  have hPe : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x => P (e x)) p := by
    apply (htuple.contMDiffAt (hD.mem_nhds hpD)).congr_of_eventuallyEq
    filter_upwards [hpQ, hV] with x hx hy
    rw [← hP hx]
    apply PiLp.ext
    intro i
    change halfSquaredEDistOf h (a i) (e x) = halfSquaredEDistOf g (b i) x
    rw [← he i, halfSquaredEDistOf, halfSquaredEDistOf, hd x hy (b i) (hb i).1]
  have hinv := P.symm.contMDiffOn_toFun.contMDiffAt (P.open_target.mem_nhds (P.map_source hpP))
  apply (hinv.comp p hPe).congr_of_eventuallyEq
  filter_upwards [hpQ] with x hx
  exact (P.left_inv hx).symm

/-- The smoothness obtained from local distance preservation automatically identifies
the full Riemannian inner product by the intrinsic first-order distance formula. -/
theorem inner_mfderiv_of_local_riemannianEDistOf_eq [T2Space (TangentBundle (𝓡 n) M)]
    (g : SmoothRiemannianMetric (𝓡 n) M) (h : SmoothRiemannianMetric (𝓡 n) N)
    (e : OpenPartialHomeomorph M N) {p : M} (hp : p ∈ e.source) {V : Set M} (hV : V ∈ 𝓝 p)
    (hd : ∀ x ∈ V, ∀ y ∈ V, riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y)
    (v w : TangentSpace (𝓡 n) p) :
    h.inner (e p) (mfderiv (𝓡 n) (𝓡 n) e p v) (mfderiv (𝓡 n) (𝓡 n) e p w) = g.inner p v w := by
  have hc := (contMDiffAt_of_local_riemannianEDistOf_eq g h e hp hV hd).mdifferentiableAt (by simp)
  apply (inner_mfderiv_eq_mul_of_eventually_riemannian_distance_eq g h e p 1 hc ?_ v w).trans
  · simp
  · filter_upwards [hV] with x hx
    rw [hd x hx p (mem_of_mem_nhds hV), one_mul]

end DifferentialGeometry.Geometry.Riemannian

end

end

section

/-! # The smooth Riemannian isometry between two compact limits -/

noncomputable section

namespace RicciFlow.CompactComparisonLimits

open Filter Set Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))]
  {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (Euc n) X] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ X] [IsManifold (𝓡 n) ∞ M]
  [T2Space X] [T2Space M] [T2Space (TangentBundle (𝓡 n) X)] [T2Space (TangentBundle (𝓡 n) M)]
  [ConnectedSpace X] [ConnectedSpace M]

/-- A distance-preserving homeomorphism of smooth Riemannian manifolds
is a smooth diffeomorphism with exactly the original Riemannian pullback.
The squared-distance coordinates give its smoothness in both directions. -/
theorem smooth_isometry_of_riemannian_distances [SigmaCompactSpace X] [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric (𝓡 n) X) (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : X ≃ₜ M) (hd : ∀ x z, riemannianEDistOf g (f x) (f z) = riemannianEDistOf h x z) :
    ∃ F : X ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, (∀ x, F x = f x) ∧ Diffeomorph.pullbackMetricCross g F = h := by
  have hrev (y z : M) : riemannianEDistOf h (f.symm y) (f.symm z) = riemannianEDistOf g y z := by
    simpa only [f.apply_symm_apply] using (hd (f.symm y) (f.symm z)).symm
  let F : X ≃ₘ⟮𝓡 n, 𝓡 n⟯ M :=
    { toEquiv := f.toEquiv
      contMDiff_toFun := fun x => contMDiffAt_of_local_riemannianEDistOf_eq h g
        f.toOpenPartialHomeomorph (mem_univ x) (univ_mem : Set.univ ∈ 𝓝 x)
        (fun u _ v _ => hd u v)
      contMDiff_invFun := fun y => contMDiffAt_of_local_riemannianEDistOf_eq g h
        f.symm.toOpenPartialHomeomorph (mem_univ y) (univ_mem : Set.univ ∈ 𝓝 y)
        (fun u _ v _ => hrev u v) }
  refine ⟨F, fun _ => rfl, SmoothRiemannianMetric.ext_inner ?_⟩
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner]
  exact inner_mfderiv_of_local_riemannianEDistOf_eq h g f.toOpenPartialHomeomorph
    (mem_univ x) (univ_mem : Set.univ ∈ 𝓝 x) (fun u _ z _ => hd u z) v w
-- End of smooth_isometry_of_riemannian_distances

/-- When global comparison diffeomorphisms give two compact zeroth-order
metric limits, a smooth Riemannian isometry identifies them and takes every
fixed mark with convergent images to its limiting mark. -/
theorem smooth_isometry_of_uniform_metric_pullbacks [CompactSpace X] [CompactSpace M]
    (h hRef : SmoothRiemannianMetric (𝓡 n) X) (g gRef : SmoothRiemannianMetric (𝓡 n) M)
    (G : ℕ → SmoothRiemannianMetric (𝓡 n) M) (Φ : ℕ → X ≃ₘ⟮𝓡 n, 𝓡 n⟯ M)
    (hg : MetricCPConvergenceOn Set.univ 0 G g gRef)
    (hh : MetricCPConvergenceOn Set.univ 0
      (fun i => Diffeomorph.pullbackMetricCross (G i) (Φ i)) h hRef) :
    ∃ F : X ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, Diffeomorph.pullbackMetricCross g F = h ∧
      ∀ x y, Tendsto (fun i => Φ i x) atTop (𝓝 y) → F x = y := by
  obtain ⟨f, hf, hmarks⟩ := isometry_of_uniform_metric_pullbacks h hRef g gRef G Φ hg hh
  obtain ⟨F, hF, hmetric⟩ := smooth_isometry_of_riemannian_distances h g f hf
  exact ⟨F, hmetric, fun x y hy => (hF x).trans (hmarks x y hy)⟩
-- End of smooth_isometry_of_uniform_metric_pullbacks

end RicciFlow.CompactComparisonLimits

end

end
