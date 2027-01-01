import IndexTheory.Index.PositiveMetricCoframe
import IndexTheory.Index.MetricComplexCotangent
import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import Mathlib.Tactic.Linter

/-!
# S00a: positive smooth local coframes for a manifold orientation

* `exists_local_positive_coframe`: for a `ManifoldOrientation I M n` (any degree certificate `n`),
  every point has a smooth local metric coframe whose transported model basis is positively
  oriented. (The degree is substituted, after which `PositiveMetricCoframe` applies to the
  associated smooth orientation.)
* `metricVolumeFormAt_coframe_eq_one`: such a coframe has metric volume `1`.
* `det_transitionIsometry_eq_one`: the transition between two coframes of a coframe cover that
  have the same orientation at a point has determinant one there.
-/

noncomputable section

namespace IndexTheory.Index.S00aCoframes

open Set
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open IndexTheory.Index.MetricComplexCotangent
open scoped Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Positive smooth local metric coframes for a manifold orientation. -/
theorem exists_local_positive_coframe {n : ℕ} (hn : 0 < n) (b : OrthonormalBasis (Fin n) ℝ E)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (a : M) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      (∀ u : E, ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U) ∧
      ∀ y ∈ U, (metricCoframeBasis b.toBasis g (q y)).orientation = o.orientation y := by
  have hdim := o.dimension_eq
  subst hdim
  exact exists_local_positive_metricCoframe b hn g (smoothOrientationOfManifoldOrientation I o) a

/-- A positively oriented metric coframe has metric volume one. -/
theorem metricVolumeFormAt_coframe_eq_one {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) {y : M}
    (q : MetricTangentCoframe g y)
    (h : (metricCoframeBasis b.toBasis g q).orientation = o.orientation y) :
    metricVolumeFormAt g o y (metricCoframeBasis b.toBasis g q) = 1 :=
  metricVolumeFormAt_apply_basis g o y _ (metricCoframeBasis_inner b g q) h

end General

section Four

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*}

/-- Coframe transitions compose. -/
theorem transitionIsometry_mul (Q : MetricCoframeCover g ι) (a b c : ι) (y : M) :
    Q.transitionIsometry b c y * Q.transitionIsometry a b y = Q.transitionIsometry a c y :=
  LinearIsometryEquiv.ext fun v => congrArg (fun f : R4 →L[ℝ] R4 => f v)
    (Q.realTransition_comp a b c y)

/-- Two coframes with the same orientation at a point have a transition of determinant one. -/
theorem det_transitionIsometry_eq_one (Q : MetricCoframeCover g ι) (a b : ι) (y : M)
    (h : (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g
        (Q.coframe a y)).orientation =
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g
        (Q.coframe b y)).orientation) :
    LinearMap.det (Q.transitionIsometry a b y).toLinearMap = 1 := by
  set bf := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set T := Q.transitionIsometry a b y
  have hbasis : metricCoframeBasis bf g (Q.coframe a y) =
      (bf.map T.toLinearEquiv).map
        ((Q.coframe b y).toContinuousLinearEquiv g).symm.toLinearEquiv := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    have hT : T (bf i) = ((Q.coframe b y).toContinuousLinearEquiv g)
        (((Q.coframe a y).toContinuousLinearEquiv g).symm (bf i)) := rfl
    simp only [metricCoframeBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_toLinearEquiv, hT, ContinuousLinearEquiv.symm_apply_apply]
  rw [hbasis, metricCoframeBasis] at h
  simp only [Module.Basis.orientation_map] at h
  have h3 := (Orientation.map (Fin 4) _).injective h
  have hpos := (Orientation.map_eq_iff_det_pos bf.orientation T.toLinearEquiv
    (by simp)).1 h3
  rcases linearIsometryEquiv_det_eq_one_or_neg_one T with h1 | h1
  · exact h1
  · exfalso
    change 0 < LinearMap.det T.toLinearMap at hpos
    rw [h1] at hpos
    norm_num at hpos

end Four

end IndexTheory.Index.S00aCoframes

#lint- only unusedArguments simpNF checkType synTaut
