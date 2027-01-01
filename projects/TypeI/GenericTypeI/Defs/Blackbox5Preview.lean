module

public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.CurvatureMax
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Curvature
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# Black Box 5 (Bamler, Corollary 1.2): verbatim statement and a flat-torus witness

This file formalizes the statement of

* R. Bamler, *Long-time behavior of 3-dimensional Ricci flow: Introduction*,
  Geom. Topol. 22 (2018) 757--774, Corollary 1.2 (p. 760);
  arXiv:1411.6658v2, `Cor:nonsingflow`.

The source text (standing assumption at line 189, corollary at lines 229--233) is:

> only assume that the initial manifold is closed and orientable.
>
> Let `(M, (g_t)_{t ∈ [0, ∞)})` be a non-singular, long-time existent Ricci flow on a
> closed 3-manifold `M`. Then there is a constant `C < ∞` such that `|Rm_t| < C / (t + 1)`
> for all `t ≥ 0`.

We model "closed orientable 3-manifold" by `[CompactSpace M]`, `[T2Space M]`, the
manifold structure on the Euclidean model `ThreeSpace`, and a `TangentOrientationSection M`
(DG's orientation structure for three-manifolds).  "Long-time existent, non-singular" is
the condition `maximalTime g0 = ⊤`: the maximal unnormalized Ricci flow starting at `g0`
exists for every positive time.  The norm `|Rm|` is `curvatureNormAt`, the full `(0,4)`
tensor norm (see `DGExt/Geometry/Flow/RicciFlow/Extension/Maximal/CurvatureMax.lean`).

The non-vacuity witness is the flat three-torus `Tor Λ` with the flat quotient metric
`torMetric Λ` and the static Ricci flow.  The torus is compact, orientable (the smooth
orientation `torSmoothOrientation` of DG), the flat metric has zero Riemann curvature, so
the flow is immortal and the requested curvature bound holds with `C = 1`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open _root_.Bundle Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.FlatTorus
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

namespace GenericTypeI

/-- Bamler, *Long-time behavior of 3-dimensional Ricci flow: Introduction*,
Geom. Topol. 22 (2018), Corollary 1.2 (p. 760), arXiv:1411.6658v2 `Cor:nonsingflow`.

`M` is a closed orientable three-manifold, `g0` a smooth Riemannian metric on it, and
`maximalTime g0 = ⊤` says that the maximal Ricci flow starting at `g0` is immortal and
non-singular.  The conclusion is the pointwise full-Riemann-tensor estimate
`|Rm_t| < C / (t+1)` for all `t ≥ 0`. -/
def BamLongCor12Statement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold ThreeModel M]
    (g0 : SmoothRiemannianMetric ThreeModel M),
    Nonempty (TangentOrientationSection M) →
    maximalTime (I := ThreeModel) (M := M) g0 = ⊤ →
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      curvatureNormAt (I := ThreeModel) (M := M) g0 t x < C / (t + 1)

namespace BamLongFlatTorus

/-- The lattice of periods `(1,1,1)`. -/
def periods : LatticePeriods where
  L := fun _ => 1
  pos := by intro i; norm_num

/-- The flat three-torus used as the non-vacuity witness. -/
abbrev FlatTorus3 : Type := Tor periods

/-- Its flat quotient metric. -/
abbrev flatTorusMetric : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) FlatTorus3 :=
  torMetric periods

/-- The canonical smooth orientation of the flat torus, hence its orientability as a
`TangentOrientationSection`. -/
theorem flatTorus_orientation : Nonempty (TangentOrientationSection FlatTorus3) :=
  ⟨TangentOrientationSection.ofManifoldOrientation
    (DifferentialGeometry.Geometry.Collapse.torOrientation periods)⟩

/-- The flat torus metric has zero Ricci tensor.  Proof: `torPi` is a local diffeomorphism
from Euclidean space whose local pullback is the Euclidean metric; Ricci curvature is
natural under local pullback. -/
theorem flatTorus_ricci_zero (x : FlatTorus3)
    (v w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x) :
    ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric x v w = 0 := by
  obtain ⟨y, rfl⟩ := torPi_surjective periods x
  let hf := torPi_isLocalDiffeomorph periods
  let D := hf.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) y
  have hD (V : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (torPi periods y)) :
      mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (torPi periods) y (D.symm V) = V := by
    rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0) y]
    exact D.apply_symm_apply V
  have h := ricciTensor_localPull (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g := flatTorusMetric)
    (Phi := torPi periods) hf y (D.symm v) (D.symm w)
  rw [torMetric_localPull] at h
  rw [hD, hD] at h
  rw [← h]
  exact DifferentialGeometry.Geometry.euclideanMetric_ricciTensor y (D.symm v) (D.symm w)

/-- The full Riemann curvature tensor of the flat torus vanishes.  This is the local-pullback
argument again, now for `metricRm04At`, using that the Euclidean metric is flat. -/
theorem flatTorus_metricRm04At_eq_zero (x : FlatTorus3) :
    metricRm04At (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric x = 0 := by
  obtain ⟨y, rfl⟩ := torPi_surjective periods x
  let hf := torPi_isLocalDiffeomorph periods
  let D := hf.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) y
  have hD (V : Fin 4 → TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (torPi periods y)) :
      (fun i => mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (torPi periods) y (D.symm (V i))) = V := by
    funext i
    rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0) y]
    exact D.apply_symm_apply (V i)
  ext V
  have h := DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (g := flatTorusMetric) (f := torPi periods) hf y (fun i => D.symm (V i))
  rw [torMetric_localPull, DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero,
    hD] at h
  exact h.symm


/-- The static Ricci flow on the flat torus, defined up to any positive terminal time `T`. -/
noncomputable def staticFlowTo (T : ℝ) (hT : 0 < T) : FlowTo flatTorusMetric T where
  time_pos := hT
  S := SolutionOn.const flatTorusMetric
    (RealTimeInterval.closedOpen 0 T hT)
  isSolution := isSolutionOn_const_of_ricciTensor_eq_zero flatTorusMetric
    flatTorus_ricci_zero (RealTimeInterval.closedOpen 0 T hT)
  start := rfl
  joint := by
    intro x0 i j
    have h := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric x0 i j
    change ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun p : ℝ × FlatTorus3 =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix flatTorusMetric x0 p.2 i j)
      (Set.Ico 0 T ×ˢ
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x0).baseSet)
    exact h.comp contMDiffOn_snd (fun _ hp => hp.2)
  pde := by
    intro t ht x v w
    have hzero : ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        flatTorusMetric x v w = 0 := flatTorus_ricci_zero x v w
    have hderiv : HasDerivWithinAt
        (fun s : ℝ => (flatTorusMetric.inner x v w)) 0 (Set.Ici 0) t :=
      hasDerivWithinAt_const t (Set.Ici 0) (flatTorusMetric.inner x v w)
    change HasDerivWithinAt
      (fun s : ℝ => (flatTorusMetric.inner x v w))
      (-2 * ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric x v w)
      (Set.Ici 0) t
    rw [hzero, mul_zero]
    exact hderiv

/-- The flat torus is immortal: the maximal Ricci flow exists for all positive times. -/
theorem flatTorus_maximalTime :
    maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric = ⊤ := by
  rw [maximalTime, sSup_eq_top]
  intro b hb
  have hbne : b ≠ ⊤ := ne_top_of_lt hb
  let T : ℝ := b.toReal + 1
  have hT : 0 < T := by dsimp only [T]; linarith [ENNReal.toReal_nonneg (a := b)]
  have hmem : ENNReal.ofReal T ∈
      ENNReal.ofReal '' maximalTimeEnds (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := FlatTorus3) flatTorusMetric :=
    Set.mem_image_of_mem ENNReal.ofReal ⟨staticFlowTo T hT⟩
  refine ⟨ENNReal.ofReal T, hmem, ?_⟩
  rw [← ENNReal.ofReal_toReal hbne]
  refine (ENNReal.ofReal_lt_ofReal_iff
    (by dsimp only [T]; linarith [ENNReal.toReal_nonneg (a := b)])).mpr ?_
  dsimp only [T]
  linarith

/-- The full curvature norm of the static flat torus flow vanishes. -/
theorem flatTorus_curvatureNormAt_eq_zero (t : ℝ) (ht : 0 ≤ t) (x : FlatTorus3) :
    curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric t x = 0 := by
  have hlt : ENNReal.ofReal t <
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric := by
    rw [flatTorus_maximalTime]
    exact ENNReal.ofReal_lt_top
  have hmetric : maximalFlowMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      flatTorusMetric t = flatTorusMetric := by
    have h := maximalFlowMetric_eq_flow flatTorusMetric
      (staticFlowTo (t + 1) (by linarith)) ht (by linarith)
    simpa only [staticFlowTo, SolutionOn.family_metric, SolutionOn.const_metric] using h
  unfold curvatureNormAt
  rw [hmetric, metricRm04_apply, flatTorus_metricRm04At_eq_zero]
  have hzero : Tensor0SBundle.normSq0S (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      flatTorusMetric x 4 (0 : Tensor0SBundle.Tensor0SSpace 4 _ x) = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  rw [hzero]
  simp

/-- The requested Bamler bound holds for the flat torus with `C = 1`. -/
theorem flatTorus_curvature_bound :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : FlatTorus3,
      curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric t x <
        C / (t + 1) := by
  refine ⟨1, fun t ht x => ?_⟩
  rw [flatTorus_curvatureNormAt_eq_zero t ht x]
  exact div_pos one_pos (by linarith)

/-- Non-vacuity of `BamLongCor12Statement`: the flat three-torus is a closed orientable
three-manifold, its flat metric is immortal and satisfies the full-curvature bound. -/
theorem bamlong_nonvacuity_flatTorus :
    Nonempty FlatTorus3 ∧
      Nonempty (TangentOrientationSection FlatTorus3) ∧
      maximalTime (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric = ⊤ ∧
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : FlatTorus3,
        curvatureNormAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) flatTorusMetric t x <
          C / (t + 1) :=
  ⟨⟨torPi periods 0⟩, flatTorus_orientation, flatTorus_maximalTime,
    flatTorus_curvature_bound⟩

end BamLongFlatTorus

end GenericTypeI
