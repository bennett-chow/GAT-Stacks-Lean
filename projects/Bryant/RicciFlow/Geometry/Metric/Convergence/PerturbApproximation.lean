/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.ApproximationPullback
import DifferentialGeometry.Topology.SigmaCompactOpen
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison

/-! # Stability of a partial smooth metric comparison under a change of source metric -/
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X Y : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]

/-- A sufficiently accurate finite-order comparison remains a comparison on an interior
set after perturbing its source metric. The tolerance depends only on the finite order,
the model dimension, and the requested error. -/
theorem exists_delta_mapMetricApproximationOn_change_source (p : ℕ) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (A : Set X) (Φ : PartialDiffeomorph I I X Y ∞)
      (g G : SmoothRiemannianMetric I X) (h : SmoothRiemannianMetric I Y),
      MapMetricApproximationOn A δ p Φ g h → ∀ (V : TopologicalSpace.Opens X),
      (V : Set X) ⊆ A → (V : Set X) ⊆ Φ.source →
      (∀ x ∈ V, ∀ j ≤ p, metricDerivNorm j G g g x ≤ δ) →
      ∀ K ⊆ (V : Set X), Nonempty (MapMetricApproximationOn K ε p Φ G h) := by
  obtain ⟨δ,hδ,hδ₁,hdim,hbudget⟩ := exists_metric_reference_change_delta (E := E) p hε.1
  refine ⟨δ,⟨hδ,hδ₁⟩,?_⟩
  intro A Φ g G h D V hV hsrc hG K hK
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let P := PartialDiffeomorph.pullbackMetricOn Φ V hsrc h
  have he : metricTensorField P = restrictOpen0S (I := I) 2 (V := V) D.pullback := by
    ext x v
    exact (PartialDiffeomorph.pullbackMetricOn_inner Φ V hsrc h x (v 0) (v 1)).trans
      (D.pullback_apply (x : X) (hV x.2) v).symm
  have hsmall (j : ℕ) (hj : j ≤ p) (z : V) :
      metricDerivNorm j P (G.restrictOpen V) (G.restrictOpen V) z ≤ ε := by
    apply metric_deriv_norm_reference_change_le isOpen_univ _ _ (g.restrictOpen V) p
      hδ.le hδ₁.le hdim hbudget _ _ z (mem_univ z) j hj
    · exact fun x _ j hj => D.metricDerivNorm_pullbackMetricOn V hV hsrc j hj x
    · intro x _ j hj
      rw [metricDerivNorm_restrictOpen]
      exact hG x x.2 j hj
  refine ⟨{
    eps_pos := hε.1
    eps_lt_one := hε.2
    smoothOn := D.smoothOn.mono (hK.trans hV)
    pullback := D.pullback
    pullback_apply := fun x hx v => D.pullback_apply x (hV (hK hx)) v
    c0_small := ?_
    cov_deriv_small := ?_ }⟩
  · intro x hx
    let z : V := ⟨x,hK hx⟩
    have hh := hsmall 0 (Nat.zero_le p) z
    rw [← metricTensorErrorNorm_eq_metricDerivNorm_zero] at hh
    change metricTensorErrorNorm (metricTensorField P) (G.restrictOpen V) z ≤ ε at hh
    rw [he] at hh
    refine le_trans (le_of_eq ?_) hh
    unfold metricTensorErrorNorm
    exact congrArg Real.sqrt (normSq0S_restrictOpen_apply G V 2 z _).symm
  · intro j hj hle x hx
    let z : V := ⟨x,hK hx⟩
    have hh := hsmall j hle z
    rw [← tensor02CovDerivNormWith_metricTensorField_eq_metricDerivNorm P _ j hj,
      he,tensor02CovDerivNormWith_restrictOpen0S] at hh
    exact hh

end DifferentialGeometry.CheegerGromovCompactness
