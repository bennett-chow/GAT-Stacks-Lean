/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Pairwise
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

/-! # Smooth compact convergence for errors measured relative to the varying stage -/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A perturbation tending to zero in every stage's own covariant metric norms
has the same smooth limit on compact subsets. Both changes of connection are explicit. -/
theorem MetricCInfConvergenceOnCompacts.of_stage_relative
    {A B : ℕ → SmoothRiemannianMetric I M} {g : SmoothRiemannianMetric I M}
    (hB : MetricCInfConvergenceOnCompacts B g g)
    (hAB : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ x ∈ K, ∀ j ≤ p, metricDerivNorm j (A n) (B n) (B n) x ≤ δ) :
    MetricCInfConvergenceOnCompacts A g g := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  intro K hK p ε hε
  obtain ⟨L,hL,hKL,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨δ,hδ,hδ₁,hdim,hbud⟩ := exists_metric_reference_change_delta (E := E) p (half_pos hε)
  obtain ⟨η,hη,hη₁,hdim',hbud'⟩ := exists_metric_reference_change_delta (E := E) p hδ
  obtain ⟨N,hN⟩ := hB L hL p η hη
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N,hAB L hL p δ hδ] with n hn ha
  have hsmall (x : M) (hx : x ∈ interior L) (j : ℕ) (hj : j ≤ p) :
      metricDerivNorm j (B n) g g x ≤ η :=
    (derivNorm_le_sup hL hj (B n) g g (interior_subset hx)).trans (hN n hn).le
  have hback (x : M) (hx : x ∈ interior L) (j : ℕ) (hj : j ≤ p) :
      metricDerivNorm j g (B n) (B n) x ≤ δ :=
    metric_deriv_norm_reference_change_le isOpen_interior g (B n) g p hη.le hη₁.le hdim' hbud'
      (fun y _ a _ => (metricDerivNorm_self a g g y).le.trans hη.le) hsmall x hx j hj
  refine (metricDerivNormSupOn_le_of_forall K p
    (A n) g g (ε/2) (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  intro j hj x hx
  exact metric_deriv_norm_reference_change_le isOpen_interior (A n) g (B n) p
    hδ.le hδ₁.le hdim hbud (fun y hy => ha y (interior_subset hy)) hback x (hKL hx) j hj

end DifferentialGeometry.CheegerGromovCompactness
