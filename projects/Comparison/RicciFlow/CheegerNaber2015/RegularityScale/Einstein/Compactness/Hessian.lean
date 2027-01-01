/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.MetricHessian
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ChartLimit

/-! # Strong second-jet convergence of original Einstein metrics in genuine harmonic charts -/

noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Tensor.Coordinates

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)} {c : ℕ → ℝ}
    {h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)}
    {G : C(coordinateBall n r, MetricCoefficients n)} {σ : ℕ → ℕ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

/-- An Einstein chart limit upgrades on each component to strong second-derivative
convergence on compact subsets of a common positive-radius neighborhood of the center. -/
theorem IsHolderChartLimit.einstein_hessian_convergence (H : IsHolderChartLimit h σ G)
    (hr : r ≤ 1) (hE : ∀ s, HasEinsteinConstantOn (g s) (φ s '' U) (c s))
    {N : ℝ} (hc : ∀ s, |c s| ≤ N) (i j : Idx) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ K : Set E, IsCompact K → K ⊆ ball 0 t →
      TendstoUniformlyOn (fun s => fderiv ℝ (fderiv ℝ ((h (σ s)).chart.covariant i j)))
        (fderiv ℝ (fderiv ℝ (limitEntry G i j))) atTop K := by
  obtain ⟨t, ht, htr, C, hC⟩ := exists_einstein_covariant_hessian_bounds hr h hE hc
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) i j
  have hin : ball (0 : E) t ⊆ U := ball_subset_ball htr.le
  refine ⟨t, ht, htr, ?_⟩
  apply (contDiffOn_and_fderiv_convergence_of_interior_holder
    (f := fun s => fderiv ℝ ((h (σ s)).chart.covariant i j)) (g := fderiv ℝ (limitEntry G i j))
    (by norm_num : (0 : ℝ≥0) < 1 / 2) ?_ ?_ ?_).2
  · intro s x hx
    have hh := (contDiffOn_parameterScalar ((h (σ s)).chart.contMDiff_metricEntry i j)).contDiffAt
      (isOpen_ball.mem_nhds (hin hx))
    exact (hh.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  · intro K _ hK
    exact ⟨C, fun s => ((hC (σ s)).2).mono (hK.trans ball_subset_closedBall)⟩
  · intro K hK hKt
    exact H.fderiv_uniform K hK (hKt.trans hin) i j

/-- Second-order metric jets converge at the chosen basepoint on the original subsequence. -/
theorem IsHolderChartLimit.tendsto_einstein_hessian_center (H : IsHolderChartLimit h σ G)
    (hr : r ≤ 1) (hE : ∀ s, HasEinsteinConstantOn (g s) (φ s '' U) (c s))
    {N : ℝ} (hc : ∀ s, |c s| ≤ N) (i j : Idx) :
    Tendsto (fun s => fderiv ℝ (fderiv ℝ ((h (σ s)).chart.covariant i j)) (0 : E))
      atTop (𝓝 (fderiv ℝ (fderiv ℝ (limitEntry G i j)) (0 : E))) := by
  obtain ⟨t, ht, _, hconv⟩ := H.einstein_hessian_convergence hr hE hc i j
  exact (hconv {0} isCompact_singleton (singleton_subset_iff.mpr (mem_ball_self ht))).tendsto_at
    (mem_singleton 0)

end DifferentialGeometry.HarmonicRadius
