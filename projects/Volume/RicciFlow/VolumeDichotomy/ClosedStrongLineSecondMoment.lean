/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAdmissibleDefect
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.Bamler.Structure.StrongSplittingSecondMoment

/-! # Normalization of the actual strong splitting coordinates

The pinned second-moment identity is applied throughout one fixed closed
time band of the original rows with a single coordinate choice.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure
open RicciFlow.Geometry RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On each fixed band, the actual second moments of the prescribed source
coordinates converge uniformly in time to the centered Gaussian value.
This fixes the additive constants of the coordinates on the same rows
as the vanishing Hessian and Gram estimates. -/
theorem closedStrongLine_second_moment_uniform_on_fixed_band
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let ν (n : ℕ) (t : ℝ) := conjugateKernelMeasure (g n) (K n) h (p n) t
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    TendstoUniformlyOn (fun n t => ∫ x, y n 0 t x ^ 2 ∂ν n t) (fun t => 2 * (h - t))
      atTop (Icc (splittingStart h ε 1) (splittingEnd h ε 1)) := by
  intro K ν hy
  let D := closedStrongLineAdmissibleDefect δ
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  filter_upwards [hy, hD.eventually (Iio_mem_nhds (half_pos hε.1)),
    hD.eventually (Iio_mem_nhds (show (0 : ℝ) < η / 4 by positivity))] with n hn hd hsmall t ht
  let J := closedPoleSlab n h hh
  let a := -((n : ℝ) + 1)
  have ha : a < h := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J := { base.metric := g n }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn ha (hg n)
  have hleft : a ∈ J.carrier := left_mem_Icc.mpr ha.le
  have hright : h ∈ J.carrier := right_mem_Icc.mpr ha.le
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
    (hg n).locallySmooth a hleft h hright ha.le
  have hwindow := closedStrongLineAdmissibleDefect_window hh δ n
  have hpos := closedStrongLineAdmissibleDefect_pos δ n
  change D n < ε / 2 at hd
  change D n < η / 4 at hsmall
  have hlt : D n < 1 := lt_trans hd (by linarith only [hε.2])
  have hord := splitting_time_order (T := h) hpos hlt zero_lt_one
  have hstart := (hwindow (left_mem_Icc.mpr hord.1.le)).1
  have hflow : Ioo (splittingStart h (D n) 1) h ⊆ J.regular := Ioo_subset_Ioo hstart le_rfl
  have hm := hn.second_moment_error_le_on_epsilon_band (S := S) hS hK
    ((hg n).locallySmooth a hleft h hright ha.le) hstart le_rfl hflow hwindow hpos hε hd.le
    zero_lt_one ht 0
  rw [Real.dist_eq, abs_sub_comm]
  exact hm.trans_lt (by simpa only [one_pow, mul_one] using (show 4 * D n < η by linarith))

end RicciFlow.VolumeDichotomy
