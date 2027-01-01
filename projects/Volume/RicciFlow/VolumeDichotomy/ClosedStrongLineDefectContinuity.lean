/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.VolumeDichotomy.ClosedStrongLineHessianEnergy

/-! # Continuity of the original two splitting defects on fixed interior bands -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On each fixed band and all sufficiently late closed rows, both unweighted
pointwise defects are continuous. The signed coordinate and its integration
kernel are exactly those of the strong splitting map on that row. -/
theorem closedStrongLine_eventually_continuous_defects
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let B := Icc (splittingStart h ε 1) (splittingEnd h ε 1) ×ˢ (univ : Set N)
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ᶠ n in atTop, ContinuousOn (fun z : ℝ × N => |normGradSqFun (g n z.1) (y n 0 z.1) z.2 - 1|) B ∧
      ContinuousOn (fun z : ℝ × N =>
        normSq0S (g n z.1) z.2 2 (hessTensorAt (g n z.1) (y n 0 z.1) z.2)) B := by
  intro K B hy
  let D := closedStrongLineAdmissibleDefect δ
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  filter_upwards [hy, hD.eventually (Iio_mem_nhds hε.1)] with n hn hnε
  let J := closedPoleSlab n h hh
  let a := -((n : ℝ) + 1)
  have ha : a < h := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J := { base.metric := g n }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn ha (hg n)
  have hsmooth := (hg n).locallySmooth a (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le
  let b := splittingStart h ε 1
  let c := splittingEnd h ε 1
  have hin : Icc b c ⊆ Icc (splittingStart h (D n) 1) (splittingEnd h (D n) 1) :=
    Icc_subset_Icc (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (closedStrongLineAdmissibleDefect_pos δ n) hnε.le) (sq_nonneg _)) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hnε.le (sq_nonneg _)) _)
  have hj := hin.trans (closedStrongLineAdmissibleDefect_window hh δ n)
  have hm := hsmooth.contMDiffOn.mono (prod_mono hj subset_rfl)
  have hf := (hn.smooth 0).mono (prod_mono hin subset_rfl)
  have H := (contMDiffOn_gradient_energy_of_joint_metric_within_normed (g n) hm hf).continuousOn
  exact ⟨(H.sub continuousOn_const).abs, hessTensorAt_normSq_family_continuousOn (g n)
    (uniqueDiffOn_Icc (splitting_time_order (T := h) hε.1 hε.2 zero_lt_one).1) hm
    (hS.smoothMetric.metricTensor_cont.mono hj) (y n 0) hf⟩

end RicciFlow.VolumeDichotomy
