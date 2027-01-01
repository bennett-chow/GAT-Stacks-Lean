/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAdmissibleDefect
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy

/-! # Vanishing Hessian energy on the original splitting sequence

Bamler III v2, `Prop_properties_splitting_map` and
`Thm_limit_from_strong_splitting`. Choose the coordinates on the closed
source rows first. On every fixed interior band their Hessian energies,
weighted by the actual conjugate kernels at the prescribed poles, tend to zero.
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

/-- One sequence of genuine strong coordinates works for every fixed band.
The integration uses the original metrics, pole times and kernels. -/
theorem closedStrongLine_exists_coordinates_hessian_energy_tendsto
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (K n) h (δ n) 1 (p n) 1) →
    ∃ y : ℕ → Fin 1 → ℝ → N → ℝ,
      (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
        (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => ∫ t in (splittingStart h ε 1)..(splittingEnd h ε 1),
        ∫ x, normSq0S (g n t) x 2 (hessTensorAt (g n t) (y n 0 t) x)
          ∂conjugateKernelMeasure (g n) (K n) h (p n) t) atTop (𝓝 0) := by
  classical
  intro K hs
  let D := closedStrongLineAdmissibleDefect δ
  let good (n : ℕ) := IsStronglySplit (g n) (K n) h (D n) 1 (p n) 1
  let y (n : ℕ) : Fin 1 → ℝ → N → ℝ := if hn : good n then hn.choose else 0
  have hy : ∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h (D n) 1 (p n) (y n) := by
    filter_upwards [closedStrongLine_eventually_admissible hh g hg p hδ hs] with n hn
    simpa only [y, dite_eq_left (show good n from hn)] using hn.choose_spec
  refine ⟨y, hy, ?_⟩
  intro ε hε
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  apply squeeze_zero' (Eventually.of_forall fun n =>
    intervalIntegral.integral_nonneg (splitting_time_order hε.1 hε.2 zero_lt_one).1.le
      (fun t _ => integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))) _ (by
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hD).div_const ε)
  filter_upwards [hy, hD.eventually (Iio_mem_nhds (half_pos hε.1))] with n hn hd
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
  have hpos : 0 < D n := closedStrongLineAdmissibleDefect_pos δ n
  have hlt : D n < 1 := lt_trans hd (by linarith [hε.2])
  have hord := splitting_time_order (T := h) hpos hlt zero_lt_one
  have hstart := (hwindow (left_mem_Icc.mpr hord.1.le)).1
  have hend := (hwindow (right_mem_Icc.mpr hord.1.le)).2
  have hflow : Ioo (splittingStart h (D n) 1) (splittingEnd h (D n) 1) ⊆ J.regular :=
    Ioo_subset_Ioo hstart hend
  exact hn.hessian_energy_le_on_epsilon_band (S := S) hS hK
    ((hg n).locallySmooth a hleft h hright ha.le) hstart le_rfl hflow hwindow hpos hε hd.le
    zero_lt_one 0

end RicciFlow.VolumeDichotomy
