/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCostWindows

/-! # Overlapping-window control of the original stopping numerator

Actual caloricity and the common regularized charge bound a whole original
physical window by two overlapping windows, including touching faces.
No differentiability of the zero-Jacobian norm is asserted.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original raw stopping cost is bounded by the sum over two covering,
overlapping physical windows. The two windows must each be nondegenerate. -/
theorem IsSolutionOn.stopping_cost_le_overlapping_windows
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc (-4 : ℝ) (-1 / 2) → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc (-4 : ℝ) (-1 / 2)) t)
    {K : KernelFunction M} {a b s v w d T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsv : s ≤ v) (hvw : v ≤ w) (hwd : w ≤ d)
    (hsw : s < w) (hvd : v < d)
    (hdT : d < T) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (p : M) :
    twoCoordinateStoppingCost S.base.metric K y T p s d ≤
      twoCoordinateStoppingCost S.base.metric K y T p s w +
      twoCoordinateStoppingCost S.base.metric K y T p v d := by
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let cost := twoCoordinateStoppingCost g K y T p s d
  let left := twoCoordinateStoppingCost g K y T p s w
  let right := twoCoordinateStoppingCost g K y T p v d
  let R1 := ∫ t in s..w, ∫ x, |metricScalarAt (g t) x| ∂ν t
  let R2 := ∫ t in v..d, ∫ x, |metricScalarAt (g t) x| ∂ν t
  have hsd : s < d := hsw.trans_le hwd
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have haT := has.trans_lt (hsd.trans hdT)
  have hleft : Icc s w ⊆ Icc (-4 : ℝ) (-1 / 2) :=
    (Icc_subset_Icc le_rfl hwd).trans hsub
  have hright : Icc v d ⊆ Icc (-4 : ℝ) (-1 / 2) :=
    (Icc_subset_Icc hsv le_rfl).trans hsub
  have happrox (β : ℝ) (hβ : 0 < β) :
      cost ≤ left + right + β * (R1 + R2 + 6) := by
    let Q := twoCoordinateSlicingCharge g y β
    let F := fun t => ∫ x, Q t x ∂ν t
    have hQ := hS.twoCoordinateSlicingCharge_continuousOn y hJ hy hβ
    have hFc : ContinuousOn F (Icc s d) :=
      hK.continuousOn_conjugate_moving_integral hg haT hTb p htime Q
        (hQ.mono (prod_mono hsub Subset.rfl))
    have hi (x z : ℝ) (hx : s ≤ x) (hz : z ≤ d) (hxz : x ≤ z) :
        IntervalIntegrable F volume x z :=
      (hFc.mono (Icc_subset_Icc hx hz)).intervalIntegrable_of_Icc (μ := volume) hxz
    have h0 : 0 ≤ ∫ t in v..w, F t :=
      intervalIntegral.integral_nonneg hvw (fun t ht => integral_nonneg
        (fun x => twoCoordinateSlicingCharge_nonneg hS y hJ hy hheat hβ t
          (hsub ⟨hsv.trans ht.1, ht.2.trans hwd⟩) x))
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi s v le_rfl (hvw.trans hwd) hsv) (hi v d hsv le_rfl hvd.le)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi s v le_rfl (hvw.trans hwd) hsv) (hi v w hsv hwd hvw)
    have hcover : (∫ t in s..d, F t) ≤
        (∫ t in s..w, F t) + ∫ t in v..d, F t := by
      linarith only [h0, h1, h2]
    have hlo := hS.stopping_cost_le_slicing_charge_add_two_mul y hJ hy hK hg
      has hsd hdT hTb hband hsub hβ p
    have hl := hS.slicing_charge_le_stopping_cost_add_regularization_error y hJ hy
      hK hg has hsw (hwd.trans_lt hdT) hTb hband hleft hβ p
    have hr := hS.slicing_charge_le_stopping_cost_add_regularization_error y hJ hy
      hK hg (has.trans hsv) hvd hdT hTb hband hright hβ p
    change cost ≤ (∫ t in s..d, F t) + 2 * β at hlo
    change (∫ t in s..w, F t) ≤ left + β * (R1 + 2) at hl
    change (∫ t in v..d, F t) ≤ right + β * (R2 + 2) at hr
    nlinarith only [hlo, hcover, hl, hr]
  have hc : Continuous (fun β : ℝ => left + right + β * (R1 + R2 + 6)) := by
    fun_prop
  have ht := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hh := ge_of_tendsto ht (Filter.mem_of_superset self_mem_nhdsWithin
    (fun β hβ => happrox β hβ))
  simpa only [zero_mul, add_zero] using hh
end DifferentialGeometry.PDE.RicciFlow
