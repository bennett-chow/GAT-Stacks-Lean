/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingSemigroup

/-! # Positivity and subwindow monotonicity of the actual stopping numerator

The zero-Jacobian norms need not have classical heat derivatives. The
positive regularized SAME charge and its proved quantitative limit give
physical-window monotonicity without differentiating a critical Jacobian.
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

/-- Actual caloricity makes the raw stopping numerator nonnegative
on every admitted nondegenerate physical window. -/
theorem IsSolutionOn.stopping_cost_nonneg
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc (-4 : ℝ) (-1 / 2) → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc (-4 : ℝ) (-1 / 2)) t)
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d)
    (hdT : d < T) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (p : M) :
    0 ≤ twoCoordinateStoppingCost S.base.metric K y T p s d := by
  have hcost := hS.scalar_stopping_integral_le_stopping_cost y hJ hy hheat hK hg
    has hsd hdT hTb hband hsub p
  have hzero : 0 ≤ ∫ t in s..d, ∫ x, |metricScalarAt (S.base.metric t) x| *
      regularizedOrderedTwoJacobian S.base.metric y 0 t x
        ∂conjugateKernelMeasure S.base.metric K T p t :=
    intervalIntegral.integral_nonneg hsd.le (fun t _ => integral_nonneg
      (fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  exact hzero.trans hcost

/-- The same original raw stopping numerator is monotone under taking
physical subwindows, including windows touching either closed face. -/
theorem IsSolutionOn.stopping_cost_mono_subwindow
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
    (has : a ≤ s) (hsv : s ≤ v) (hvw : v < w) (hwd : w ≤ d)
    (hdT : d < T) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (p : M) :
    twoCoordinateStoppingCost S.base.metric K y T p v w ≤
      twoCoordinateStoppingCost S.base.metric K y T p s d := by
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let cost := twoCoordinateStoppingCost g K y T p s d
  let inner := twoCoordinateStoppingCost g K y T p v w
  let R := ∫ t in s..d, ∫ x, |metricScalarAt (g t) x| ∂ν t
  have hsd : s < d := hsv.trans_lt (hvw.trans_le hwd)
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have haT := has.trans_lt (hsd.trans hdT)
  have hinner : Icc v w ⊆ Icc (-4 : ℝ) (-1 / 2) :=
    (Icc_subset_Icc hsv hwd).trans hsub
  have happrox (β : ℝ) (hβ : 0 < β) : inner ≤ cost + β * (R + 4) := by
    let Q := twoCoordinateSlicingCharge g y β
    let F := fun t => ∫ x, Q t x ∂ν t
    have hQ := hS.twoCoordinateSlicingCharge_continuousOn y hJ hy hβ
    have hFc : ContinuousOn F (Icc s d) :=
      hK.continuousOn_conjugate_moving_integral hg haT hTb p htime Q
        (hQ.mono (prod_mono hsub Subset.rfl))
    have hi (x z : ℝ) (hx : s ≤ x) (hz : z ≤ d) (hxz : x ≤ z) :
        IntervalIntegrable F volume x z :=
      (hFc.mono (Icc_subset_Icc hx hz)).intervalIntegrable_of_Icc (μ := volume) hxz
    have hF0 (t : ℝ) (ht : t ∈ Icc s d) : 0 ≤ F t :=
      integral_nonneg (fun x => twoCoordinateSlicingCharge_nonneg hS y hJ hy hheat
        hβ t (hsub ht) x)
    have h0sv : 0 ≤ ∫ t in s..v, F t := intervalIntegral.integral_nonneg hsv
      (fun t ht => hF0 t ⟨ht.1, ht.2.trans (hvw.le.trans hwd)⟩)
    have h0wd : 0 ≤ ∫ t in w..d, F t := intervalIntegral.integral_nonneg hwd
      (fun t ht => hF0 t ⟨(hsv.trans hvw.le).trans ht.1, ht.2⟩)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi s v le_rfl (hvw.le.trans hwd) hsv) (hi v w hsv hwd hvw.le)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi s w le_rfl hwd (hsv.trans hvw.le))
      (hi w d (hsv.trans hvw.le) le_rfl hwd)
    have hmono : (∫ t in v..w, F t) ≤ ∫ t in s..d, F t := by
      linarith only [h1, h2, h0sv, h0wd]
    have hlo := hS.stopping_cost_le_slicing_charge_add_two_mul y hJ hy hK hg
      (has.trans hsv) hvw (hwd.trans_lt hdT) hTb hband hinner hβ p
    have hhi := hS.slicing_charge_le_stopping_cost_add_regularization_error y hJ hy
      hK hg has hsd hdT hTb hband hsub hβ p
    change inner ≤ (∫ t in v..w, F t) + 2 * β at hlo
    change (∫ t in s..d, F t) ≤ cost + β * (R + 2) at hhi
    nlinarith only [hlo, hmono, hhi]
  have hc : Continuous (fun β : ℝ => cost + β * (R + 4)) := by fun_prop
  have ht := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hh := ge_of_tendsto ht (Filter.mem_of_superset self_mem_nhdsWithin
    (fun β hβ => happrox β hβ))
  simpa only [zero_mul, add_zero] using hh
end DifferentialGeometry.PDE.RicciFlow
