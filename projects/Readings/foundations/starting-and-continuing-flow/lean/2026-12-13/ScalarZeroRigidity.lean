/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarPositivity
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.MetricFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A zero of scalar curvature on a closed connected Ricci flow

A zero at a later regular time forces the Ricci tensor to vanish on the entire
preceding slab, including the initial endpoint. The metric is stationary there.
The time origin need not be an interior regular time. -/

noncomputable section

namespace RicciFlow.ScalarZeroRigidity

open Bundle Set Filter
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSmoothSolutionOn S)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
include hS in
private theorem scalar_time_derivative {r : ℝ} (hr : r ∈ D.regular) (x : M) :
    HasDerivAt (fun s => S.scalar s x)
      (laplacianAt (flowG S) r (S.scalar r) x + 2 * ricciNorm S r x) r :=
  (hS.scalarEvolution (flowG S) (fun _ => rfl) (fun _ => rfl) ⟨r, hr⟩ x).hasDerivAt
    (D.regular_mem_nhds hr)

omit [ConnectedSpace M] [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
include hS in
private theorem scalar_nonnegative {T : ℝ} (hT : 0 < T)
    (hcarrier : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hinit : ∀ x, 0 ≤ S.scalar 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ S.scalar t x := by
  let X : ℝ → (x : M) → TangentSpace I x := fun _ _ => 0
  apply strict_barrier_nonnegative_of_positive_time (I := I) (flowG S) T X S.scalar
    (hS.toIsSolutionOn.scalarCont.mono (prod_mono hcarrier Subset.rfl)) hinit
  · intro t ht _ x
    exact hS.scalarRegularity.scalar_time_within ht hcarrier x
  · intro t ht _ x
    exact hS.scalarRegularity.scalar_space t (hcarrier ht) x
  · intro t ht _ x
    exact hS.scalarRegularity.scalar_grad t (hcarrier ht) x
  · intro t ht hpos x _
    have hd := (scalar_time_derivative S hS (hregular ⟨hpos, ht.2⟩) x).hasDerivWithinAt
      (s := Icc 0 T) |>.derivWithin ((uniqueDiffOn_Icc hT) t ht)
    have hn := normSq0S_nonneg (S.family.metric t) x 2 (S.ricci t x)
    have hineq : 0 ≤ derivWithin (fun r => S.scalar r x) (Icc 0 T) t -
        laplacianAt (flowG S) t (S.scalar t) x := by
      rw [hd, add_sub_cancel_left]
      exact mul_nonneg (by norm_num) hn
    simpa [parabolicOperatorWithDrift, X, heatOperatorWithDrift, heatOperator, driftTerm]
      using hineq

include hS in
private theorem scalar_zero_earlier {T a : ℝ} (ha : a ∈ Ioo 0 T)
    (hregular : Ioc 0 T ⊆ D.regular)
    (hnonnegative : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ S.scalar t x)
    {y : M} (hy : S.scalar T y = 0) (x : M) : S.scalar a x = 0 := by
  let U := S.timeShift a
  have hU := isSolutionOn_timeShift hS.toIsSolutionOn a
  have hlength : 0 < T - a := sub_pos.mpr ha.2
  have htimes (s : ℝ) (hs : s ∈ Icc 0 (T - a)) : s + a ∈ Ioc 0 T :=
    ⟨by linarith [ha.1, hs.1], by linarith [hs.2]⟩
  have hslab : Icc 0 (T - a) ⊆ (D.timeShift a).regular :=
    fun s hs => hregular (htimes s hs)
  have hcar := hslab.trans (D.timeShift a).regular_subset
  have hzero : ∀ s ∈ Icc 0 (T - a), ∀ z, U.scalar s z = 0 := by
    apply scalar_strong_maximum_principle_time_dependent_metric_of_metricFamilySmoothOn
      (flowG U) hlength hU.smoothMetric hslab (fun _ _ => rfl) U.scalar
      (hU.scalarCont.mono (prod_mono hcar Subset.rfl))
    · intro s hs z
      exact hnonnegative _ ⟨(htimes s hs).1.le, (htimes s hs).2⟩ z
    · intro s hs _ z
      exact hU.scalarTime hs hcar z
    · intro s hs _ z
      exact hS.scalarRegularity.scalar_space _ (D.regular_subset (hregular (htimes s hs))) z
    · intro s hs _ z
      exact hS.scalarRegularity.scalar_grad _ (D.regular_subset (hregular (htimes s hs))) z
    · intro s hs _ z
      have hd := (scalar_time_derivative S hS (hregular (htimes s hs)) z).comp s
        ((hasDerivAt_id s).add_const a)
      have hd' : derivWithin (fun r => U.scalar r z) (Icc 0 (T - a)) s =
          laplacianAt (flowG U) s (U.scalar s) z + 2 * ricciNorm U s z := by
        change derivWithin (fun r => S.scalar (r + a) z) (Icc 0 (T - a)) s =
          laplacianAt (flowG S) (s + a) (S.scalar (s + a)) z + 2 * ricciNorm S (s + a) z
        simpa [Function.comp_def] using
          hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlength) s hs)
      rw [hd', add_sub_cancel_left]
      exact mul_nonneg (by norm_num) (normSq0S_nonneg _ _ _ _)
    · simpa [U] using hy
  simpa [U] using hzero 0 ⟨le_rfl, hlength.le⟩ x

include hS in
/-- One terminal zero forces the scalar curvature and the actual Ricci tensor
to vanish on every slice of the closed slab. This includes time zero. -/
theorem scalar_and_ricci_zero_of_terminal_zero {T : ℝ} (hT : 0 < T)
    (hcarrier : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hinit : ∀ x, 0 ≤ S.scalar 0 x) {y : M} (hy : S.scalar T y = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, S.scalar t x = 0 ∧ S.ricci t x = 0 := by
  have hnonnegative := scalar_nonnegative S hS hT hcarrier hregular hinit
  have hscalar (x : M) : EqOn (fun t => S.scalar t x) (fun _ => 0) (Ioo 0 T) :=
    fun _ ht => scalar_zero_earlier S hS ht hregular hnonnegative hy x
  have hdense : Icc 0 T ⊆ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]
  have hricci (r : ℝ) (hr : r ∈ Ioo 0 T) (x : M) : S.ricci r x = 0 := by
    have htime : (fun s => S.scalar s x) =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
      (hscalar x).eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2)
    have hs : HasDerivAt (fun s => S.scalar s x) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq htime
    have hd := (scalar_time_derivative S hS (hregular ⟨hr.1, hr.2.le⟩) x).unique hs
    have hslice : S.scalar r = fun _ => 0 := funext fun z => hscalar z hr
    rw [hslice, laplacianAt, laplacian_const, zero_add] at hd
    apply (normSq0S_eq_zero_iff _ _ _ _).mp
    change ricciNorm S r x = 0
    linarith
  intro t ht x
  constructor
  · apply (hscalar x).of_subset_closure _ continuousOn_const Ioo_subset_Icc_self hdense ht
    exact fun r hr => (hS.toIsSolutionOn.scalarTime hr hcarrier x).continuousWithinAt
  · ext v
    let f := fun r => S.ricciAt r x (vec2 (v 0) (v 1))
    have he : EqOn f (fun _ => 0) (Ioo 0 T) := by
      intro r hr
      change S.ricci r x (vec2 (v 0) (v 1)) = 0
      rw [hricci r hr x]
      rfl
    have h := he.of_subset_closure
      ((hS.toIsSolutionOn.continuousOn_ricciAt x (v 0) (v 1)).mono hcarrier)
      continuousOn_const Ioo_subset_Icc_self hdense ht
    have hv : vec2 (v 0) (v 1) = v := by funext i; fin_cases i <;> rfl
    change S.ricciAt t x v = 0
    simpa only [f, hv] using h
-- End of scalar_and_ricci_zero_of_terminal_zero

include hS in
/-- Nonnegative scalar curvature and one nonzero initial Ricci tensor give
strict scalar positivity at every point of the later slice. -/
theorem scalar_positive_of_initial_ricci_ne_zero {T : ℝ} (hT : 0 < T)
    (hcarrier : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hinit : ∀ x, 0 ≤ S.scalar 0 x) {x : M} (hRic : S.ricci 0 x ≠ 0) (y : M) :
    0 < S.scalar T y := by
  have hnn := scalar_nonnegative S hS hT hcarrier hregular hinit T ⟨hT.le, le_rfl⟩ y
  apply lt_of_le_of_ne hnn
  intro h
  exact hRic ((scalar_and_ricci_zero_of_terminal_zero S hS hT hcarrier hregular hinit h.symm
    0 ⟨le_rfl, hT.le⟩ x).2)
-- End of scalar_positive_of_initial_ricci_ne_zero

include hS in
/-- The zero branch is stationary on the complete past slab. -/
theorem metric_stationary_of_terminal_scalar_zero {T : ℝ} (hT : 0 < T)
    (hcarrier : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hinit : ∀ x, 0 ≤ S.scalar 0 x) {y : M} (hy : S.scalar T y = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) (V W : TangentSpace I x) :
    (S.base.metric t).inner x V W = (S.base.metric 0).inner x V W := by
  rcases ht.1.eq_or_lt with h | htpos
  · rw [← h]
  let f := fun r => (S.base.metric r).inner x V W
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn f (Icc 0 t) :=
    (hS.toIsSolutionOn.smoothMetric.coeff_cont x V W).mono (hsub.trans hcarrier)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt f 0 r := by
    have hreg := hregular ⟨hr.1, hr.2.le.trans ht.2⟩
    have hd' := (hS.toIsSolutionOn.equation ⟨r, hreg⟩ x V W).hasDerivAt
      (D.regular_mem_nhds hreg)
    have hrc := (scalar_and_ricci_zero_of_terminal_zero S hS hT hcarrier hregular hinit hy
      r (hsub (Ioo_subset_Icc_self hr)) x).2
    change HasDerivAt f (-2 * S.ricci r x (vec2 V W)) r at hd'
    rw [hrc] at hd'
    simpa only [zero_apply, mul_zero] using hd'
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) htpos hc hd
  simpa only [sub_zero] using (sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right
    (sub_ne_zero.mpr htpos.ne')))

-- End of metric_stationary_of_terminal_scalar_zero

end RicciFlow.ScalarZeroRigidity
