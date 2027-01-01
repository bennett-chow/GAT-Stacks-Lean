/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariable
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableCalculus
import RicciFlow.Geometry.Operator.ForwardChartJetBound
import RicciFlow.Geometry.Operator.ParabolicChart
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Calculus.Compactness.MixedToFullJetConvergence

/-!
# Jets of the heat kernel in its second variable, as functions of its first variable

Analytic input for the joint smoothness of the heat kernel on the regular part (journal proof of
Theorem 9.12(f), l.5124–5129). For a chart cylinder `C` around a point of the second variable
(module `RegularPartHeatKernelContinuity`) write `z = (σ, b)` for its reflected chart coordinates
and `D_z^m K(x; ·)(z)` for the `m`-th derivative of `z ↦ K(x; φ(c⁻¹ b, -σ))`.

- `HeatFlow.smulSub`, `HeatFlow.ofTendsto`: linear combinations and bounded pointwise limits of
  heat flows are heat flows.
- `ChartCylinder.exists_bound_iteratedFDeriv_rep`: the full `z`-jets of `K(x; ·)` are bounded on
  the open core of the cylinder, uniformly in `x` after the window (from IC-30's mixed-jet bounds).
- `ChartCylinder.exists_heatFlow_iteratedFDeriv_rep`: **every `x ↦ D_z^m K(x; ·)(z) v` is a heat
  flow** after the window (difference quotients of heat flows and dominated convergence).
- `ChartCylinder.isHeatOn_chartValue_iteratedFDeriv_rep`: hence it solves the heat equation
  classically in every regular chart (Definition 9.11 (4)).
- `ChartCylinder.continuousOn_iteratedFDeriv_jetChart`: **all derivatives in the first variable of
  `D_z^m K(·; ·)(z) v` are jointly continuous in both variables**: forward chart estimates give
  jet bounds uniform in `z`, and pointwise convergence as `z → z₁` upgrades to uniform convergence
  of all jets (the paper's "local uniform convergence implies local smooth convergence").
-/

open Set Filter MeasureTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Calculus
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

namespace TwoVariableCalculus

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The iterated derivative within a neighbourhood of `x` is the iterated derivative at `x`. -/
theorem iteratedFDerivWithin_eq_of_mem_nhds {f : E → F'} {s : Set E} {x : E} (hs : s ∈ 𝓝 x)
    (n : ℕ) : iteratedFDerivWithin ℝ n f s x = iteratedFDeriv ℝ n f x := by
  rw [iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.2 hs), iteratedFDerivWithin_univ]

/-- The iterated derivatives of a function that is `C^∞` on a neighbourhood of `x` are
continuous at `x`. -/
theorem continuousAt_iteratedFDeriv_of_contDiffOn {f : E → F'} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : s ∈ 𝓝 x) (n : ℕ) :
    ContinuousAt (iteratedFDeriv ℝ n f) x :=
  ((hf.contDiffAt hx).iteratedFDeriv_right (m := 0) (i := n)
    (by rw [zero_add]; exact_mod_cast le_top)).continuousAt

end TwoVariableCalculus

open TwoVariableCalculus

section HeatFlowLimits

variable (F : MetricFlow.{u} I)

/-- The heat flow `c (u - v)` of two heat flows `u`, `v`. -/
def HeatFlow.smulSub (c : ℝ) (u v : F.HeatFlow) : F.HeatFlow where
  value t x := c * (u.value t x - v.value t x)
  integrable s t hst x := ((u.integrable s t hst x).sub (v.integrable s t hst x)).const_mul c
  reproduction s t hst x := by
    show c * (u.value t x - v.value t x) = ∫ y, c * (u.value s y - v.value s y) ∂F.kernel s t hst x
    rw [integral_const_mul, integral_sub (u.integrable s t hst x) (v.integrable s t hst x),
      ← u.reproduction s t hst x, ← v.reproduction s t hst x]

/-- The values of the heat flow `c (u - v)`. -/
@[simp] theorem HeatFlow.smulSub_value (c : ℝ) (u v : F.HeatFlow) (t : I) (x : F.Slice t) :
    (HeatFlow.smulSub F c u v).value t x = c * (u.value t x - v.value t x) :=
  rfl

/-- **Bounded pointwise limits of heat flows are heat flows.** If heat flows `u k` are bounded by
one constant and converge pointwise to `f`, then `f` is the value of a heat flow: integrability
and the reproduction law pass to the limit by dominated convergence. -/
def HeatFlow.ofTendsto (u : ℕ → F.HeatFlow) (f : ∀ t, F.Slice t → ℝ) (M : ℝ)
    (hb : ∀ k t x, |(u k).value t x| ≤ M)
    (hlim : ∀ t x, Tendsto (fun k => (u k).value t x) atTop (𝓝 (f t x))) : F.HeatFlow where
  value := f
  integrable s t hst x := by
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => ((u k).integrable s t hst x).aestronglyMeasurable)
      (ae_of_all _ fun y => hlim s y)) M (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hlim s y).abs (Eventually.of_forall fun k => hb k s y)
  reproduction s t hst x := by
    refine tendsto_nhds_unique (hlim t x) ?_
    refine (MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => ((u k).integrable s t hst x).aestronglyMeasurable) (integrable_const M)
      (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => hlim s y)).congr fun k => ?_
    · rw [Real.norm_eq_abs]
      exact hb k s y
    · exact ((u k).reproduction s t hst x).symm

/-- The values of the limit heat flow. -/
@[simp] theorem HeatFlow.ofTendsto_value (u : ℕ → F.HeatFlow) (f : ∀ t, F.Slice t → ℝ) (M : ℝ)
    (hb : ∀ k t x, |(u k).value t x| ≤ M)
    (hlim : ∀ t x, Tendsto (fun k => (u k).value t x) atTop (𝓝 (f t x))) (t : I)
    (x : F.Slice t) : (HeatFlow.ofTendsto F u f M hb hlim).value t x = f t x :=
  rfl

end HeatFlowLimits

variable {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

variable (ψ : F.RegularChart)

/-- **Bounded heat flows solve the heat equation in regular charts.** If a bounded heat flow over
`I ∩ (τ, ∞)` has the values of a function `H` on `𝒳`, then in every regular chart `ψ` the chart
representation of `H` solves `∂_t v = Δ_{g'_t} v` classically on every admissible `[c, d]` with
`τ < c` (Definition 9.11 (4), `RegularChart.isHeatOn_of_heatFlow`). -/
theorem isHeatOn_chartValue_of_heatFlow (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {τ : ℝ} (H : F.SpaceTime → ℝ) (u : (F.restrict (inter_subset_left : I ∩ Ioi τ ⊆ I)).HeatFlow)
    (hu : ∀ t z, u.value t z = H ⟨⟨t, t.2.1⟩, z⟩) {B : ℝ} (hB : ∀ t z, |u.value t z| ≤ B)
    {c d : ℝ} (hc : c ∈ ψ.openTimes) (hd : d ∈ ψ.openTimes) (hτc : τ < c) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric) (ψ.chartValue H) := by
  have hJ : I ∩ Ioi τ ⊆ I := inter_subset_left
  obtain ⟨a, ha, hac⟩ := exists_lt_mem_times_of_mem_openTimes hI hIl ψ hc
  have hs₀ψ : max a ((τ + c) / 2) ∈ ψ.times :=
    ψ.ordConnected_times.out ha hc.1 ⟨le_max_left _ _, max_le hac.le (by linarith)⟩
  have hs₀J : max a ((τ + c) / 2) ∈ I ∩ Ioi τ :=
    ⟨ψ.times_subset hs₀ψ, lt_of_lt_of_le (show τ < (τ + c) / 2 by linarith) (le_max_right a _)⟩
  have hs₀c : max a ((τ + c) / 2) < c := max_lt hac (show (τ + c) / 2 < c by linarith)
  exact ψ.isHeatOn_of_heatFlow hJ (hI.inter ordConnected_Ioi) u ⟨B, hB⟩ _
    (fun t ht ht' p => (ψ.chartValue_of_mem _ ht' p).trans (hu ⟨t, ht⟩ _).symm) hs₀J hs₀ψ hs₀c
    ⟨ψ.times_subset hd.1, hτc.trans_le hcd⟩ hd.1 hcd

/-- The Euclidean chart target of `ψ` at `p₀`, in the coordinates `ψ.Coord`. -/
abbrev euclideanTarget (p₀ : ψ.Carrier) : Set ψ.Coord :=
  (toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm ⁻¹' (extChartAt (𝓡 ψ.dim) p₀).target

/-- The Euclidean chart target is open. -/
theorem isOpen_euclideanTarget (p₀ : ψ.Carrier) : IsOpen (ψ.euclideanTarget p₀) :=
  (isOpen_extChartAt_target p₀).preimage
    (toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm.continuous

/-- **Joint smoothness of a classical solution in Euclidean chart coordinates**, on `J × W` for
any set of times `J ⊆ (c, d)`, `W` the Euclidean chart target. -/
theorem contDiffOn_euclideanChart_of_isHeatOn {c d : ℝ} {hcd : c ≤ d} {v : ℝ → ψ.Carrier → ℝ}
    (hv : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric) v)
    {J : Set ℝ} (hJ : J ⊆ Ioo c d) (p₀ : ψ.Carrier) :
    ContDiffOn ℝ ∞ (Function.uncurry (parabolicEuclideanChartRepresentation (𝓡 ψ.dim) p₀ v))
      (J ×ˢ ψ.euclideanTarget p₀) :=
  contDiffOn_parabolicEuclideanChartRepresentation v J p₀
    (hv.jointSmooth.mono (prod_mono hJ subset_rfl))

/-- **The chart equation of a classical solution.** A classical solution of the heat equation of
`g'` on `[c, d]` solves the forward cylinder equation `cylinderOperator … = 0` in Euclidean chart
coordinates on `[a, b] × W` for `c < a < b < d`. -/
theorem cylinderOperator_eq_zero_of_isHeatOn {c d : ℝ} {hcd : c ≤ d} {v : ℝ → ψ.Carrier → ℝ}
    (hv : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric) v)
    {a b : ℝ} (hca : c < a) (hab : a < b) (hbd : b < d) (p₀ : ψ.Carrier) {t : ℝ}
    (ht : t ∈ Icc a b) {y : ψ.Coord} (hy : y ∈ ψ.euclideanTarget p₀) :
    cylinderOperator a b (EuclideanSpace.basisFun
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin ψ.dim)))) ℝ)
      (fun t y => Matrix.of (fun i j =>
        parabolicChartPrincipalCoefficient ψ.metric p₀ i j (parabolicPoint t y)))
      (fun t y => ∑ i, parabolicChartDriftCoefficient ψ.metric p₀ i (parabolicPoint t y) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin ψ.dim)))) ℝ i)
      (parabolicEuclideanChartRepresentation (𝓡 ψ.dim) p₀ v) t y = 0 := by
  have htcd : t ∈ Ioo c d := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (cylinderOperator_euclideanChart_eq_intrinsic a b ψ.metric p₀ v (parabolicPoint t y)
    (hv.sliceSmooth t (Ioo_subset_Icc_self htcd)) hy).trans ?_
  rw [parabolicPoint_time, ((hv.equation t htcd _).hasDerivWithinAt).derivWithin
    ((uniqueDiffOn_Icc hab) t ht)]
  simp only [zero_mul, add_zero]
  exact sub_self _

end RegularChart

namespace ChartCylinder

variable (C : F.ChartCylinder)

/-- The open core `(-τ₁, -τ₀) × B(x₀', r)` of the cylinder, in reflected chart coordinates. -/
abbrev openCore (r : ℝ) : Set (ℝ × C.chart.Coord) :=
  Ioo (-C.τ₁) (-C.τ₀) ×ˢ ball C.ballCenter r

/-- The open core is open. -/
theorem isOpen_openCore (r : ℝ) : IsOpen (C.openCore r) := isOpen_Ioo.prod isOpen_ball

/-- The open core is convex. -/
theorem convex_openCore (r : ℝ) : Convex ℝ (C.openCore r) :=
  (convex_Ioo _ _).prod (convex_ball _ _)

/-- The open core lies in the closed cylinder over the chart target. -/
theorem openCore_subset {r : ℝ} (hr : r < C.radius) :
    C.openCore r ⊆ Icc (-C.τ₁) (-C.τ₀) ×ˢ C.target :=
  prod_mono Ioo_subset_Icc_self (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall hr.le).trans C.closedBall_subset))

/-- The time `-σ` of a point of the open core is an admissible time of the chart. -/
theorem neg_fst_mem_openTimes {r : ℝ} {z : ℝ × C.chart.Coord} (hz : z ∈ C.openCore r) :
    -z.1 ∈ C.chart.openTimes := by
  have h1 : z.1 < -C.τ₀ := hz.1.2
  have h2 : -C.τ₁ < z.1 := hz.1.1
  exact C.chart.ordConnected_openTimes.out C.mem₀ C.mem₂
    ⟨by linarith, by linarith [C.lt₁₂]⟩

/-- The time `-σ` of a point of the open core lies before the end of the window. -/
theorem neg_fst_lt {r : ℝ} {z : ℝ × C.chart.Coord} (hz : z ∈ C.openCore r) : -z.1 < C.τ₂ := by
  have h2 : -C.τ₁ < z.1 := hz.1.1
  linarith [C.lt₁₂]

/-- Smoothness of the reflected chart representation of `K(x;·)` on the open core. -/
theorem contDiffOn_rep_openCore (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {r : ℝ} (hr : r < C.radius) {x : F.SpaceTime} (hx : C.τ₂ < x.time) :
    ContDiffOn ℝ ∞ (Function.uncurry (C.rep x)) (C.openCore r) :=
  (C.contDiffOn_rep hI hIl hx).mono (C.openCore_subset hr)

/-- **Uniform bounds of the full jets in the second variable.** For every order `n` one bound
for `‖D_z^n K(x; ·)(z)‖` on the open core of radius `r < R`, for all `x` after the window (from
the uniform mixed-jet bounds, `exists_bound_iteratedFDerivWithin_of_mixed_jets`). -/
theorem exists_bound_iteratedFDeriv_rep (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {r : ℝ} (hr : r < C.radius) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : F.SpaceTime, C.τ₂ < x.time → ∀ z ∈ C.openCore r,
      ‖iteratedFDeriv ℝ n (Function.uncurry (C.rep x)) z‖ ≤ B := by
  have h01 : -C.τ₁ < -C.τ₀ := by linarith [C.lt₀₁]
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDerivWithin_of_mixed_jets
    (ι := {x : F.SpaceTime // C.τ₂ < x.time}) (uniqueDiffOn_Icc h01)
    (Icc_subset_closure_interior h01) C.isOpen_target (fun x => C.rep x.1)
    (fun x => C.contDiffOn_rep hI hIl x.2)
    (S := Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r)
    (prod_mono subset_rfl ((closedBall_subset_closedBall hr.le).trans C.closedBall_subset))
    (fun k j => by
      obtain ⟨B, hB⟩ := C.exists_mixedJet_bound hI hIl hr k j
      exact ⟨B, fun x p hp => hB x.1 x.2 p.1 hp.1 p.2 hp.2⟩) n
  refine ⟨max B 0, le_max_right _ _, fun x hx z hz => ?_⟩
  have hmem : Icc (-C.τ₁) (-C.τ₀) ×ˢ C.target ∈ 𝓝 z :=
    mem_of_superset ((C.isOpen_openCore r).mem_nhds hz) (C.openCore_subset hr)
  have h := hB ⟨x, hx⟩ z ⟨Ioo_subset_Icc_self hz.1, ball_subset_closedBall hz.2⟩
  rw [iteratedFDerivWithin_eq_of_mem_nhds hmem] at h
  exact h.trans (le_max_left _ _)

/-- **The jets of `K(x; ·)` in the second variable are heat flows in `x`** (journal proof of
Theorem 9.12(f), l.5126–5127). For every point `z` of the open core and every `v`, the function
`x ↦ D_z^m K(x; ·)(z) v` has the values of a heat flow over `I ∩ (τ₂, ∞)`. Induction on `m`: the
case `m = 0` is `K(·; y)` (`regularPartHeatKernelHeatFlow`); the difference quotients of the
heat flows of order `m` are heat flows, uniformly bounded by the mean value theorem and the jet
bounds of order `m + 1`, and converge to the jet of order `m + 1` (`HeatFlow.ofTendsto`). -/
theorem exists_heatFlow_iteratedFDeriv_rep (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ} (hr : r < C.radius) (m : ℕ) :
    ∀ z ∈ C.openCore r, ∀ v : Fin m → ℝ × C.chart.Coord,
      ∃ u : (F.restrict (inter_subset_left : I ∩ Ioi C.τ₂ ⊆ I)).HeatFlow, ∀ t w,
        u.value t w = iteratedFDeriv ℝ m (Function.uncurry (C.rep ⟨⟨t, t.2.1⟩, w⟩)) z v := by
  induction m with
  | zero =>
    intro z hz v
    have hzO := C.neg_fst_mem_openTimes hz
    have hy : C.chart.toSpaceTime ((extChartAt (𝓡 C.chart.dim) C.center).symm
        ((toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))).symm z.2), ⟨-z.1, hzO.1⟩) ∈
        F.regularPart := C.chart.isRegularPoint _ hzO.2
    refine ⟨regularPartHeatKernelHeatFlow hI hIl hy inter_subset_left (fun t ht => ?_),
      fun t w => ?_⟩
    · have h2 : C.τ₂ < t := ht.2
      change -z.1 < t
      linarith [C.neg_fst_lt hz]
    · rw [regularPartHeatKernelHeatFlow_value, iteratedFDeriv_zero_apply]
      change _ = C.chart.reflectedKernelChart C.center _ z.1 z.2
      rw [C.chart.reflectedKernelChart_apply, C.chart.chartValue_of_mem _ hzO.1]
  | succ m ih =>
    intro z hz v
    choose u hu using ih
    obtain ⟨δ, hδ, hδz⟩ := Metric.isOpen_iff.1 (C.isOpen_openCore r) z hz
    obtain ⟨B, -, hB⟩ := C.exists_bound_iteratedFDeriv_rep hI hIl hr (m + 1)
    set c : ℕ → ℝ := fun k => (‖v 0‖ + 1) * ((k : ℝ) + 1) / δ with hc
    have hcpos : ∀ k : ℕ, 0 < c k := fun k => by
      change 0 < (‖v 0‖ + 1) * ((k : ℝ) + 1) / δ
      positivity
    have hmem : ∀ k : ℕ, z + (c k)⁻¹ • v 0 ∈ C.openCore r := by
      intro k
      refine hδz ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg (hcpos k).le]
      change ((‖v 0‖ + 1) * ((k : ℝ) + 1) / δ)⁻¹ * ‖v 0‖ < δ
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hpos : 0 < (‖v 0‖ + 1) * ((k : ℝ) + 1) := by positivity
      rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ hpos]
      have h3 : 0 < δ * (‖v 0‖ * k + k + 1) := mul_pos hδ (by positivity)
      nlinarith [h3]
    have hct : Tendsto (fun k => ‖c k‖) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      refine (h1.const_mul_atTop (show 0 < (‖v 0‖ + 1) / δ by positivity)).congr fun k => ?_
      rw [Real.norm_of_nonneg (hcpos k).le]
      change (‖v 0‖ + 1) / δ * ((k : ℝ) + 1) = (‖v 0‖ + 1) * ((k : ℝ) + 1) / δ
      ring
    have hprod : 0 ≤ ∏ i, ‖Fin.tail v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
    have hev : Continuous fun A : (ℝ × C.chart.Coord) [×m]→L[ℝ] ℝ => A (Fin.tail v) :=
      continuous_eval_const _
    refine ⟨HeatFlow.ofTendsto _ (fun k => HeatFlow.smulSub _ (c k)
        (u _ (hmem k) (Fin.tail v)) (u z hz (Fin.tail v)))
      (fun t w => iteratedFDeriv ℝ (m + 1) (Function.uncurry (C.rep ⟨⟨t, t.2.1⟩, w⟩)) z v)
      (B * ‖v 0‖ * ∏ i, ‖Fin.tail v i‖) (fun k t w => ?_) (fun t w => ?_), fun t w => rfl⟩
    · -- uniform bound of the difference quotients
      have hx : C.τ₂ < ((⟨⟨t, t.2.1⟩, w⟩ : F.SpaceTime).time : ℝ) := t.2.2
      have hf := C.contDiffOn_rep_openCore hI hIl hr hx
      beta_reduce
      rw [HeatFlow.smulSub_value, hu, hu]
      have hdiff : ∀ y ∈ C.openCore r, DifferentiableAt ℝ
          (iteratedFDeriv ℝ m (Function.uncurry (C.rep ⟨⟨t, t.2.1⟩, w⟩))) y := fun y hy =>
        (hf.contDiffAt ((C.isOpen_openCore r).mem_nhds hy)).differentiableAt_iteratedFDeriv
          (m := m) (by exact_mod_cast ENat.natCast_lt_top m)
      have hmvt := (C.convex_openCore r).norm_image_sub_le_of_norm_fderiv_le hdiff
        (fun y hy => norm_fderiv_iteratedFDeriv.trans_le (hB _ hx y hy)) hz (hmem k)
      rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg (hcpos k).le] at hmvt
      have hle := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ m (Function.uncurry (C.rep ⟨⟨t, t.2.1⟩, w⟩)) (z + (c k)⁻¹ • v 0) -
          iteratedFDeriv ℝ m (Function.uncurry (C.rep ⟨⟨t, t.2.1⟩, w⟩)) z) (Fin.tail v)
      rw [_root_.sub_apply, Real.norm_eq_abs] at hle
      rw [abs_mul, abs_of_pos (hcpos k)]
      refine (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right hmvt hprod))
        (hcpos k).le).trans (le_of_eq ?_)
      rw [show c k * (B * ((c k)⁻¹ * ‖v 0‖) * ∏ i, ‖Fin.tail v i‖) =
          (c k * (c k)⁻¹) * (B * ‖v 0‖ * ∏ i, ‖Fin.tail v i‖) by ring,
        mul_inv_cancel₀ (hcpos k).ne', one_mul]
    · -- convergence of the difference quotients to the jet of order `m + 1`
      have hx : C.τ₂ < ((⟨⟨t, t.2.1⟩, w⟩ : F.SpaceTime).time : ℝ) := t.2.2
      have hf := C.contDiffOn_rep_openCore hI hIl hr hx
      have hd := ((hf.contDiffAt
        ((C.isOpen_openCore r).mem_nhds hz)).differentiableAt_iteratedFDeriv
          (m := m) (by exact_mod_cast ENat.natCast_lt_top m)).hasFDerivAt
      have hl := (hev.tendsto _).comp (hd.lim (v 0) hct)
      change Tendsto _ atTop
        (𝓝 (iteratedFDeriv ℝ (m + 1) (Function.uncurry (C.rep ⟨⟨t, t.2.1⟩, w⟩)) z v))
      rw [iteratedFDeriv_succ_apply_left]
      refine hl.congr fun k => ?_
      simp only [Function.comp_apply, HeatFlow.smulSub_value, hu,
        _root_.smul_apply, _root_.sub_apply, smul_eq_mul]

/-- **The jets of `K(·; ·)` in the second variable solve the heat equation in the first.** For
every regular chart `ψ` and admissible `c ≤ d` after the window, the chart representation of
`x ↦ D_z^m K(x; ·)(z) v` solves `∂_t u = Δ_{g'_t} u` classically on `[c, d]`. -/
theorem isHeatOn_chartValue_iteratedFDeriv_rep (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ} (hr : r < C.radius) (m : ℕ)
    {z : ℝ × C.chart.Coord} (hz : z ∈ C.openCore r) (v : Fin m → ℝ × C.chart.Coord)
    (ψ : F.RegularChart) {c d : ℝ} (hc : c ∈ ψ.openTimes) (hd : d ∈ ψ.openTimes)
    (hτc : C.τ₂ < c) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric)
      (ψ.chartValue fun x => iteratedFDeriv ℝ m (Function.uncurry (C.rep x)) z v) := by
  obtain ⟨u, hu⟩ := C.exists_heatFlow_iteratedFDeriv_rep hI hIl hr m z hz v
  obtain ⟨B, -, hB⟩ := C.exists_bound_iteratedFDeriv_rep hI hIl hr m
  refine ψ.isHeatOn_chartValue_of_heatFlow hI hIl
    (fun x => iteratedFDeriv ℝ m (Function.uncurry (C.rep x)) z v) u hu
    (B := B * ∏ i, ‖v i‖) (fun t w => ?_) hc hd hτc hcd
  have hx : C.τ₂ < ((⟨⟨t, t.2.1⟩, w⟩ : F.SpaceTime).time : ℝ) := t.2.2
  rw [hu, ← Real.norm_eq_abs]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
    (hB _ hx z hz) (Finset.prod_nonneg fun i _ => norm_nonneg _))

/-- The forward Euclidean chart representation, in a regular chart `ψ` at `p₀`, of the jet
`x ↦ D_z^m K(x; ·)(z) v`. -/
def jetChart (ψ : F.RegularChart) (p₀ : ψ.Carrier) (m : ℕ) (v : Fin m → ℝ × C.chart.Coord)
    (z : ℝ × C.chart.Coord) : ℝ → ψ.Coord → ℝ :=
  parabolicEuclideanChartRepresentation (𝓡 ψ.dim) p₀
    (ψ.chartValue fun x => iteratedFDeriv ℝ m (Function.uncurry (C.rep x)) z v)

/-- Unfolding `jetChart` at a time of the chart interval. -/
theorem jetChart_of_mem (ψ : F.RegularChart) (p₀ : ψ.Carrier) (m : ℕ)
    (v : Fin m → ℝ × C.chart.Coord) (z : ℝ × C.chart.Coord) {t : ℝ} (ht : t ∈ ψ.times)
    (y : ψ.Coord) :
    C.jetChart ψ p₀ m v z t y = iteratedFDeriv ℝ m (Function.uncurry (C.rep
      (ψ.toSpaceTime ((extChartAt (𝓡 ψ.dim) p₀).symm
        ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm y), ⟨t, ht⟩)))) z v :=
  ψ.chartValue_of_mem (fun x => iteratedFDeriv ℝ m (Function.uncurry (C.rep x)) z v) ht _

/-- The jet chart is bounded by `B ∏ ‖vᵢ‖` after the window, `B` a bound of the `m`-th jets. -/
theorem abs_jetChart_le (ψ : F.RegularChart) (p₀ : ψ.Carrier) (m : ℕ)
    (v : Fin m → ℝ × C.chart.Coord) {r B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x : F.SpaceTime, C.τ₂ < x.time → ∀ z ∈ C.openCore r,
      ‖iteratedFDeriv ℝ m (Function.uncurry (C.rep x)) z‖ ≤ B)
    {z : ℝ × C.chart.Coord} (hz : z ∈ C.openCore r) {t : ℝ} (ht : C.τ₂ < t) (y : ψ.Coord) :
    |C.jetChart ψ p₀ m v z t y| ≤ B * ∏ i, ‖v i‖ := by
  have hprod : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  by_cases htψ : t ∈ ψ.times
  · have hx : C.τ₂ < ((ψ.toSpaceTime ((extChartAt (𝓡 ψ.dim) p₀).symm
        ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm y), ⟨t, htψ⟩)).time : ℝ) := ht
    rw [C.jetChart_of_mem ψ p₀ m v z htψ, ← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hB _ hx z hz) hprod)
  · have h0 : C.jetChart ψ p₀ m v z t y = 0 := by
      simp only [jetChart, parabolicEuclideanChartRepresentation, RegularChart.chartValue,
        dite_eq_right htψ]
    rw [h0, abs_zero]
    exact mul_nonneg hB0 hprod

/-- The jet chart is smooth on `J × W` for `J ⊆ (c, d)`, `c` after the window. -/
theorem contDiffOn_jetChart (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ}
    (hr : r < C.radius) (ψ : F.RegularChart) (p₀ : ψ.Carrier) (m : ℕ)
    (v : Fin m → ℝ × C.chart.Coord) {z : ℝ × C.chart.Coord} (hz : z ∈ C.openCore r)
    {c d : ℝ} (hc : c ∈ ψ.openTimes) (hd : d ∈ ψ.openTimes) (hτc : C.τ₂ < c) (hcd : c ≤ d)
    {J : Set ℝ} (hJ : J ⊆ Ioo c d) :
    ContDiffOn ℝ ∞ (Function.uncurry (C.jetChart ψ p₀ m v z)) (J ×ˢ ψ.euclideanTarget p₀) :=
  ψ.contDiffOn_euclideanChart_of_isHeatOn
    (C.isHeatOn_chartValue_iteratedFDeriv_rep hI hIl hr m hz v ψ hc hd hτc hcd) hJ p₀

/-- The jet chart is continuous in `z` at every point `(t, y)` after the window. -/
theorem continuousAt_jetChart (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ}
    (hr : r < C.radius) (ψ : F.RegularChart) (p₀ : ψ.Carrier) (m : ℕ)
    (v : Fin m → ℝ × C.chart.Coord) {t : ℝ} (htψ : t ∈ ψ.times) (ht : C.τ₂ < t) (y : ψ.Coord)
    {z₁ : ℝ × C.chart.Coord} (hz₁ : z₁ ∈ C.openCore r) :
    ContinuousAt (fun z => C.jetChart ψ p₀ m v z t y) z₁ := by
  have hfun : (fun z => C.jetChart ψ p₀ m v z t y) = fun z =>
      iteratedFDeriv ℝ m (Function.uncurry (C.rep (ψ.toSpaceTime
        ((extChartAt (𝓡 ψ.dim) p₀).symm
          ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm y), ⟨t, htψ⟩)))) z v :=
    funext fun z => C.jetChart_of_mem ψ p₀ m v z htψ y
  rw [hfun]
  have hev : Continuous fun A : (ℝ × C.chart.Coord) [×m]→L[ℝ] ℝ => A v :=
    continuous_eval_const _
  have hx : C.τ₂ < ((ψ.toSpaceTime ((extChartAt (𝓡 ψ.dim) p₀).symm
      ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm y), ⟨t, htψ⟩)).time : ℝ) := ht
  exact hev.continuousAt.comp (continuousAt_iteratedFDeriv_of_contDiffOn
    (C.contDiffOn_rep_openCore hI hIl hr hx) ((C.isOpen_openCore r).mem_nhds hz₁) m)

/-- **Joint continuity of all derivatives in the first variable** (journal proof of Theorem
9.12(f), l.5127–5129). For admissible times `c < d` of a regular chart `ψ` after the window,
every derivative `D_w^n` in the first variable `w = (t, y)` (Euclidean chart coordinates of `ψ`)
of the jet chart `D_z^m K(ψ(c⁻¹ y, t); ·)(z) v` is continuous in `(w, z)` on
`((c, d) × W) × (open core)`. Around `(w₁, z₁)`: forward chart estimates
(`exists_uniform_forward_chart_mixed_jet_bound`) bound the mixed `w`-jets uniformly in `z`; with
pointwise convergence as `z → z₁` this gives uniform convergence of the mixed jets
(`tendstoUniformlyOn_mixedJet_of_tendsto`), then of the full jets
(`tendstoUniformlyOn_full_jets_of_mixed_jets`, along sequences). -/
theorem continuousOn_iteratedFDeriv_jetChart (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ} (hr : r < C.radius) (ψ : F.RegularChart)
    (p₀ : ψ.Carrier) (m : ℕ) (v : Fin m → ℝ × C.chart.Coord) {c d : ℝ}
    (hc : c ∈ ψ.openTimes) (hd : d ∈ ψ.openTimes) (hτc : C.τ₂ < c) (n : ℕ) :
    ContinuousOn (fun q : (ℝ × ψ.Coord) × (ℝ × C.chart.Coord) =>
        iteratedFDeriv ℝ n (Function.uncurry (C.jetChart ψ p₀ m v q.2)) q.1)
      ((Ioo c d ×ˢ ψ.euclideanTarget p₀) ×ˢ C.openCore r) := by
  obtain ⟨B, hB0, hB⟩ := C.exists_bound_iteratedFDeriv_rep hI hIl hr m
  have hM₀ : 0 ≤ B * ∏ i, ‖v i‖ := mul_nonneg hB0 (Finset.prod_nonneg fun i _ => norm_nonneg _)
  refine continuousOn_of_forall_continuousAt ?_
  rintro ⟨⟨t₁, y₁⟩, z₁⟩ ⟨⟨ht₁, hy₁⟩, hz₁⟩
  have hct₁ : c < t₁ := ht₁.1
  have ht₁d : t₁ < d := ht₁.2
  have hcd : c < d := hct₁.trans ht₁d
  -- a time window `[a, b]` with an inner start `a₁ < t₁`, and radii around `y₁`
  obtain ⟨a, a₁, b, hca, haa₁, ha₁t, htb, hbd⟩ :
      ∃ a a₁ b : ℝ, c < a ∧ a < a₁ ∧ a₁ < t₁ ∧ t₁ < b ∧ b < d :=
    ⟨(c + t₁) / 2, ((c + t₁) / 2 + t₁) / 2, (t₁ + d) / 2, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  have hab : a < b := by linarith
  have ha₁b : a₁ < b := by linarith
  have hIcc : Icc a b ⊆ Ioo c d := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hIcc₁ : Icc a₁ b ⊆ Ioo c d := (Icc_subset_Icc haa₁.le le_rfl).trans hIcc
  have hmemT : ∀ s ∈ Ioo c d, s ∈ ψ.times := fun s hs =>
    (ψ.ordConnected_openTimes.out hc hd ⟨hs.1.le, hs.2.le⟩).1
  have hτ : ∀ s ∈ Ioo c d, C.τ₂ < s := fun s hs => hτc.trans hs.1
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 (ψ.isOpen_euclideanTarget p₀) y₁ hy₁
  obtain ⟨R₀, hR₀, hball⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ closedBall y₁ R₀ ⊆ ψ.euclideanTarget p₀ :=
    ⟨ρ / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hρball⟩
  have hball₁ : closedBall y₁ (R₀ / 2) ⊆ ψ.euclideanTarget p₀ :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  have hball₂ : ball y₁ (R₀ / 4) ⊆ ψ.euclideanTarget p₀ :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hball)
  -- forward chart estimates: mixed `w`-jet bounds uniform in `z`
  have haψ := hmemT a (hIcc ⟨le_rfl, hab.le⟩)
  have hbψ := hmemT b (hIcc ⟨hab.le, le_rfl⟩)
  have hbound : ∀ k j : ℕ, ∃ Bk : ℝ≥0, ∀ z ∈ C.openCore r, ∀ s ∈ Icc a₁ b,
      ∀ y ∈ closedBall y₁ (R₀ / 2), ‖mixedJet a₁ b k j (C.jetChart ψ p₀ m v z) s y‖ ≤ Bk := by
    intro k j
    have key := exists_uniform_forward_chart_mixed_jet_bound ψ.metric hab
      (ψ.isRicciFlowOn.locallySmooth a haψ b hbψ hab.le) haa₁ ha₁b (half_lt_self hR₀) hM₀ p₀
      y₁ hball k j
    dsimp only at key
    obtain ⟨Bk, hBk⟩ := key
    refine ⟨Bk, fun z hz s hs y hy => hBk (C.jetChart ψ p₀ m v z) ?_ ?_ ?_ s hs y hy⟩
    · exact C.contDiffOn_jetChart hI hIl hr ψ p₀ m v hz hc hd hτc hcd.le hIcc
    · intro s' hs' y' hy'
      exact ψ.cylinderOperator_eq_zero_of_isHeatOn
        (C.isHeatOn_chartValue_iteratedFDeriv_rep hI hIl hr m hz v ψ hc hd hτc hcd.le) hca hab
        hbd p₀ hs' (hball (ball_subset_closedBall hy'))
    · intro s' hs' y' _
      exact C.abs_jetChart_le ψ p₀ m v hB0 hB hz (hτ s' (hIcc hs')) y'
  have hS : Ioo a₁ b ×ˢ ball y₁ (R₀ / 4) ∈ 𝓝 (t₁, y₁) :=
    prod_mem_nhds (Ioo_mem_nhds ha₁t htb) (ball_mem_nhds y₁ (by positivity))
  have hSsub : Ioo a₁ b ×ˢ ball y₁ (R₀ / 4) ⊆ Icc a₁ b ×ˢ ball y₁ (R₀ / 4) :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  have hSopen : IsOpen (Ioo a₁ b ×ˢ ball y₁ (R₀ / 4)) := isOpen_Ioo.prod isOpen_ball
  refine continuousAt_of_tendstoUniformlyOn
    (Φ := fun z w => iteratedFDeriv ℝ n (Function.uncurry (C.jetChart ψ p₀ m v z)) w) hS ?_ ?_
  · -- uniform convergence of the full `w`-jets as `z → z₁`, along sequences
    refine tendstoUniformlyOn_of_seq_tendstoUniformlyOn fun ζ hζ => ?_
    have hev : ∀ᶠ k in atTop, ζ k ∈ C.openCore r :=
      hζ.eventually ((C.isOpen_openCore r).mem_nhds hz₁)
    have hmixed : ∀ k j : ℕ, TendstoUniformlyOn
        (fun i (p : ℝ × ψ.Coord) => mixedJet a₁ b k j (C.jetChart ψ p₀ m v (ζ i)) p.1 p.2)
        (fun p => mixedJet a₁ b k j (C.jetChart ψ p₀ m v z₁) p.1 p.2) atTop
        (Icc a₁ b ×ˢ closedBall y₁ (R₀ / 4)) := by
      intro k j
      refine tendstoUniformlyOn_mixedJet_of_tendsto ha₁b (ψ.isOpen_euclideanTarget p₀)
        (by linarith : R₀ / 4 < R₀ / 2) hball₁ ?_ ?_ ?_ ?_ k j
      · exact hev.mono fun i hi =>
          C.contDiffOn_jetChart hI hIl hr ψ p₀ m v hi hc hd hτc hcd.le hIcc₁
      · exact C.contDiffOn_jetChart hI hIl hr ψ p₀ m v hz₁ hc hd hτc hcd.le hIcc₁
      · intro k' j'
        obtain ⟨Bk, hBk⟩ := hbound k' j'
        exact ⟨Bk, hev.mono fun i hi => hBk _ hi, hBk _ hz₁⟩
      · intro s hs y _
        exact (C.continuousAt_jetChart hI hIl hr ψ p₀ m v (hmemT s (hIcc₁ hs))
          (hτ s (hIcc₁ hs)) y hz₁).tendsto.comp hζ
    have hfull := RicciFlow.Analysis.Calculus.Compactness.tendstoUniformlyOn_full_jets_of_mixed_jets
      (uniqueDiffOn_Icc ha₁b) (Icc_subset_closure_interior ha₁b) isOpen_ball
      (fun i => C.jetChart ψ p₀ m v (ζ i)) (C.jetChart ψ p₀ m v z₁)
      (hev.mono fun i hi => (C.contDiffOn_jetChart hI hIl hr ψ p₀ m v hi hc hd hτc hcd.le
        hIcc₁).mono (prod_mono subset_rfl hball₂))
      ((C.contDiffOn_jetChart hI hIl hr ψ p₀ m v hz₁ hc hd hτc hcd.le hIcc₁).mono
        (prod_mono subset_rfl hball₂))
      (fun k j => (hmixed k j).mono (prod_mono subset_rfl ball_subset_closedBall)) n
    refine ((hfull.mono hSsub).congr ?_).congr_right ?_
    · exact Eventually.of_forall fun i p hp =>
        iteratedFDerivWithin_eq_of_mem_nhds (mem_of_superset (hSopen.mem_nhds hp) hSsub) n
    · exact fun p hp =>
        iteratedFDerivWithin_eq_of_mem_nhds (mem_of_superset (hSopen.mem_nhds hp) hSsub) n
  · -- continuity at `w₁` of the jets of the limit
    exact continuousAt_iteratedFDeriv_of_contDiffOn
      (C.contDiffOn_jetChart hI hIl hr ψ p₀ m v hz₁ hc hd hτc hcd.le (J := Ioo c d) subset_rfl)
      ((isOpen_Ioo.prod (ψ.isOpen_euclideanTarget p₀)).mem_nhds ⟨ht₁, hy₁⟩) n

end ChartCylinder

end Bamler.MetricFlow

end
