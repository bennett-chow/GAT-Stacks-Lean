/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth spatial convergence on a common Ricci-flow window

First pass a scalar component equation to its uniform limit in integral form.
For actual Ricci flows on possibly different domains, an eventual common window
and uniform spatial convergence to a known solution give every mixed derivative.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology Interval

namespace RicciFlow.SpatialToSpacetime

/-- Pass one component of a differential equation to the limit on a closed interval.
The limit field is initially assumed only to be a pointwise limit of the components. -/
theorem integral_equation_of_component_convergence {a b : ℝ} (hab : a ≤ b)
    {F V : ℕ → ℝ → ℝ} {f v : ℝ → ℝ} (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hV : ∀ n, ContinuousOn (V n) (Icc a b))
    (hd : ∀ n t, t ∈ Ioo a b → HasDerivAt (F n) (V n t) t)
    (hf : ∀ t ∈ Icc a b, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hv : TendstoUniformlyOn V v atTop (Icc a b)) :
    ∀ t ∈ Icc a b, f t - f a = ∫ s in a..t, v s := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu : uIcc a t ⊆ Icc a b := by rwa [uIcc_of_le ht.1]
  have heq (n : ℕ) : ∫ s in a..t, V n s = F n t - F n a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hF n).mono hsub)
      (fun s hs => hd n s ⟨hs.1, hs.2.trans_le ht.2⟩) (((hV n).mono hu).intervalIntegrable)
  have hint := (hv.mono hu).tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun n => (hV n).mono hu)
  have hdiff := (hf t ht).sub (hf a ⟨le_rfl, hab⟩)
  exact tendsto_nhds_unique hdiff (hint.congr fun n => heq n)
-- End of integral_equation_of_component_convergence

/-- The integral identity identifies the derivative of the limiting component even at either
endpoint, with derivatives taken within the time interval. -/
theorem derivative_of_component_convergence {a b : ℝ} (hab : a ≤ b)
    {F V : ℕ → ℝ → ℝ} {f v : ℝ → ℝ} (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hV : ∀ n, ContinuousOn (V n) (Icc a b))
    (hd : ∀ n t, t ∈ Ioo a b → HasDerivAt (F n) (V n t) t)
    (hf : ∀ t ∈ Icc a b, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hv : TendstoUniformlyOn V v atTop (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (v t) (Icc a b) t := by
  have hvc := hv.continuousOn (Eventually.of_forall hV).frequently
  let w := IccExtend hab (fun s : Icc a b => v s)
  have hw : Continuous w := continuous_IccExtend_iff.mpr hvc.domRestrict
  have heq (s : ℝ) (hs : s ∈ Icc a b) : w s = v s := IccExtend_of_mem hab _ hs
  have hfund := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable a t)
    hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hsame (s : ℝ) (hs : s ∈ Icc a b) : f s = f a + ∫ u in a..s, w u := by
    have hi := integral_equation_of_component_convergence hab hF hV hd hf hv s hs
    have he : (∫ u in a..s, w u) = ∫ u in a..s, v u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.1]
      exact fun u hu => heq u ⟨hu.1, hu.2.trans hs.2⟩
    rw [he]
    linarith only [hi]
  rw [← heq t ht]
  exact (hfund.hasDerivWithinAt.const_add (f a)).congr hsame (hsame t ht)
-- End of derivative_of_component_convergence

end RicciFlow.SpatialToSpacetime

open Bundle DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.SpatialToSpacetime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- Identify the time derivative on two fixed tangent vectors of a spatial metric limit.
The candidate limit is a family of smooth spatial metrics; a flow equation for it is a conclusion.
The Ricci convergence is supplied explicitly, as it is by spatial convergence through order two. -/
theorem limit_metric_equation_at_vectors {D : ℕ → RealTimeInterval}
    (S : (n : ℕ) → SolutionOn (I := I) (M := M) (D n)) (hS : ∀ n, IsSolutionOn (S n))
    (G : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hcar : ∀ n, Icc a b ⊆ (D n).carrier) (hreg : ∀ n, Ioo a b ⊆ (D n).regular)
    (x : M) (X Y : TangentSpace I x)
    (hg : ∀ t ∈ Icc a b,
      Tendsto (fun n => ((S n).base.metric t).inner x X Y) atTop (𝓝 ((G t).inner x X Y)))
    (hric : TendstoUniformlyOn (fun n t => -2 * (S n).ricciAt t x (vec2 X Y))
      (fun t => -2 * metricRicciAt (G t) x (vec2 X Y)) atTop (Icc a b))
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => (G s).inner x X Y)
      (-2 * metricRicciAt (G t) x (vec2 X Y)) (Icc a b) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply derivative_of_component_convergence hab.le _ _ _ hg hric t ht
  · intro n
    exact ((hS n).smoothMetric.coeff_cont x X Y).mono (hcar n)
  · intro n
    apply continuousOn_const.mul
    have hc : ContinuousOn (fun s => (S n).ricciAt s x (vec2 X Y)) (D n).carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hS n).ricciCont.eval_continuous (P := {s : ℝ // s ∈ (D n).carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun s => s.2) continuous_const (v := fun i _ => vec2 X Y i)
        (fun _ => continuous_const)
    exact hc.mono (hcar n)
  · intro n s hs
    exact metricDerivAt (S n) (hS n) ⟨s, hreg n hs⟩ x X Y
-- End of limit_metric_equation_at_vectors

omit [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- One sufficiently late index controls all spatial orders through a specified order,
on the same chart sets and throughout the same time interval. -/
theorem spatial_suprema_of_uniform_orders
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric I M)
    (R : SmoothRiemannianMetric I M) {J : Set ℝ} {K : Set M}
    (h : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ J, ∀ x ∈ K,
      metricDerivNorm k (g n s) (G s) R x < ε) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ J, metricDerivNormSupOn K r (g n s) (G s) R < ε := by
  have hall : ∀ᶠ n in atTop, ∀ k : Fin (r + 1), ∀ s ∈ J, ∀ x ∈ K,
      metricDerivNorm k (g n s) (G s) R x < ε / 2 :=
    Filter.eventually_all.mpr fun k => h k (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  refine ⟨N, fun n hn s hs => ?_⟩
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K r (g n s) (G s) R
    (ε / 2) (half_pos hε).le ?_) (half_lt_self hε)
  exact fun k hk x hx => (hN n hn ⟨k, by omega⟩ s hs x hx).le
-- End of spatial_suprema_of_uniform_orders

/-- For the original sequence on its eventual common window, convergence of the spatial
metric with every order implies convergence of every fixed mixed chart component.
The limit is an actual Ricci flow, and time derivatives are taken inside the closed window. -/
theorem mixed_convergence_on_eventual_window {D : ℕ → RealTimeInterval} {L : RealTimeInterval}
    (S : (n : ℕ) → SolutionOn (I := I) (M := M) (D n))
    (G : SolutionOn (I := I) (M := M) L) (hG : IsSolutionOn G)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ᶠ n in atTop, IsSolutionOn (S n) ∧
      Icc a b ⊆ (D n).carrier ∧ Ioo a b ⊆ (D n).regular)
    (hGcar : Icc a b ⊆ L.carrier) (hGreg : Ioo a b ⊆ L.regular)
    (R : SmoothRiemannianMetric I M)
    (hspatial : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc c b,
        metricDerivNormSupOn K r ((S n).base.metric s) (G.base.metric s) R < ε)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (r q : ℕ) (slots : Fin 2 → Fin (Module.finrank ℝ E)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q (fun s => metricTensorField ((S n).base.metric s)
            ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q (fun s => metricTensorField (G.base.metric s)
            ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j)
              ((extChartAt I p).symm z))) y‖ ≤ ε := by
  let D' := RealTimeInterval.closed a b (hac.trans hcb).le
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨N, hN⟩ := eventually_atTop.1 hslab
  let Y (i : ℕ) := (S (N + i)).timeRestrict D'
  let Z := G.timeRestrict D'
  have hY (i : ℕ) : IsSolutionOn (Y i) := by
    obtain ⟨hSol, hcar, hreg⟩ := hN (N + i) (Nat.le_add_right N i)
    exact isSolutionOn_timeRestrict hSol hcar hreg
  have hZ : IsSolutionOn Z := isSolutionOn_timeRestrict hG hGcar hGreg
  have hsp (K' : Set M) (hK' : IsCompact K') (k : ℕ) (d : ℝ) (hd : 0 < d) :
      ∃ J : ℕ, ∀ i ≥ J, ∀ s ∈ Icc c b,
        metricDerivNormSupOn K' k ((Y i).base.metric s) (Z.base.metric s) R < d := by
    obtain ⟨J, hJ⟩ := hspatial K' hK' k d hd
    exact ⟨J, fun i hi s hs => hJ (N + i) (by omega) s hs⟩
  obtain ⟨J, hJ⟩ := uniform_ordinary_metric_jets_of_metric_convergence_on_closed_interval
    Y hY Z hZ hac hcb rfl Subset.rfl isCompact_Icc Subset.rfl p
    (isOpen_extChartAt_target (I := I) p) Subset.rfl R hsp hK hKt r q slots ε hε
  refine ⟨N + J, ?_⟩
  intro n hn t ht y hy
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  exact hJ i (by omega) t ht y hy
-- End of mixed_convergence_on_eventual_window

end RicciFlow.SpatialToSpacetime
