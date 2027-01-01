/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lipschitz
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.Probability.Kernel.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward heat flows and their initial-value problem

The definition retains rowwise integrability. Bounded measurable initial
data produce an actual unique flow. Pairing theorems state the integrability
hypothesis at the earlier time explicitly.
-/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A forward heat flow satisfies integrability against every transition row and the exact
reproduction law. -/
structure HeatFlow (F : MetricFlow.{u} I) where
  /-- The real-valued function at each time. -/
  value : ∀ t, F.Slice t → ℝ
  /-- Every earlier function is integrable against every later transition row. -/
  integrable : ∀ (s t : I) (hst : s ≤ t) (x : F.Slice t),
    Integrable (value s) (F.kernel s t hst x)
  /-- Later values are obtained by kernel integration of earlier values. -/
  reproduction : ∀ (s t : I) (hst : s ≤ t) (x : F.Slice t),
    value t x = ∫ y, value s y ∂F.kernel s t hst x
/-- Forward heat flows with equal slice functions are equal. -/
theorem HeatFlow.ext (F : MetricFlow.{u} I) {u v : F.HeatFlow}
    (h : ∀ t, u.value t = v.value t) : u = v := by
  cases u with
  | mk a ha hpa =>
    cases v with
    | mk b hb hpb =>
      have hab : a = b := funext h
      cases hab
      rfl
/-- Construct the heat flow from bounded measurable data at a least time. -/
noncomputable def heatFlowOfInitial (F : MetricFlow.{u} I) (s : I)
    (hs : ∀ t : I, s ≤ t) (u : F.Slice s → ℝ) (hu : Measurable u)
    (C : ℝ) (hb : ∀ x, ‖u x‖ ≤ C) : F.HeatFlow where
  value t x := ∫ y, u y ∂F.kernel s t (hs t) x
  integrable t r htr x := by
    apply Integrable.of_bound hu.stronglyMeasurable.integral_kernel.aestronglyMeasurable C
    filter_upwards [] with y
    simpa using norm_integral_le_of_norm_le_const (μ := F.kernel s t (hs t) y)
      (Filter.Eventually.of_forall hb)
  reproduction t r htr x := by
    change (∫ y, u y ∂F.kernel s r (hs r) x) =
      ∫ z, (∫ y, u y ∂F.kernel s t (hs t) z) ∂F.kernel t r htr x
    rw [← F.kernel_comp s t r (hs t) htr]
    apply Kernel.integral_comp
    rw [F.kernel_comp]
    exact Integrable.of_bound hu.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
/-- The constructed forward heat flow attains the prescribed initial data. -/
theorem heatFlowOfInitial_initial (F : MetricFlow.{u} I) (s : I)
    (hs : ∀ t : I, s ≤ t) (u : F.Slice s → ℝ) (hu : Measurable u)
    (C : ℝ) (hb : ∀ x, ‖u x‖ ≤ C) :
    (heatFlowOfInitial F s hs u hu C hb).value s = u := by
  funext x
  change (∫ y, u y ∂F.kernel s s (hs s) x) = u x
  rw [F.kernel_refl,Kernel.id_apply]
  simp
/-- Any forward heat flow with the prescribed initial data equals the constructed one. -/
theorem HeatFlow.eq_ofInitial (F : MetricFlow.{u} I) (s : I)
    (hs : ∀ t : I, s ≤ t) (u : F.Slice s → ℝ) (hu : Measurable u)
    (C : ℝ) (hb : ∀ x, ‖u x‖ ≤ C) (v : F.HeatFlow) (hv : v.value s = u) :
    v = heatFlowOfInitial F s hs u hu C hb := by
  apply HeatFlow.ext F
  intro t
  funext x
  rw [v.reproduction s t (hs t) x,hv]
  rfl
/-- Bounded measurable data at a least time determine a unique heat flow: journal
Proposition 3.10. -/
theorem existsUnique_heatFlow (F : MetricFlow.{u} I) (s : I)
    (hs : ∀ t : I, s ≤ t) (u : F.Slice s → ℝ) (hu : Measurable u)
    (C : ℝ) (hb : ∀ x, ‖u x‖ ≤ C) :
    ∃! v : F.HeatFlow, v.value s = u :=
  ⟨heatFlowOfInitial F s hs u hu C hb,heatFlowOfInitial_initial F s hs u hu C hb,
    fun v hv => HeatFlow.eq_ofInitial F s hs u hu C hb v hv⟩
/-- A heat flow preserves the Lipschitz constant of an earlier slice function. -/
theorem HeatFlow.lipschitzWith_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {L : NNReal} (hu : LipschitzWith L (u.value s)) :
    LipschitzWith L (u.value t) := by
  have h := F.lipschitzWith_heat s t hst (u.value s) hu (u.integrable s t hst)
  simpa only [← u.reproduction s t hst] using h
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Every finite real linear combination of heat flows is a heat flow. -/
noncomputable def HeatFlow.linearCombination (F : MetricFlow.{u} I) {ι : Type*}
    (S : Finset ι) (a : ι → ℝ) (u : ι → F.HeatFlow) : F.HeatFlow where
  value t x := ∑ i ∈ S, a i * (u i).value t x
  integrable s t hst x := integrable_finsetSum S
    (fun i _ => ((u i).integrable s t hst x).const_mul (a i))
  reproduction s t hst x := by
    rw [integral_finsetSum _ (fun i _ => ((u i).integrable s t hst x).const_mul (a i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,(u i).reproduction s t hst x]
/-- An upper bound for a heat flow persists forward in time. -/
theorem HeatFlow.le_of_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ x, u.value s x ≤ a) (y : F.Slice t) :
    u.value t y ≤ a := by
  rw [u.reproduction s t hst y]
  calc
    _ ≤ ∫ _, a ∂F.kernel s t hst y :=
      integral_mono (u.integrable s t hst y) (integrable_const _) h
    _ = a := by simp
/-- A lower bound for a heat flow persists forward in time. -/
theorem HeatFlow.ge_of_ge (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s ≤ t) {a : ℝ} (h : ∀ x, a ≤ u.value s x) (y : F.Slice t) :
    a ≤ u.value t y := by
  rw [u.reproduction s t hst y]
  calc
    a = ∫ _, a ∂F.kernel s t hst y := by simp
    _ ≤ _ := integral_mono (integrable_const _) (u.integrable s t hst y) h
/-- The heat/conjugate-heat pairing is conserved when the earlier slice function is
integrable against the earlier conjugate measure. -/
theorem HeatFlow.integral_eq_of_integrable (F : MetricFlow.{u} I)
    (u : F.HeatFlow) (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t)
    (hi : Integrable (u.value s) (μ.probability s : Measure (F.Slice s))) :
    (∫ x, u.value t x ∂(μ.probability t : Measure (F.Slice t))) =
      ∫ y, u.value s y ∂(μ.probability s : Measure (F.Slice s)) := by
  have hi' := hi
  rw [μ.reproduction s t hst] at hi'
  rw [μ.reproduction s t hst,Measure.integral_kernel_comp _ _ _ hi']
  simp only [← u.reproduction s t hst]
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Integrability of a heat flow against a conjugate flow propagates forward from an
integrable earlier slice. -/
theorem HeatFlow.integrable_forward (F : MetricFlow.{u} I)
    (u : F.HeatFlow) (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t)
    (hi : Integrable (u.value s) (μ.probability s : Measure (F.Slice s))) :
    Integrable (u.value t) (μ.probability t : Measure (F.Slice t)) := by
  rw [μ.reproduction s t hst,Measure.comp_eq_comp_const_apply] at hi
  have hh := hi.integral_comp
  simpa only [Kernel.const_apply,← u.reproduction s t hst] using hh
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Positive-time heat evolution of bounded measurable data is continuous, using a positive
norm bound. -/
theorem continuous_heat_of_pos_bound (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) (u : F.Slice s → ℝ) (hu : Measurable u)
    {C : ℝ} (hC : 0 < C) (hb : ∀ x, ‖u x‖ ≤ C) :
    Continuous (fun x => ∫ y, u y ∂F.kernel s t hst.le x) := by
  let v : F.Slice s → ℝ := fun y => (u y + C) / (2*C)
  have hvmeas : Measurable v := by fun_prop
  have hvbound (y : F.Slice s) : v y ∈ Icc (0 : ℝ) 1 := by
    have hy := abs_le.mp (by simpa only [Real.norm_eq_abs] using hb y)
    dsimp [v]
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · apply (div_le_one (by positivity : 0 < 2*C)).mpr
      linarith
  have hcont := F.continuous_heat_of_unitInterval s t hst v hvmeas hvbound
  have heq (x : F.Slice t) :
      (∫ y, u y ∂F.kernel s t hst.le x) =
        (2*C)*(∫ y, v y ∂F.kernel s t hst.le x) - C := by
    have hi : Integrable v (F.kernel s t hst.le x) :=
      Integrable.of_bound hvmeas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun y => by
          simpa only [Real.norm_eq_abs,abs_of_nonneg (hvbound y).1] using (hvbound y).2))
    calc
      _ = ∫ y, ((2*C)*v y - C) ∂F.kernel s t hst.le x := by
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp [v]
        field_simp
        ring
      _ = _ := by
        rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul]
        simp
  have heqfun : (fun x => ∫ y, u y ∂F.kernel s t hst.le x) =
      (fun x => (2*C)*(∫ y, v y ∂F.kernel s t hst.le x) - C) := funext heq
  rw [heqfun]
  exact (hcont.const_mul (2*C)).sub continuous_const
/-- Positive-time heat evolution of any bounded measurable real function is continuous. -/
theorem continuous_heat_of_bounded (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) (u : F.Slice s → ℝ) (hu : Measurable u)
    (C : ℝ) (hb : ∀ x, ‖u x‖ ≤ C) :
    Continuous (fun x => ∫ y, u y ∂F.kernel s t hst.le x) := by
  apply continuous_heat_of_pos_bound F s t hst u hu
    (C := |C|+1) (by positivity)
  intro x
  exact (hb x).trans ((le_abs_self C).trans (le_add_of_nonneg_right (by norm_num)))
end Bamler.MetricFlow
