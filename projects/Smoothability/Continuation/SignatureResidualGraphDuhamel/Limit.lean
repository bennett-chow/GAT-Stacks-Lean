import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! Passing from positive lower endpoints to a pointwise estimate at one fixed heat time. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Smoothability

/-- The graph correction bound on [ε,t+ε] passes to the limit against a fixed heat
evaluation L. Here j includes smooth sections, e evaluates them, and R² is the actual
graph realization in applications. Only the initial columns vary in the limit of L. -/
theorem norm_sub_le_of_shifted_graph_correction_limit
    {V X Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : V →ₗ[ℝ] X) (e : V →ₗ[ℝ] Y) (S : ℝ → X →L[ℝ] X) (R : X →L[ℝ] X)
    (P : ℝ → V) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (L : X →L[ℝ] Y) (y : Y) {C K : ℝ} (hK : 0 ≤ K)
    (hLift : ∀ f, ∃ v, j v = S t f)
    (hL : ∀ f v, j v = S t f → e v = L f)
    (hR : ∀ z v, j v = (R ^ 2) z → ‖e v‖ ≤ K * ‖z‖)
    (hcor : ∀ ε s : ℝ, 0 < ε → ε ≤ s → s ≤ 1 → ∃ z,
      (R ^ 2) z = S (s - ε) (j (P ε)) - j (P s) ∧ ‖z‖ ≤ C * (s - ε))
    (hlim : Tendsto (fun ε => L (j (P ε))) (𝓝[>] (0 : ℝ)) (𝓝 y))
    (hP : ContinuousAt (fun s => e (P s)) t) :
    ‖y - e (P t)‖ ≤ K * (C * t) := by
  have hshift : Tendsto (fun ε : ℝ => t + ε) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous (fun ε : ℝ => t + ε) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖L (j (P ε)) - e (P (t + ε))‖ ≤ K * (C * t) := by
    filter_upwards [self_mem_nhdsWithin, hshift.eventually_lt_const ht1] with ε hε hsum
    have hpos : 0 < ε := hε
    obtain ⟨z, hz, hnorm⟩ := hcor ε (t + ε) hpos (by linarith) hsum.le
    rw [add_sub_cancel_right] at hz hnorm
    obtain ⟨v, hv⟩ := hLift (j (P ε))
    have hev : j (v - P (t + ε)) = (R ^ 2) z := by rw [map_sub, hv, hz]
    calc
      _ = ‖e (v - P (t + ε))‖ := by rw [map_sub, hL _ _ hv]
      _ ≤ K * ‖z‖ := hR z _ hev
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hK
  exact le_of_tendsto ((hlim.sub (hP.tendsto.comp hshift)).norm) hb

end Smoothability
