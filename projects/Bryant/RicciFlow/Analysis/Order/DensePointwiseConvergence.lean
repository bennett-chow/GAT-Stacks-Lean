/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
/-! # Pointwise convergence from dense tests and an ordered modulus -/
open Set Filter TopologicalSpace
open scoped Topology
namespace Filter
/-- On an interval, a common one-sided modulus upgrades convergence on a dense
set containing retained endpoints and every discontinuity of the target to convergence
at every original point. No monotonicity of the modulus or continuity of the sequence
is assumed. -/
theorem tendsto_pointwise_of_dense_of_order_modulus
    {I : Set ℝ} [OrdConnected I] (f : ℕ → I → ℝ) (D : I → ℝ)
    (ω : ℝ → ℝ) (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ n, ∀ s t : I, s ≤ t → f n s ≤ f n t + ω ((t : ℝ) - s))
    {S : Set I} (hdense : Dense S)
    (hbot : ∀ t : I, IsBot t → t ∈ S) (htop : ∀ t : I, IsTop t → t ∈ S)
    (hdisc : ∀ t : I, ¬ ContinuousAt D t → t ∈ S)
    (hlim : ∀ t ∈ S, Tendsto (fun n => f n t) atTop (𝓝 (D t))) :
    ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (D t)) := by
  intro t
  by_cases ht : t ∈ S
  · exact hlim t ht
  have hc : ContinuousAt D t := by
    by_contra h
    exact ht (hdisc t h)
  have hnb : ¬ IsBot t := fun h => ht (hbot t h)
  have hnt : ¬ IsTop t := fun h => ht (htop t h)
  obtain ⟨a,ha⟩ : ∃ a : I, a < t := by
    simpa only [IsBot,not_forall,not_le] using hnb
  obtain ⟨b,hb⟩ : ∃ b : I, t < b := by
    simpa only [IsTop,not_forall,not_le] using hnt
  obtain ⟨u,_,hu,hut⟩ := hdense.exists_seq_strictMono_tendsto_of_lt ha
  obtain ⟨v,_,hv,hvt⟩ := hdense.exists_seq_strictAnti_tendsto_of_lt hb
  have huval := continuous_subtype_val.tendsto t |>.comp hut
  have hvval := continuous_subtype_val.tendsto t |>.comp hvt
  have hwu : Tendsto (fun j => ω ((t : ℝ) - u j)) atTop (𝓝 0) := by
    have hz : Tendsto (fun j => (t : ℝ) - u j) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_self] using (tendsto_const_nhds (x := (t : ℝ))).sub huval
    simpa only [Function.comp_def,hω0] using hω.tendsto.comp hz
  have hwv : Tendsto (fun j => ω ((v j : ℝ) - t)) atTop (𝓝 0) := by
    have hz : Tendsto (fun j => (v j : ℝ) - t) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_self] using hvval.sub (tendsto_const_nhds (x := (t : ℝ)))
    simpa only [Function.comp_def,hω0] using hω.tendsto.comp hz
  have hlo : Tendsto (fun j => D (u j) - ω ((t : ℝ) - u j)) atTop (𝓝 (D t)) := by
    simpa only [Function.comp_def,sub_zero] using (hc.tendsto.comp hut).sub hwu
  have hup : Tendsto (fun j => D (v j) + ω ((v j : ℝ) - t)) atTop (𝓝 (D t)) := by
    simpa only [Function.comp_def,add_zero] using (hc.tendsto.comp hvt).add hwv
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨j,hj⟩ := ((tendsto_order.mp hlo).1 x hx).exists
    have hlj := (hlim (u j) (hu j).2).sub_const (ω ((t : ℝ) - u j))
    filter_upwards [(tendsto_order.mp hlj).1 x hj] with n hn
    have hm := hmod n (u j) t (hu j).1.2.le
    linarith
  · intro x hx
    obtain ⟨j,hj⟩ := ((tendsto_order.mp hup).2 x hx).exists
    have hlj := (hlim (v j) (hv j).2).add_const (ω ((v j : ℝ) - t))
    filter_upwards [(tendsto_order.mp hlj).2 x hj] with n hn
    exact (hmod n t (v j) (hv j).1.1.le).trans_lt hn
end Filter
