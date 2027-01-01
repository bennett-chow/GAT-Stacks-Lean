/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Agreement of the signed limit on overlaps of the prescribed atlas

Apply point convergence twice to the very same sequence of stage points.
In the second chart their representatives may move. Locally uniform
convergence and continuity allow evaluation at those moving points.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Locally uniform limits of an actual scalar field on the original closed rows
have the same value wherever two native limit charts meet. -/
theorem closedLine_signed_limits_eq_on_chart_overlap (K H : ConvergenceChart P C J)
    (F : ∀ n : ℕ, (P (some n)).flow.SpaceTime → ℝ) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (p : K.lim.Carrier) (q : H.lim.Carrier) (t : ℝ) (ht : t ∈ K.lim.times) (ht' : t ∈ H.lim.times)
    (heq : K.lim.toSpaceTime (p, ⟨t, ht⟩) = H.lim.toSpaceTime (q, ⟨t, ht'⟩))
    {U : Set (ℝ × H.lim.Carrier)} (hU : IsOpen U) (hq : (t,q) ∈ U)
    (a : ℝ) (b : ℝ × H.lim.Carrier → ℝ) (hb : ContinuousWithinAt b U (t,q))
    (ha : Tendsto (fun n => pullFun (K.chart (σ n)) (K.toCarrier (σ n)) (F (σ n)) (t,p))
      atTop (𝓝 a))
    (hb' : TendstoLocallyUniformlyOn
      (fun n => pullFun (H.chart (σ n)) (H.toCarrier (σ n)) (F (σ n))) b atTop U) :
    a = b (t,q) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually K.eventually_embedding)
  let r (k : ℕ) := k+N
  have hr : StrictMono r := fun _ _ h => Nat.add_lt_add_right h N
  let κ := σ ∘ r
  have hκ := hσ.comp hr
  have htK (k : ℕ) : t ∈ (K.chart (κ k)).times := (hN _ (Nat.le_add_left N k)).1 ht
  let xs (k : ℕ) : (P (some (κ k))).flow.SpaceTime :=
    (K.chart (κ k)).toSpaceTime (K.toCarrier (κ k) p, ⟨t, htK k⟩)
  have hz := (K.converges_iff κ hκ p ⟨t, ht⟩ xs).mpr
    ⟨fun _ => (p,t), Eventually.of_forall fun k => ⟨htK k, ht, rfl⟩, tendsto_const_nhds⟩
  rw [heq] at hz
  obtain ⟨z, hrep, hzt⟩ := (H.converges_iff κ hκ q ⟨t, ht'⟩ xs).mp hz
  have hswap : Tendsto (fun k => ((z k).2, (z k).1)) atTop (𝓝 (t,q)) :=
    hzt.snd_nhds.prodMk_nhds hzt.fst_nhds
  have hrow : Tendsto (fun k => F (κ k) (xs k)) atTop (𝓝 a) := by
    apply (ha.comp hr.tendsto_atTop).congr'
    exact Eventually.of_forall fun k => by
      change pullFun (K.chart (κ k)) (K.toCarrier (κ k)) (F (κ k)) (t,p) = _
      simp only [SmoothConvergence.pullFun, dite_eq_left (htK k), xs]
  have hlim : TendstoLocallyUniformlyOn
      (fun k => pullFun (H.chart (κ k)) (H.toCarrier (κ k)) (F (κ k))) b atTop U := by
    intro V hV y hy
    obtain ⟨O, hO, hmem⟩ := hb' V hV y hy
    exact ⟨O, hO, hr.tendsto_atTop.eventually hmem⟩
  have hsecond := hlim.tendsto_comp hb hq ((hU.nhdsWithin_eq hq).symm ▸ hswap)
  apply tendsto_nhds_unique hrow
  apply hsecond.congr'
  filter_upwards [hrep] with k hk
  obtain ⟨hk, _, hxs⟩ := hk
  simp only [SmoothConvergence.pullFun, dite_eq_left hk, hxs]

end RicciFlow.VolumeDichotomy
