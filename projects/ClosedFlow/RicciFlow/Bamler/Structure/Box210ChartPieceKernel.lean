/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210ChartPieceMeasure

/-! # Theorem 9.21 (e) on a compact set at shifted times

Bamler II, Theorem 9.21 (e), chartwise (`ConvergenceChart.heatKernel_tendsto`), read at times
`t_k → s` with `s` interior to the limit chart times and `s < t(x_∞)`:
`ConvergenceChart.eventually_heatKernel_shifted` gives, for every compact `Q` of the chart manifold
and every `δ > 0`, for large `k`,
`|K_k(x_k; ψ_k(φ_∞(p, t_k))) - K_∞(x_∞; φ_∞(p, s))| < δ` for all `p ∈ Q` (in `pullFun` form).

Proof. The compact `[s - r, s + r] × Q` lies in the open domain of (e), so the locally uniform
convergence of (e) is uniform there; the limit `K_∞(x_∞; ·)` is continuous on that domain
(`contMDiffOn_regularPartHeatKernel`), hence `K_∞(φ_∞(p, t)) → K_∞(φ_∞(p, s))` uniformly for
`p ∈ Q` (`IsCompact.eventually_forall_of_forall_eventually`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Theorem 9.21 (e) on a compact set at shifted times.** See the module docstring. -/
theorem ConvergenceChart.eventually_heatKernel_shifted {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) (xInf : (P none).flow.SpaceTime)
    (xs : ∀ n, (P (some n)).flow.SpaceTime) (J₀ : Set ℝ)
    (hx : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J₀)
    {s : ℝ} (hs : s ∈ interior K.lim.times) (hsx : s < (xInf.time : ℝ)) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 s)) {Q : Set K.lim.Carrier} (hQ : IsCompact Q) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ p ∈ Q,
      |pullFun (K.chart k) (K.toCarrier k) ((P (some k)).flow.regularPartHeatKernel (xs k))
          (t k, p) - pullFun K.lim id ((P none).flow.regularPartHeatKernel xInf) (s, p)| < δ := by
  set S : Set (ℝ × K.lim.Carrier) :=
    {z | z.1 ∈ interior K.lim.times ∧ z.1 < (xInf.time : ℝ)} with hSdef
  set Fk := fun k => pullFun (K.chart k) (K.toCarrier k)
    ((P (some k)).flow.regularPartHeatKernel (xs k)) with hFk
  set F := pullFun K.lim id ((P none).flow.regularPartHeatKernel xInf) with hF
  have hconv := K.heatKernel_tendsto hS xInf xs J₀ hx
  -- a compact time window around `s` inside the domain
  have hOpen : IsOpen {r : ℝ | r ∈ interior K.lim.times ∧ r < (xInf.time : ℝ)} :=
    isOpen_interior.inter (isOpen_lt continuous_id continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOpen s ⟨hs, hsx⟩
  have hIcc : Icc (s - r / 2) (s + r / 2) ⊆
      {r : ℝ | r ∈ interior K.lim.times ∧ r < (xInf.time : ℝ)} := fun z hz => by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  set Q' : Set (ℝ × K.lim.Carrier) := Icc (s - r / 2) (s + r / 2) ×ˢ Q with hQ'
  have hQ'c : IsCompact Q' := isCompact_Icc.prod hQ
  have hQ'S : Q' ⊆ S := fun z hz => hIcc hz.1
  have hU : TendstoUniformlyOn Fk F atTop Q' :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ'c).1 (hconv.1.mono hQ'S)
  -- continuity of the limit on the domain
  have hIl : ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t := by
    rw [(P none).subset.antisymm (hS.fullyDefined none)]
    exact hS.leftOpen none
  have hcont : ContinuousOn F S := by
    have h := (contMDiffOn_regularPartHeatKernel (hS.ordConnected_times none) hIl K.lim
      xInf).continuousOn
    refine h.mono fun z hz => ⟨⟨K.lim.mem_openTimes_of_mem_nhds
      (mem_interior_iff_mem_nhds.1 hz.1), hz.2⟩, trivial⟩
  have hSo : IsOpen S := hOpen.preimage continuous_fst
  -- `F(t, p) → F(s, p)` uniformly on `Q`
  have hev : ∀ᶠ τ in 𝓝 s, ∀ p ∈ Q, |F (τ, p) - F (s, p)| < δ / 2 := by
    refine hQ.eventually_forall_of_forall_eventually fun p _ => ?_
    have hsp : (s, p) ∈ S := ⟨hs, hsx⟩
    have hc : ContinuousAt F (s, p) := hcont.continuousAt (hSo.mem_nhds hsp)
    have h1 : ∀ᶠ z in 𝓝 (s, p), |F z - F (s, p)| < δ / 4 := by
      have := hc.eventually (Metric.ball_mem_nhds (F (s, p)) (by positivity : 0 < δ / 4))
      exact this.mono fun z hz => by rwa [Real.dist_eq] at hz
    have hsnd : Tendsto (fun z : ℝ × K.lim.Carrier => (s, z.2)) (𝓝 (s, p)) (𝓝 (s, p)) :=
      (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
    filter_upwards [h1, hsnd.eventually h1]
    rintro ⟨a, b⟩ hz hz'
    have hz'' : |F (s, b) - F (s, p)| < δ / 4 := hz'
    calc |F (a, b) - F (s, b)| ≤ |F (a, b) - F (s, p)| + |F (s, b) - F (s, p)| := by
          rw [show F (a, b) - F (s, b) = (F (a, b) - F (s, p)) - (F (s, b) - F (s, p)) by ring]
          exact abs_sub _ _
      _ < δ / 4 + δ / 4 := add_lt_add hz hz''
      _ = δ / 2 := by ring
  have hIccmem : Icc (s - r / 2) (s + r / 2) ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [ht.eventually hev, ht.eventually hIccmem,
    Metric.tendstoUniformlyOn_iff.1 hU (δ / 2) (by positivity)] with k h1 h2 h3
  intro p hp
  have h3' := h3 (t k, p) ⟨h2, hp⟩
  rw [Real.dist_eq] at h3'
  calc |Fk k (t k, p) - F (s, p)| ≤ |F (t k, p) - Fk k (t k, p)| + |F (t k, p) - F (s, p)| := by
        rw [show Fk k (t k, p) - F (s, p) =
          -(F (t k, p) - Fk k (t k, p)) + (F (t k, p) - F (s, p)) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
    _ < δ / 2 + δ / 2 := add_lt_add h3' (h1 p hp)
    _ = δ := by ring

end RicciFlow.Bamler.Structure
