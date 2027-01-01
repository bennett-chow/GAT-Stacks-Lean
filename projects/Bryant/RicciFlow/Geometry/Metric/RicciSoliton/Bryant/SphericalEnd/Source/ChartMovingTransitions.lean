/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Transition between regular tangent charts at varying times -/
noncomputable section
open Set Filter Topology
open scoped Topology ENNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- At overlapping limit coordinates, the same finite-stage spacetime points
have convergent coordinates in the second chart along any subsequence. The
stage times can vary and need not be retained in the correspondence. -/
theorem ConvergenceChart.exists_transition_at_moving_times (K L : ConvergenceChart P C J)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {t : ℝ} (hK : t ∈ K.lim.times) (hL : t ∈ L.lim.times)
    (p : K.lim.Carrier) (q : L.lim.Carrier)
    (hpq : K.lim.toSpaceTime (p, ⟨t, hK⟩) = L.lim.toSpaceTime (q, ⟨t, hL⟩))
    (zs : ∀ n, (P (some (κ n))).flow.SpaceTime) (ps : ℕ → K.lim.Carrier)
    (hps : Tendsto ps atTop (𝓝 p)) (ht : Tendsto (fun n => ((zs n).time : ℝ)) atTop (𝓝 t))
    (hrep : ∀ᶠ n in atTop, ∃ h : ((zs n).time : ℝ) ∈ (K.chart (κ n)).times,
      ((zs n).time : ℝ) ∈ K.lim.times ∧ (K.chart (κ n)).toSpaceTime
        (K.toCarrier (κ n) (ps n), ⟨(zs n).time, h⟩) = zs n) :
    ∃ qs : ℕ → L.lim.Carrier, Tendsto qs atTop (𝓝 q) ∧
      ∀ᶠ n in atTop, ∃ h : ((zs n).time : ℝ) ∈ (L.chart (κ n)).times,
        ((zs n).time : ℝ) ∈ L.lim.times ∧ (L.chart (κ n)).toSpaceTime
          (L.toCarrier (κ n) (qs n), ⟨(zs n).time, h⟩) = zs n := by
  have hC := (K.converges_iff κ hκ p ⟨t,hK⟩ zs).mpr
    ⟨fun n => (ps n,((zs n).time : ℝ)),hrep,hps.prodMk_nhds ht⟩
  rw [hpq] at hC
  obtain ⟨a,ha,hts⟩ := (L.converges_iff κ hκ q ⟨t,hL⟩ zs).mp hC
  refine ⟨fun n => (a n).1,(continuous_fst.tendsto _).comp hts,?_⟩
  filter_upwards [ha] with n hn
  obtain ⟨h,hl,he⟩ := hn
  have hs : (a n).2 = ((zs n).time : ℝ) := congrArg
    (fun z : (P (some (κ n))).flow.SpaceTime => (z.time : ℝ)) he
  obtain ⟨hr,hs'⟩ := hs ▸ And.intro h hl
  refine ⟨hr,hs',?_⟩
  have hsub : (⟨(a n).2,h⟩ : (L.chart (κ n)).times) = ⟨(zs n).time,hr⟩ := Subtype.ext hs
  rwa [← hsub]

end Bamler.MetricFlow.SmoothConvergence
