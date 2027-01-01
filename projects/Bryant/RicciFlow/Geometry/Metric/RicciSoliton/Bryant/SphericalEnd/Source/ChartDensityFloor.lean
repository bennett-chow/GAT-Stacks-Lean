/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartRegularDensity

/-! # A positive lower bound for the source weights on a regular chart slice

On a compact region of a regular limit chart at an interior time, the
distinguished density is strictly positive by the strong maximum principle.
Bamler II, Theorem 9.21(a), transfers one positive lower bound to every
sufficiently late source in the same chart coordinates.
-/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf borelSpace_borelOf
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- The distinguished densities on a compact spacetime region of a convergence
chart have a common strictly positive lower bound at the limit and eventually
along the original smooth stages. -/
theorem ConvergenceChart.exists_eventual_density_floor_on_compact (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {L : Set (ℝ × K.lim.Carrier)} (hL : IsCompact L)
    (hsub : L ⊆ {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}) :
    let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
    ∃ c : ℝ, 0 < c ∧ (∀ z ∈ L, c ≤ pullFun K.lim id (v none) z) ∧
      ∀ᶠ n in atTop, ∀ z ∈ L, c ≤ pullFun (K.chart n) (K.toCarrier n) (v (some n)) z := by
  dsimp only
  let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
  let f := pullFun K.lim id (v none)
  let fn := fun n => pullFun (K.chart n) (K.toCarrier n) (v (some n))
  by_cases hne : L.Nonempty
  · have hpos (z : ℝ × K.lim.Carrier) (hz : z ∈ L) : 0 < f z := by
      exact K.lim.pullFun_nonterminalDensity_pos (P none) (hS.ordConnected_times none) (hsub hz)
    have hcont : ContinuousOn f L := fun z hz =>
      (K.lim.contMDiffAt_pullFun_nonterminalDensity (hS.ordConnected_times none)
        (P none).conjugate (hsub hz)).continuousAt.continuousWithinAt
    obtain ⟨p,hp,hm⟩ := hL.exists_isMinOn hne hcont
    let c := f p / 2
    have hc : 0 < c := half_pos (hpos p hp)
    have hlow (q : ℝ × K.lim.Carrier) (hq : q ∈ L) : 2*c ≤ f q := by
      have h : f p ≤ f q := isMinOn_iff.mp hm q hq
      dsimp only [c]
      linarith
    refine ⟨c,hc,(fun q hq => by linarith [hlow q hq]),?_⟩
    have hl : TendstoLocallyUniformlyOn fn f atTop {z | z.1 ∈ interior K.lim.times} :=
      (K.nonterminalDensity_tendsto hS).1
    let : LocallyCompactSpace K.lim.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_interior.preimage continuous_fst)).mp hl L hsub hL
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu c hc] with n hn q hq
    have hd := hn q hq
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2, hlow q hq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨1,zero_lt_one,by simp,by simp⟩

/-- The lower bound specialized to a compact spatial set at one interior time. -/
theorem ConvergenceChart.exists_eventual_density_floor (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {t : ℝ} (ht : t ∈ interior K.lim.times)
    {L : Set K.lim.Carrier} (hL : IsCompact L) :
    let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
    ∃ c : ℝ, 0 < c ∧ (∀ p ∈ L, c ≤ pullFun K.lim id (v none) (t,p)) ∧
      ∀ᶠ n in atTop, ∀ p ∈ L, c ≤ pullFun (K.chart n) (K.toCarrier n) (v (some n)) (t,p) := by
  obtain ⟨c,hc,hf,hn⟩ := K.exists_eventual_density_floor_on_compact hS
    ((isCompact_singleton (x := t)).prod hL) (fun z hz => by
      change z.1 ∈ interior K.lim.times
      simpa only [mem_singleton_iff.mp hz.1] using ht)
  exact ⟨c,hc,(fun p hp => hf (t,p) ⟨rfl,hp⟩),hn.mono fun n hn p hp => hn (t,p) ⟨rfl,hp⟩⟩

end Bamler.MetricFlow.SmoothConvergence
