/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartRegularDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartLogConvergence

/-! # Local convergence of the logarithmic conjugate-heat densities

The logarithmic density in the source and limit charts has smooth compact
convergence at all orders. The spatially constant normalization in Perelman's
potential leaves its spatial gradient and Hessian determined by these jets.
-/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- The original logarithmic heat densities converge in the same compact smooth
topology as the densities themselves, in space and time and before the terminal
slice. The positivity and smoothness are derived from the heat equations. -/
theorem ConvergenceChart.log_nonterminalDensity_tendsto (hS : Setting P C J H)
    (K : ConvergenceChart P C J) :
    let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun n z => Real.log (pullFun (K.chart n) (K.toCarrier n) (v (some n)) z))
      (fun z => Real.log (pullFun K.lim id (v none) z)) := by
  apply (K.nonterminalDensity_tendsto hS).log (isOpen_interior.preimage continuous_fst)
  · exact fun z hz => (K.lim.contMDiffAt_pullFun_nonterminalDensity (hS.ordConnected_times none)
      (P none).conjugate hz).contMDiffWithinAt
  · exact fun z hz => K.lim.pullFun_nonterminalDensity_pos (P none) (hS.ordConnected_times none) hz
  · filter_upwards [K.eventually_embedding] with n hn
    let σ := fun z : ℝ × K.lim.Carrier => (z.1,K.toCarrier n z.2)
    have hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 K.lim.dim)) (𝓘(ℝ, ℝ).prod (𝓡 (K.chart n).dim)) ∞ σ :=
      contMDiff_fst.prodMk (hn.2.2.contMDiff.comp contMDiff_snd)
    constructor
    · intro z hz
      have ht : (σ z).1 ∈ interior (K.chart n).times := interior_mono hn.1 hz
      exact (((K.chart n).contMDiffAt_pullFun_nonterminalDensity (hS.ordConnected_times (some n))
        (P (some n)).conjugate ht).comp z (hσ.contMDiffAt)).contMDiffWithinAt
    · intro z hz
      have ht : (σ z).1 ∈ interior (K.chart n).times := interior_mono hn.1 hz
      exact (K.chart n).pullFun_nonterminalDensity_pos (P (some n))
        (hS.ordConnected_times (some n)) ht

end Bamler.MetricFlow.SmoothConvergence
