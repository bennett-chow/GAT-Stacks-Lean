/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalDensityClosed

/-! # Lower bounds of the row pole densities pass to the limit (the `L3` bridge)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (l.4768–4870), the
step "the lower bound of `v_i` passes to `v^∞`"; Bamler II, Theorem 9.21 (chartwise `C^∞`
convergence of the conjugate heat kernels, here `limitRowGlueLocalDensity`).

`lrws_le_limitRowStarDensity_of_eventually`: for an atlas member `K` of the window family along
`τ`, a regular chart `c` of `R` with a chart `c'` of its carrier, and a point `q` of the region
`lrstChartRegion₀ c c' W_K`, if the row pole kernels read at `q` are eventually `≥ c₀`, then
`c₀ ≤ v^∞` at `c(c'⁻¹ q₂, q₁)`, where `v^∞ = limitRowStarDensity`. The proof evaluates the
`C⁰` part of `limitRowGlueLocalDensity` on the compact set `{q}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
/-- **The `L3` bridge: lower bounds of the row pole kernels pass to `v^∞`** (Bamler III, proof
of `Lem_tdrrm`; `limitRowGlueLocalDensity` on `{q}`). -/
theorem lrws_le_limitRowStarDensity_of_eventually [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    (c : R.flow.RegularChart) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq : q ∈ lrstChartRegion₀ c c' (lrglChartDom K))
    {c₀ : ℝ}
    (hlow : ∀ᶠ k in atTop, c₀ ≤ if h : q.1 ∈ c.times then
        (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T
          (lrstSliceRead (lrglMap K k) c c' q.1 h q.2) ((Z (φ (τ k + M))).T + q.1)
      else 0) :
    c₀ ≤ lrstChartFun c (limitRowStarDensity R hZ.2.1) q.1 (c'.symm q.2) := by
  have hd := limitRowGlueLocalDensity E Y Z hlim φ R C hZ a M hlt hS τ hτ K c c' hc' {q}
    isCompact_singleton (singleton_subset_iff.2 hq) 0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k₀, hk₀⟩ := hd ε hε
  obtain ⟨k, hkq, hk⟩ := (hlow.and (eventually_ge_atTop k₀)).exists
  have h0 := hk₀ k hk 0 le_rfl q rfl
  rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  linarith [le_abs_self (((fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
    if h : q.1 ∈ c.times then
      (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T
        (lrstSliceRead (lrglMap K k) c c' q.1 h q.2) ((Z (φ (τ k + M))).T + q.1)
    else 0) q) - lrstChartFun c (limitRowStarDensity R hZ.2.1) q.1 (c'.symm q.2))]

end RicciFlow.Bamler.Structure
