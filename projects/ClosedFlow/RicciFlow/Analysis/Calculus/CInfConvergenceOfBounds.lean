/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Compactness.EventuallyBounded

/-! # Derivative bounds and pointwise convergence give `C^∞` convergence

`mapCInfConvergenceOnCompacts_of_bounds`: on an open set `U` of a finite-dimensional space, a
sequence of maps that is eventually smooth near every compact set, has every derivative
eventually bounded on every compact set, and converges pointwise to a smooth map `g`, converges
to `g` in `C^∞` on compacta. Proof: otherwise a subsequence stays `ε`-far in some `C^p` norm on a
compact `K`; Arzelà–Ascoli (`exists_cInf_subseq_on_of_eventually_bdd`) on an open `O ⊇ K` with
compact closure in `U` gives a further subsequence converging in `C^∞` on compacta of `O`, whose
limit is `g` on `O` by the pointwise limit; this contradicts the choice of the subsequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Bounds plus pointwise convergence give `C^∞` convergence.** If `f_k` is eventually smooth
near each compact subset of the open set `U`, every derivative of `f_k` is eventually bounded on
each compact subset of `U`, and `f_k → g` pointwise on `U` with `g` smooth on `U`, then `f_k → g`
in `C^∞` on compacta of `U` (Arzelà–Ascoli and uniqueness of limits). -/
theorem mapCInfConvergenceOnCompacts_of_bounds {U : Set E} (hU : IsOpen U) {f : ℕ → E → F}
    {g : E → F}
    (hsm : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (f k) z)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (f k) z‖ ≤ C)
    (h0 : ∀ z ∈ U, Tendsto (fun k => f k z) atTop (𝓝 (g z))) :
    MapCInfConvergenceOnCompacts U f g := by
  intro K hK hKU p
  by_contra hcon
  unfold MapCPConvergenceOn at hcon
  push Not at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  obtain ⟨O, hO, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsm _ hOU hOc)
  have hfreq : ∃ᶠ k in atTop, N ≤ k ∧
      ∃ r, r ≤ p ∧ ∃ x ∈ K, ε < mapDerivNorm r (f k) g x := by
    rw [frequently_atTop]
    intro k0
    obtain ⟨k, hk, r, hr, x, hx, hlt⟩ := hbad (max k0 N)
    exact ⟨k, le_of_max_le_left hk, le_of_max_le_right hk, r, hr, x, hx, hlt⟩
  obtain ⟨ν, hν, hνP⟩ := extraction_of_frequently_atTop hfreq
  have hsmν : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f (ν j)) O := fun j z hz =>
    ((hN (ν j) (hνP j).1) z (subset_closure hz)).contDiffWithinAt
  have hbν : ∀ r : ℕ, ∀ L : Set E, IsCompact L → L ⊆ O →
      ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ L, ‖iteratedFDeriv ℝ r (f (ν j)) x‖ ≤ C := by
    intro r L hL hLO
    obtain ⟨C, hC⟩ := hb L (hLO.trans (subset_closure.trans hOU)) hL r
    exact ⟨C, hν.tendsto_atTop.eventually hC⟩
  obtain ⟨μ, h, hμ, -, hconv⟩ :=
    exists_cInf_subseq_on_of_eventually_bdd hO (fun j => f (ν j)) hsmν hbν
  have hlim : ∀ z ∈ O, h z = g z := by
    intro z hz
    have h1 := tendsto_of_cInf hconv hz
    have h2 := (h0 z (hOU (subset_closure hz))).comp (hν.comp hμ).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  obtain ⟨k0, hk0⟩ := hconv K hK hKO p ε hε
  obtain ⟨-, r, hr, x, hx, hlt⟩ := hνP (μ k0)
  have hle : mapDerivNorm r (f (ν (μ k0))) h x ≤ ε := hk0 k0 le_rfl r hr x hx
  have heq : (fun y => f (ν (μ k0)) y - h y) =ᶠ[𝓝 x] (fun y => f (ν (μ k0)) y - g y) := by
    filter_upwards [hO.mem_nhds (hKO hx)] with y hy
    rw [hlim y hy]
  have hnorm : mapDerivNorm r (f (ν (μ k0))) h x = mapDerivNorm r (f (ν (μ k0))) g x := by
    unfold mapDerivNorm
    rw [(heq.iteratedFDeriv ℝ r).eq_of_nhds]
  rw [hnorm] at hle
  linarith

end RicciFlow.Analysis
