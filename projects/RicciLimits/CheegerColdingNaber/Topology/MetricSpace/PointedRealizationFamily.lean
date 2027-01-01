/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.HausdorffWitness
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Pointed normalization retained by actual uniform realization limits. -/
noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology

/-- Centered coordinate convergence produces an actual limiting basepoint
where every limiting coordinate vanishes, on one common subsequence. -/
theorem exists_pointed_subseq_of_centered_realization_limits
    {X : ℕ → Type*} {Z ι : Type*} [MetricSpace Z]
    (e : ∀ i, X i → Z) (o : ∀ i, X i)
    (himage : ∀ i, IsCompact (range (e i)))
    (S : NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) (S : Set Z)) atTop (𝓝 0))
    (u : ∀ i, ι → X i → ℝ) (F : ι → Z → ℝ)
    (hF : ∀ j, Continuous (F j)) (hzero : ∀ i j, u i j (o i) = 0)
    (hclose : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : X i, |u i j x - F j (e i x)| < ε) :
    ∃ O ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => e (φ i) (o (φ i))) atTop (𝓝 O) ∧
      (∀ j, F j O = 0) ∧
      ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : X (φ i), |u (φ i) j x - F j (e (φ i) x)| < ε := by
  let K (i : ℕ) : NonemptyCompacts Z :=
    ⟨⟨range (e i), himage i⟩, ⟨e i (o i), ⟨o i, rfl⟩⟩⟩
  have hK : Tendsto K atTop (𝓝 S) := tendsto_iff_dist_tendsto_zero.mpr hHaus
  obtain ⟨O, hO, φ, hφ, hpoint⟩ := NonemptyCompacts.exists_subseq_tendsto_of_mem
    hK (fun i => e i (o i)) (fun i => ⟨o i, rfl⟩)
  refine ⟨O, hO, φ, hφ, hpoint, ?_, ?_⟩
  · intro j
    have hz : Tendsto (fun i => F j (e i (o i))) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hclose j ε hε)
      refine ⟨N, fun i hi => ?_⟩
      simpa only [hzero, zero_sub, abs_neg, Real.dist_eq, sub_zero] using hN i hi (o i)
    exact tendsto_nhds_unique ((hF j).tendsto O |>.comp hpoint)
      (hz.comp hφ.tendsto_atTop)
  · intro j ε hε
    exact hφ.tendsto_atTop.eventually (hclose j ε hε)
