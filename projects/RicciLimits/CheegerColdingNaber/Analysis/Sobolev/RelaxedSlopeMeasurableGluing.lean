/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeClosedGluing
import CheegerColdingNaber.MeasureTheory.ClosedApproximation

/-! Measurable selectors of relaxed slopes on compact finite Borel spaces. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Two relaxed slopes of the same function can be selected on any measurable
set and its complement, with the selected L2 class fixed almost everywhere. -/
theorem IsRelaxedSlope.piecewise {μ : Measure X} [IsFiniteMeasure μ]
    {f g h : Lp ℝ 2 μ} (hfg : IsRelaxedSlope μ f g) (hfh : IsRelaxedSlope μ f h)
    {s : Set X} (hs : MeasurableSet s) (z : Lp ℝ 2 μ)
    (hz : z =ᵐ[μ] fun x => s.indicator g x + sᶜ.indicator h x) : IsRelaxedSlope μ f z := by
  classical
  obtain ⟨K, hKc, hKm, hKs, hcover⟩ := hs.exists_monotone_isClosed_ae_cover (measure_ne_top μ s)
  let F (i : ℕ) (x : X) : ℝ := (K i).indicator g x + (K i)ᶜ.indicator h x
  have hF (i : ℕ) : MemLp (F i) 2 μ :=
    ((Lp.memLp g).indicator (hKc i).measurableSet).add
      ((Lp.memLp h).indicator (hKc i).measurableSet.compl)
  let v (i : ℕ) : Lp ℝ 2 μ := (hF i).toLp (F i)
  have hv (i : ℕ) : IsRelaxedSlope μ f (v i) :=
    hfg.piecewise_isClosed hfh (hKc i) (v i) (hF i).coeFn_toLp
  have ht : Tendsto v atTop (𝓝 z) := by
    apply Lp.tendsto_of_dominated_convergence ((Lp.memLp g).add (Lp.memLp h))
    · intro i
      filter_upwards [(hF i).coeFn_toLp, hfg.ae_nonneg, hfh.ae_nonneg] with x hx hg hh
      rw [hx]
      change ‖(K i).indicator g x + (K i)ᶜ.indicator h x‖ ≤ g x + h x
      by_cases hmem : x ∈ K i
      · simpa [hmem, Real.norm_eq_abs, abs_of_nonneg hg] using
          (le_add_of_nonneg_right hh : g x ≤ g x + h x)
      · simpa [hmem, Real.norm_eq_abs, abs_of_nonneg hh] using
          (le_add_of_nonneg_left hg : h x ≤ g x + h x)
    · filter_upwards [ae_all_iff.mpr (fun i => (hF i).coeFn_toLp), hcover, hz] with x hx hc hz'
      rw [hz']
      by_cases hmem : x ∈ s
      · obtain ⟨n, hn⟩ := mem_iUnion.mp (hc.mp hmem)
        simp only [indicator_of_mem hmem,
          indicator_of_notMem (notMem_compl_iff.mpr hmem), add_zero]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop n] with i hi
        have hxi : x ∈ K i := hKm hi hn
        change _ = v i x
        rw [show v i x = F i x from hx i]
        simp only [F, indicator_of_mem hxi,
          indicator_of_notMem (notMem_compl_iff.mpr hxi), add_zero]
      · simp only [indicator_of_notMem hmem, indicator_of_mem (mem_compl hmem), zero_add]
        apply tendsto_const_nhds.congr'
        apply Eventually.of_forall
        intro i
        have hxi : x ∉ K i := fun hi => hmem (hKs i hi)
        change _ = v i x
        rw [show v i x = F i x from hx i]
        simp only [F, indicator_of_notMem hxi, indicator_of_mem (mem_compl hxi), zero_add]
  exact (isClosed_convex_relaxedSlopes μ f).1.mem_of_tendsto ht (Eventually.of_forall hv)
end MeasureTheory
