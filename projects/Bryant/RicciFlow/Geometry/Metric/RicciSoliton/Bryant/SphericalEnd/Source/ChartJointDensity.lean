/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-! # Joint smoothness of distinguished densities on interior charts

The local classical conjugate heat solution equals the canonical nonterminal
density. We retain its full joint smoothness in the local identification used
by the native proof of continuity in Bamler II, Theorem 9.24.
-/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow
universe u
attribute [local instance] borelOf borelSpace_borelOf
open SmoothConvergence

/-- The canonical chart density is a classical conjugate heat solution throughout
a neighborhood of each interior chart time. -/
theorem RegularChart.exists_isConjugateHeatOn_pullFun_nonterminalDensity
    {I' : Set ℝ} {F : MetricFlow.{u} I'} (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow)
    (φ : F.RegularChart) {s₀ : ℝ} (hz : s₀ ∈ interior φ.times) :
    ∃ a b : ℝ, s₀ ∈ Ioo a b ∧ IsConjugateHeatOn φ.metric a b
      (fun t y => SmoothConvergence.pullFun φ id (nonterminalDensity hI μ) (t,y)) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior s₀ hz
  have hJ : Ioo (s₀ - ε) (s₀ + ε) ⊆ φ.times := fun t ht => interior_subset (hsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))
  obtain ⟨v, hv0, hvμ, hvc⟩ := φ.conjugate _ hJ ordConnected_Ioo
    (fun s hs => ⟨(s + (s₀ + ε)) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      by linarith [hs.2]⟩) (μ.restrict F (hJ.trans φ.times_subset))
  have hcd := hvc (s₀ - ε / 2) ⟨by linarith, by linarith⟩ (s₀ + ε / 2) ⟨by linarith, by linarith⟩
    (by linarith)
  have hagree : ∀ q : ℝ × φ.Carrier, q.1 ∈ Icc (s₀ - ε / 2) (s₀ + ε / 2) →
      SmoothConvergence.pullFun φ id (nonterminalDensity hI μ) q = v q.1 q.2 := by
    rintro ⟨t, y⟩ ht
    have htJ : t ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hto : t ∈ φ.openTimes :=
      ⟨hJ htJ, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds htJ.1 htJ.2) hJ)⟩
    have hm : ¬ IsGreatest I' t := fun hg => by
      have := hg.2 (φ.times_subset (hJ ⟨by linarith [htJ.1, htJ.2], by linarith [htJ.2]⟩ :
        (t + (s₀ + ε)) / 2 ∈ φ.times))
      linarith [htJ.2]
    simp only [SmoothConvergence.pullFun, dite_eq_left (hJ htJ), id]
    exact RegularChart.density_eq_of_slice_eq_of_sigmaCompact φ φ (hJ htJ) (hJ htJ) _
      (continuous_nonterminalDensity hI μ φ hto hm)
      (hcd.sliceSmooth t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuous
      (fun _ => nonterminalDensity_nonneg hI μ _) (fun y => hv0 t htJ y)
      (comap_eq_withDensity_nonterminalDensity hI μ φ hto hm) (hvμ t htJ) rfl
  refine ⟨s₀ - ε / 2,s₀ + ε / 2,⟨by linarith,by linarith⟩,hcd.congr ?_⟩
  intro t ht
  funext y
  exact (hagree (t,y) ht).symm

/-- Joint smoothness of the actual nonterminal density at an interior chart time. -/
theorem RegularChart.contMDiffAt_pullFun_nonterminalDensity {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) {z : ℝ × φ.Carrier}
    (hz : z.1 ∈ interior φ.times) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
      (SmoothConvergence.pullFun φ id (nonterminalDensity hI μ)) z := by
  obtain ⟨a,b,ht,hcd⟩ := φ.exists_isConjugateHeatOn_pullFun_nonterminalDensity hI μ hz
  exact hcd.jointSmooth.contMDiffAt (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) univ_mem)

/-- The canonical density satisfies the conjugate heat equation using its
actual chart scalar curvature at every interior time. -/
theorem RegularChart.hasDerivAt_pullFun_nonterminalDensity
    {I' : Set ℝ} {F : MetricFlow.{u} I'} (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow)
    (φ : F.RegularChart) {t : ℝ} (ht : t ∈ interior φ.times) (y : φ.Carrier) :
    let v := SmoothConvergence.pullFun φ id (nonterminalDensity hI μ)
    HasDerivAt (fun s => v (s,y))
      (-RicciFlow.Analysis.Heat.Evolving.sliceLaplacian φ.metric t (fun p => v (t,p)) y +
        DifferentialGeometry.Geometry.Curvature.metricScalarAt (φ.metric t) y * v (t,y)) t := by
  obtain ⟨a,b,hta,hcd⟩ := φ.exists_isConjugateHeatOn_pullFun_nonterminalDensity hI μ ht
  have he := hcd.equation t hta y
  rw [φ.isRicciFlowOn.traceTimeDerivMetric_eq ht] at he
  convert he using 1
  ring

end Bamler.MetricFlow
