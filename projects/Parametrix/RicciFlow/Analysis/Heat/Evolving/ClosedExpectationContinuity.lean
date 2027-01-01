/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FellerMixtures

/-! # Actual expectations of moving continuous tests through closed time faces -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual expectations of jointly continuous tests are continuous through
both endpoints, including the exact terminal Dirac evaluation. -/
theorem IsEvolvingHeatKernel.continuousOn_expectation_closed
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) {w : ℝ → M → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Icc s t ×ˢ univ)) :
    ContinuousOn (fun r => ∫ y, w r y ∂closedTransitionMeasure g K r t x) (Icc s t) := by
  let P (r : Icc s t) : ClosedTimeTriangle a b :=
    ⟨(⟨r.val, has.trans r.property.1, r.property.2.trans htb⟩,
      ⟨t, has.trans hst, htb⟩), r.property.2⟩
  have hP : Continuous P := by dsimp only [P]; fun_prop
  let W : C(Icc s t × M, ℝ) :=
    ⟨fun p => w p.1.val p.2,
      hw.comp_continuous (continuous_subtype_val.prodMap continuous_id)
        (fun p => ⟨p.1.property, mem_univ p.2⟩)⟩
  have hν := (hK.continuous_closedTransitionProbability hg).comp
    (hP.prodMk (continuous_const (y := x)))
  have hc := ProbabilityMeasure.continuous_integral_continuousMap_joint.comp
    (hν.prodMk W.curry.continuous)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hc

omit [I.Boundaryless] in
/-- On a strict earlier-time interval, joint continuity of a moving test
gives continuity of its actual expectation, with the original moving volume. -/
theorem IsEvolvingHeatKernel.continuousOn_expectation_open
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (x : M) {w : ℝ → M → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Ioo s t ×ˢ univ)) :
    ContinuousOn (fun r => ∫ y, w r y ∂closedTransitionMeasure g K r t x) (Ioo s t) := by
  intro r hr
  obtain ⟨c, d, hmem, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  have hcd : c ≤ d := hmem.1.trans hmem.2
  have hc := (hsub (show c ∈ Icc c d from ⟨le_rfl, hcd⟩)).1
  have hd := (hsub (show d ∈ Icc c d from ⟨hcd, le_rfl⟩)).2
  have hj : ContinuousOn (fun q => ∫ y, w q y ∂closedTransitionMeasure g K q t x)
      (Icc c d) := by
    have hg' : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) := hg
    have hgram := hg'.contMDiffOn.mono
      (show Icc c d ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ from
        fun p hp => ⟨⟨has.trans (hc.le.trans hp.1.1), hp.1.2.trans (hd.le.trans htb)⟩, hp.2⟩)
    have hkernel := (hK.smooth.contMDiffOn_fixed_pole htb x).continuousOn.mono
      (show Icc c d ×ˢ (univ : Set M) ⊆ Ico a t ×ˢ univ from
        fun p hp => ⟨⟨has.trans (hc.le.trans hp.1.1), hp.1.2.trans_lt hd⟩, hp.2⟩)
    have hprod := hkernel.mul (hw.mono (Set.prod_mono hsub Subset.rfl))
    have hi := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
        (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc c d) hgram α i j).continuousOn)
        (fun q y => K x t y q * w q y) hprod isCompact_univ
        (fun _ _ _ hn => (hn trivial).elim)
    apply hi.congr
    intro q hq
    change (∫ y, w q y ∂closedTransitionMeasure g K q t x) =
      ∫ y, K x t y q * w q y ∂sliceVolume g q
    rw [hK.classicalCore.integral_closedTransitionMeasure
      (has.trans (hc.le.trans hq.1)) (hq.2.trans hd.le) htb,
      kernelEvolution, ite_eq_right (hq.2.trans_lt hd).ne']
  exact ((hj r hmem).continuousAt hn).continuousWithinAt

end RicciFlow.Analysis.Heat.Evolving
