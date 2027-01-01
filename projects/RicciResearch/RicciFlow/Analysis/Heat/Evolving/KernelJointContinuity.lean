/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelJointTransition
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
/-!
# Joint weak continuity of the actual conjugate heat probabilities

Positive-gap continuity uses the smooth kernel and evolving volume. At the
diagonal, the uniform short-time approximation controls all source points
and both moving times together.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Continuous spatial tests have expectations jointly continuous in both
ordered times and the source point, including the diagonal Dirac law.
The parameter domain may include either outer slab endpoint. -/
theorem IsEvolvingHeatKernel.continuousOn_conjugate_integral_joint
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) {Ω : Type*} [TopologicalSpace Ω] {A : Set Ω}
    {s t : Ω → ℝ} {x : Ω → M}
    (hs : ContinuousOn s A) (ht : ContinuousOn t A) (hx : ContinuousOn x A)
    (hdom : ∀ p ∈ A, a ≤ s p ∧ s p ≤ t p ∧ t p ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (fun p => ∫ y, φ y ∂conjugateKernelMeasure g K (t p) (x p) (s p)) A := by
  let U := {p ∈ A | s p < t p}
  have hU : U ⊆ A := fun _ hp => hp.1
  have hgc (z : M) (i j : Fin (Module.finrank ℝ E)) :=
    (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn z i j).continuousOn
  have hk : ContinuousOn (fun p : Ω × M => K (x p.1) (t p.1) p.2 (s p.1)) (U ×ˢ univ) := by
    apply hK.smooth.contMDiffOn.continuousOn.comp
      ((((ht.mono hU).comp continuousOn_fst (fun _ hp => hp.1)).prodMk
        ((hx.mono hU).comp continuousOn_fst (fun _ hp => hp.1))).prodMk
        (((hs.mono hU).comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_snd))
    intro p hp
    exact ⟨(hdom p.1 hp.1.1).1, hp.1.2, (hdom p.1 hp.1.1).2.2⟩
  have hi : ContinuousOn (fun p => ∫ y, K (x p) (t p) y (s p) * φ y
      ∂sliceVolume g (s p)) U := by
    apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support (fun p => g (s p))
      (fun z i j => (hgc z i j).comp
        (((hs.mono hU).comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_snd)
        (fun p hp => ⟨⟨(hdom p.1 hp.1.1).1,
          (hdom p.1 hp.1.1).2.1.trans (hdom p.1 hp.1.1).2.2⟩, hp.2⟩))
      (fun p y => K (x p) (t p) y (s p) * φ y)
      (hk.mul (hφ.comp continuous_snd).continuousOn) isCompact_univ
      (fun _ _ _ hy => (hy (mem_univ _)).elim)
  have hpos : ContinuousOn
      (fun p => ∫ y, φ y ∂conjugateKernelMeasure g K (t p) (x p) (s p)) U := by
    apply hi.congr
    intro p hp
    dsimp only
    rw [← hK.kernelEvolution_eq_integral (hdom p hp.1).1 hp.2.le (hdom p hp.1).2.2]
    simp only [kernelEvolution, ite_eq_right hp.2.ne']
  intro p hp
  rcases (hdom p hp).2.1.eq_or_lt with he | hlt
  · rw [ContinuousWithinAt, he, conjugateKernelMeasure_self, integral_dirac]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hshort⟩ := hK.classicalCore.uniform_short_time hab hg φ hφ
      (ε / 2) (half_pos hε)
    have hgap : Tendsto (fun q => t q - s q) (𝓝[A] p) (𝓝 0) := by
      simpa only [ContinuousWithinAt, Pi.sub_apply, he, sub_self] using! (ht p hp).sub (hs p hp)
    have hxx := (hφ.continuousAt.tendsto.comp (hx p hp)).eventually
      (Metric.ball_mem_nhds (φ (x p)) (half_pos hε))
    filter_upwards [self_mem_nhdsWithin, hgap.eventually (gt_mem_nhds hδ), hxx]
      with q hq hqgap hqx
    have hb : dist (∫ y, φ y ∂conjugateKernelMeasure g K (t q) (x q) (s q))
        (φ (x q)) < ε / 2 := by
      rcases (hdom q hq).2.1.eq_or_lt with heq | hltq
      · simp only [heq, conjugateKernelMeasure_self, integral_dirac, dist_self]
        exact half_pos hε
      · rw [← hK.kernelEvolution_eq_integral (hdom q hq).1 hltq.le (hdom q hq).2.2]
        exact hshort (s q) ⟨(hdom q hq).1, hltq.trans_le (hdom q hq).2.2⟩
          (t q) ⟨hltq.le, (hdom q hq).2.2⟩ hqgap (x q)
    change dist (φ (x q)) (φ (x p)) < ε / 2 at hqx
    exact (dist_triangle _ (φ (x q)) _).trans_lt (by linarith only [hb, hqx])
  · apply (hpos p ⟨hp, hlt⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, (hs p hp).eventually_lt (ht p hp) hlt] with q hq hltq
    exact ⟨hq, hltq⟩

/-- The actual conjugate probability measures depend weakly continuously
on arbitrary continuous parameters for ordered times and source points. -/
theorem IsEvolvingHeatKernel.continuous_conjugateKernelProbability_joint
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) {Ω : Type*} [TopologicalSpace Ω]
    {s t : Ω → ℝ} {x : Ω → M}
    (hs : Continuous s) (ht : Continuous t) (hx : Continuous x)
    (hdom : ∀ p, a ≤ s p ∧ s p ≤ t p ∧ t p ≤ b) :
    Continuous (fun p => conjugateKernelProbability g K hK
      (hdom p).1 (hdom p).2.1 (hdom p).2.2 (x p)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro φ
  exact continuousOn_univ.mp (hK.continuousOn_conjugate_integral_joint hg hab
    hs.continuousOn ht.continuousOn hx.continuousOn (fun p _ => hdom p) φ φ.continuous)

end RicciFlow.Analysis.Heat.Evolving
