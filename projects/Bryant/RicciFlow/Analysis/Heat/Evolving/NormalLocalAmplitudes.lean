/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalCoefficientRegularity
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas

/-!
# Actual residual amplitudes under the original local metric hypothesis

The full scalar coefficient and cutoff germs are retained. Local metric
extensions establish continuity of their differential amplitudes on the
closed slab; the metric itself need not be smooth outside that slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal BigOperators
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- Both actual residual amplitudes are continuous on the entire compact
slab, including its endpoints and the exterior of the normal domain. -/
theorem NormalParametrixAtlas.continuousOn_residual_amplitudes_of_locallySmooth
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a ≤ z) (hKJ : Icc a z ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a z) :
    ContinuousOn (fun q : ℝ × (M × M) => normalCutoff g d.domain d.radius q *
      coefficientHeatOperator g (fun _ _ => 0) (d.coefficients N) q)
      (Icc a z ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × (ℝ × (M × M)) =>
      normalAnnularAmplitude g d.coefficients d.domain d.radius N q.1 q.2)
      (Icc a z ×ˢ (Icc a z ×ˢ univ)) := by
  have hχ := contMDiffOn_normalCutoff_interior g d.isOpen_domain d.radius d.smooth_phase
  have hL := continuousOn_coefficientHeatOperator_of_locallySmooth g haz hg
    d.isOpen_domain (d.smooth_coefficients N)
  have hA : ContinuousOn (fun q : ℝ × (M × M) => normalCutoff g d.domain d.radius q *
      coefficientHeatOperator g (fun _ _ => 0) (d.coefficients N) q)
      (Icc a z ×ˢ univ) := by
    intro q hq
    by_cases hqD : q ∈ d.domain
    · apply (continuousWithinAt_inter (d.isOpen_domain.mem_nhds hqD)).mp
      exact (((hχ.continuousOn.mono inter_subset_left).mul hL) q ⟨hqD, hq.1⟩).mono
        (fun _ hw => ⟨hw.2, hw.1.1⟩)
    · have hz : (fun q : ℝ × (M × M) => normalCutoff g d.domain d.radius q *
          coefficientHeatOperator g (fun _ _ => 0) (d.coefficients N) q) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [d.cutoff_zero q (d.full_base q.1 (hKJ hq.1) q.2.1) hqD] with w hw
        change normalCutoff g d.domain d.radius w = 0 at hw
        rw [hw, zero_mul]
      exact (continuousAt_const.congr_of_eventuallyEq hz).continuousWithinAt
  have hC (j : ℕ) : ContinuousOn
      (coefficientHeatCommutator g (normalCutoff g d.domain d.radius) (d.coefficients j))
      (Icc a z ×ˢ univ) := by
    have hi := continuousOn_coefficientHeatCommutator_of_locallySmooth g haz hg
      d.isOpen_domain hχ (d.smooth_coefficients j)
    intro q hq
    by_cases hqD : q ∈ d.domain
    · apply (continuousWithinAt_inter (d.isOpen_domain.mem_nhds hqD)).mp
      exact (hi q ⟨hqD, hq.1⟩).mono (fun _ hw => ⟨hw.2, hw.1.1⟩)
    · exact (continuousAt_const.congr_of_eventuallyEq
        (coefficientCommutators_eventually_zero_of_eventually_const g (d.coefficients j)
          (d.cutoff_zero q (d.full_base q.1 (hKJ hq.1) q.2.1) hqD)).1).continuousWithinAt
  have hP (j : ℕ) : ContinuousOn
      (coefficientPhaseCommutator g (normalCutoff g d.domain d.radius) (d.coefficients j))
      (Icc a z ×ˢ univ) := by
    have hi := continuousOn_coefficientPhaseCommutator_of_locallySmooth g haz hg
      d.isOpen_domain hχ (d.smooth_coefficients j) d.smooth_phase
    intro q hq
    by_cases hqD : q ∈ d.domain
    · apply (continuousWithinAt_inter (d.isOpen_domain.mem_nhds hqD)).mp
      exact (hi q ⟨hqD, hq.1⟩).mono (fun _ hw => ⟨hw.2, hw.1.1⟩)
    · exact (continuousAt_const.congr_of_eventuallyEq
        (coefficientCommutators_eventually_zero_of_eventually_const g (d.coefficients j)
          (d.cutoff_zero q (d.full_base q.1 (hKJ hq.1) q.2.1) hqD)).2).continuousWithinAt
  refine ⟨hA, ?_⟩
  have hgap : Continuous (fun q : ℝ × (ℝ × (M × M)) => q.2.1 - q.1) :=
    continuous_snd.fst.sub continuous_fst
  apply continuousOn_finsetSum
  intro j hj
  exact (hgap.pow j).continuousOn.mul
    ((hgap.continuousOn.mul ((hC j).comp continuous_snd.continuousOn
      (fun _ hq => hq.2))).add
      ((hP j).comp continuous_snd.continuousOn (fun _ hq => hq.2)))

end HeatParametrix
