/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
/-!
# Regularity and weak endpoints of a supplied evolving kernel

The local-extension contract implies actual within-slab metric and kernel
regularity. The earlier equation is specialized to interior derivatives and
fixed continuous test integrals extend continuously to the terminal Dirac mass.
The actual positive-time evolution has continuous squared gradient up to its
terminal endpoint. All conclusions retain the same supplied K and hK; no kernel
existence theorem or enhanced entropy law is imported or assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The actual metric is jointly smooth relative to its closed slab. -/
theorem MetricFamilyLocallySmoothOn.contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ (univ : Set M)) := by
  intro p hp
  obtain ⟨U, hU, l, hl, heq⟩ := hg p hp
  apply (hl.contMDiffAt hU).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with q hqU hqD
  congr 1
  exact (heq q hqU hqD).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Actual earlier space-time rows are smooth away from the terminal Dirac time,
including the initial outer endpoint. -/
theorem KernelSmoothOn.contMDiff_earlier {K : KernelFunction M} {a b t : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (htb : t ≤ b) (x : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => K x t p.2 p.1) (Ico a t ×ˢ univ) := by
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
      (fun p : ℝ × M => ((t, x), p)) (Ico a t ×ˢ univ) :=
    contMDiffOn_const.prodMk contMDiffOn_id
  exact hK.contMDiffOn.comp hf (fun p hp => ⟨hp.1.1, hp.1.2, htb⟩)

variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The endpoint-safe adjoint equation specializes to the actual interior PDE. -/
theorem IsEvolvingHeatKernel.adjoint_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hr : r ∈ Ioo a t) (htb : t ≤ b)
    (x y : M) :
    HasDerivAt (fun s => K x t y s)
      (-laplacian (LeviCivita (g r)) (g r) (fun z => K x t z r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * K x t y r) r := by
  have h := (hK.adjoint r t hr.1.le hr.2 htb x y).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)
  simpa only [sliceLaplacian,
    volumeRateWithin_eq_half_traceTimeDerivMetric g ⟨hr.1, hr.2.trans_le htb⟩] using h

/-- Positive-time gradient energy of the actual kernel evolution is continuous
through the final endpoint, using only the prescribed within-slab regularity. -/
theorem IsEvolvingHeatKernel.kernelEvolution_gradient_energy_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2
      (gradientFun (g p.1) (kernelEvolution g K s φ p.1) p.2)
      (gradientFun (g p.1) (kernelEvolution g K s φ p.1) p.2)) (Ioc s b ×ˢ univ) := by
  exact gradient_norm_sq_continuousOn_family g
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨hs.1.trans hp.1.1.le, hp.1.2⟩, hp.2⟩))
    (kernelEvolution g K s φ) (hK.smoothPositiveTimeData s hs φ hφ)

omit [I.Boundaryless] in
/-- Continuous fixed tests have continuous expectations under the actual conjugate
measure, including the earlier endpoint and terminal Dirac measure. -/
theorem IsEvolvingHeatKernel.continuousOn_conjugate_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b) (x : M) (φ : M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (fun r => ∫ y, φ y ∂conjugateKernelMeasure g K t x r) (Icc a t) := by
  have hc : ContinuousOn (fun r => ∫ y, K x t y r * φ y ∂sliceVolume g r)
      (Ico a t) := by
    apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (fun α i j => ((chartGramMatrix_joint_contMDiffOn g (Icc a b)
        hg.contMDiffOn α i j).continuousOn).mono
        (fun p hp => ⟨⟨hp.1.1, hp.1.2.le.trans htb⟩, hp.2⟩))
      (fun r y => K x t y r * φ y)
      ((hK.smooth.contMDiff_earlier htb x).continuousOn.mul
        (hφ.comp continuous_snd).continuousOn) isCompact_univ
      (fun _ _ _ h => (h (mem_univ _)).elim)
  have he (r : ℝ) (hr : r ∈ Ico a t) :
      (∫ y, φ y ∂conjugateKernelMeasure g K t x r) =
        ∫ y, K x t y r * φ y ∂sliceVolume g r := by
    rw [← hK.kernelEvolution_eq_integral hr.1 hr.2.le htb]
    simp only [kernelEvolution, ite_eq_right hr.2.ne']
  have hco : ContinuousOn (fun r => ∫ y, φ y ∂conjugateKernelMeasure g K t x r)
      (Ico a t) := hc.congr he
  intro r hr
  by_cases hrt : r = t
  · subst r
    rw [← Ico_insert_right hat.le]
    apply ContinuousWithinAt.insert
    change Tendsto _ (𝓝[Ico a t] t) _
    dsimp only
    rw [conjugateKernelMeasure_self, integral_dirac]
    apply (hK.weakEarlier t ⟨hat, htb⟩ x φ hφ).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (he r hr).symm
  · apply (hco r ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩).mono_of_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_le_of_ne hr.2 hrt)),
      self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq'.1, hq⟩
end RicciFlow.Analysis.Heat.Evolving
