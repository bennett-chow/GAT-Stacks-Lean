/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalHeatContinuity
import RicciFlow.VolumeDichotomy.KernelComparison
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The canonical gradient defect has measurable kernel expectations whenever
the chosen conjugate measures are realized by an s-finite measurable kernel.
This is a theorem about ordinary kernels; no defect-specific measurability
premise is needed. -/

noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem scalarCanonicalScalar_joint_continuousAt
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : t < 1) (x : M) :
    ContinuousAt (Function.uncurry (scalarCanonicalScalar hn)) (t, x) := by
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]; linarith
  have hflow := (canonicalFlowMap_contMDiffAt g f 1 hn.1 hn.2.1 htd x).continuousAt
  have hscalar := (metricScalar_smooth (I := I) g).continuous.continuousAt.comp hflow
  have hformula : ContinuousAt (fun p : ℝ × M => (1-p.1)⁻¹ *
      metricScalarAt g (canonicalFlowMap g f 1 hn.1 hn.2.1
        (canonicalFlowParameter 1 p.1) p.2)) (t, x) :=
    ((continuousAt_const.sub continuous_fst.continuousAt).inv₀
      (by change 1-t ≠ 0; linarith)).mul hscalar
  apply (continuousAt_congr ?_).2 hformula
  have hevent : ∀ᶠ p : ℝ × M in 𝓝 (t,x), p.1 < 1 :=
    continuous_fst.continuousAt (Iio_mem_nhds ht)
  filter_upwards [hevent] with p hp
  have hpdom : p.1 ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]; linarith
  dsimp only [Function.uncurry, scalarCanonicalScalar, scalarCanonicalMetric]
  rw [canonicalMetricFamily_eq g f 1 hn.1 hn.2.1 hpdom,
    canonicalMetric_scalar g f 1 hn.1 hn.2.1 hpdom]
  simp only [one_mul]

/-- A measurable time kernel suffices for every explicit defect expectation. -/
theorem kernelDefectTimeMeasurability_of_kernel
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (κ : M → ProbabilityTheory.Kernel ℝ M)
    [∀ x, ProbabilityTheory.IsSFiniteKernel (κ x)]
    (hκ : ∀ (x : M) (t : ℝ), t < 0 → κ x t = μ x t) :
    KernelDefectTimeMeasurabilityStatement hn μ := by
  classical
  intro x p a b _ _ hb
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let D : ℝ × M → ℝ := fun z => |(scalarCanonicalPotential hn z.1 z.2 -
    (1-z.1)^2 * scalarCanonicalScalar hn z.1 z.2) / p - 1|
  let U : Set (ℝ × M) := {z | z.1 < 0}
  have hD : ContinuousOn D U := by
    intro z hz
    have ht : z.1 < 1 := by have : z.1 < 0 := hz; linarith
    exact (((scalarCanonicalPotential_joint_continuousAt hn ht z.2).sub
      (((continuousAt_const.sub continuous_fst.continuousAt).pow 2).mul
        (scalarCanonicalScalar_joint_continuousAt hn ht z.2))).div_const p |>.sub
          continuousAt_const).abs.continuousWithinAt
  have hU : MeasurableSet U := measurable_fst (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))
  have hmeas : StronglyMeasurable (U.piecewise D (fun _ => 0)) :=
    (hD.measurable_piecewise continuousOn_const hU).stronglyMeasurable
  have hint : StronglyMeasurable (fun t => ∫ y, U.piecewise D (fun _ => 0) (t,y) ∂κ x t) :=
    hmeas.integral_kernel_prod_right'
  apply hint.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have htneg : t < 0 := ht.2.trans_lt hb
  rw [hκ x t htneg]
  congr 1
  funext y
  exact Set.piecewise_eq_of_mem U D (fun _ => 0) (show (t,y) ∈ U from htneg)

end RicciFlow.VolumeDichotomy
