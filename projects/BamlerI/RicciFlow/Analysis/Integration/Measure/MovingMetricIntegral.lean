/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Smooth integration against the actual varying Riemannian volume

The measure is the canonical volume of the supplied metric family. A fixed
reference metric is used only inside the proof, through the existing intrinsic
volume density and its exact change-of-measure identity. The input test is
merely continuous and remains fixed as the parameter varies.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth actual metric coefficients and a smooth kernel give a smooth integral
against the actual varying volume, for every fixed continuous scalar test.
No candidate measure density or integral regularity is supplied as a premise. -/
theorem ContMDiffOn.integral_smul_riemannianVolume_family
    {U : Set P} (hU : IsOpen U) (q : SmoothRiemannianMetric I M)
    (g : P → SmoothRiemannianMetric I M)
    (hg : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (k : P × M → V) (hk : ContMDiffOn (IP.prod I) 𝓘(ℝ, V) ∞ k (U ×ˢ univ))
    (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn IP 𝓘(ℝ, V) ∞
      (fun p => ∫ y, φ y • k (p, y) ∂riemannianVolumeMeasure (I := I) (M := M) (g p)) U := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have hd : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => riemannianVolumeDensity q (g z.1) z.2) (U ×ˢ univ) := by
    intro z hz
    have hq : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun z : P × M => (⟨z.2, q.inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
      q.contMDiff.comp contMDiff_snd
    exact (contMDiffAt_riemannianVolumeDensity_family
      (fun _ : P × M => q) (fun z : P × M => g z.1) Prod.snd z
      hq.contMDiffAt (hg.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hz))).contMDiffWithinAt
  have h := ContMDiffOn.integral_smul_continuous hU μ
    (fun z : P × M => riemannianVolumeDensity q (g z.1) z.2 • k z)
    (hd.smul hk) φ hφ
  apply h.congr
  intro p _
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g p)]
  apply integral_congr_ae
  filter_upwards [] with y
  exact (smul_comm (φ y) (riemannianVolumeDensity q (g p) y) (k (p, y))).symm
