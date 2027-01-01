/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelContract
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelRestriction
import RicciFlow.Analysis.Heat.Evolving.PotentialAdjointCoefficients
import RicciFlow.Analysis.Parabolic.FinitePotentialAdjointPairing
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-!
# Actual forward and reverse-adjoint evolution duality

The original kernels act on arbitrary continuous signed data. Their actual
finite solution fields and genuine smoothness supply every pairing input.
The reversal constant is arbitrary and both closed endpoints are retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual generator of the genuine continuous-data evolution is jointly
continuous through the final face at every positive time gap. -/
theorem IsEvolvingPotentialKernel.generator_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : Continuous φ) :
    ContinuousOn (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1)
      (kernelEvolution g K s φ p.1) p.2) (Ioc s b ×ˢ univ) := by
  have hgs := (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b)
    from hg).contMDiffOn.mono
      (show Ioc s b ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ from
        fun p hp => ⟨⟨hs.1.trans hp.1.1.le, hp.1.2⟩, hp.2⟩)
  have hu := hK.smoothPositiveTimeData s hs φ hφ
  have hl := contMDiffOn_laplacian_of_joint_metric_within_normed g hgs hu
  exact hl.continuousOn.sub ((hQ.mono
    (fun p hp => ⟨⟨hs.1.trans hp.1.1.le, hp.1.2⟩, hp.2⟩)).mul hu.continuousOn)

/-- Exact integral duality for actual forward and reverse-adjoint potential
kernels, for arbitrary reversal constant and arbitrary signed continuous data. -/
theorem IsEvolvingPotentialKernel.reverse_adjoint_duality
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b c s t : ℝ}
    {K L : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hL : IsEvolvingPotentialKernel (fun r => g (c - r))
      (fun r x => Q (c - r) x - volumeRateWithin g a b (c - r) x) (c - b) (c - a) L)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ ψ : M → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    (∫ x, kernelEvolution g K s φ t x * ψ x ∂sliceVolume g t) =
      ∫ y, φ y * kernelEvolution (fun r => g (c - r)) L (c - t) ψ (c - s) y
        ∂sliceVolume g s := by
  let gR := fun r => g (c - r)
  let QR := fun r x => Q (c - r) x - volumeRateWithin g a b (c - r) x
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  have htR : c - t ∈ Ico (c - b) (c - a) := ⟨by linarith, by linarith⟩
  have hgR := hg.reverse c
  have hQR := potentialLocallySmoothOn_reverse_adjoint (has.trans_lt (hst.trans_le htb)) hg hQ c
  let u := kernelEvolution g K s φ
  let w := kernelEvolution gR L (c - t) ψ
  let v := fun r => w (c - r)
  let du := fun r => laplacianSubPotential (g r) (Q r) (u r)
  let dw := fun r => laplacianSubPotential (gR r) (QR r) (w r)
  let dv := fun r x => -dw (c - r) x
  have hU := hK.solvesContinuousData s hs φ hφ
  have hW := hL.solvesContinuousData (c - t) htR ψ hψ
  have hdu0 := hK.generator_continuousOn hg (PotentialLocallySmoothOn.continuousOn hQ) s hs φ hφ
  have hdw0 := hL.generator_continuousOn hgR
    (PotentialLocallySmoothOn.continuousOn hQR) (c - t) htR ψ hψ
  have hmaps (r : ℝ) (hr : r ∈ Ioo s t) : c - r ∈ Ioo (c - t) (c - a) :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hc : Continuous (fun p : ℝ × M => (c - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hv : ContinuousOn (Function.uncurry v) (Icc s t ×ˢ univ) :=
    hW.continuous.comp hc.continuousOn (fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
  have hdv : ContinuousOn (Function.uncurry dv) (Ioo s t ×ˢ univ) :=
    (hdw0.comp hc.continuousOn (fun p hp =>
      ⟨⟨(hmaps p.1 hp.1).1, (hmaps p.1 hp.1).2.le⟩, hp.2⟩)).neg
  have hv' (r : ℝ) (hr : r ∈ Ioo s t) (x : M) :
      HasDerivAt (fun l => v l x) (dv r x) r := by
    have h := (hW.equation (c - r) (hmaps r hr) x).comp r
      ((hasDerivAt_const r c).sub (hasDerivAt_id r))
    simpa only [dv, dw, w, v, gR, QR, zero_sub, mul_neg_one, Function.comp_def] using! h
  have hsu (r : ℝ) (hr : r ∈ Ioo s t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
    (hK.smoothPositiveTimeData s hs φ hφ).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨⟨hr.1, hr.2.le.trans htb⟩, mem_univ x⟩)
  have hsv (r : ℝ) (hr : r ∈ Ioo s t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v r) :=
    (hL.smoothPositiveTimeData (c - t) htR ψ hψ).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨⟨(hmaps r hr).1, (hmaps r hr).2.le⟩, mem_univ x⟩)
  have hgs := (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b)
    from hg).contMDiffOn
  have hp := potential_adjoint_pairing_eq_endpoints_finite g hgs hst.le
    (fun r hr => ⟨has.trans hr.1, hr.2.trans htb⟩) Q u v du dv
    (hU.continuous.mono (Set.prod_mono (Icc_subset_Icc le_rfl htb) Subset.rfl)) hv
    (hdu0.mono (Set.prod_mono (fun r hr => ⟨hr.1, hr.2.le.trans htb⟩) Subset.rfl)) hdv
    (fun r hr => hU.equation r ⟨hr.1, hr.2.trans_le htb⟩) hv' hsu hsv
    (fun r _ x => rfl)
    (fun r hr x => by
      dsimp only [dv, dw, gR, QR, v]
      rw [show c - (c - r) = r by ring]
      dsimp only [laplacianSubPotential]
      rw [volumeRateWithin_eq_half_traceTimeDerivMetric g
        ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩ x]
      ring)
  calc
    _ = ∫ x, u t x * v t x ∂sliceVolume g t := by
      apply integral_congr_ae
      filter_upwards with x
      change u t x * ψ x = u t x * w (c - t) x
      rw [show w (c - t) x = ψ x from hW.initial x]
    _ = _ := hp
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      change u s y * v s y = φ y * v s y
      rw [show u s y = φ y from hU.initial y]

end RicciFlow.Analysis.Heat.Evolving
