/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketSourceGreen
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Physical-time integration of the actual closed-row scalar Green identity

The three literal time integrals in Bamler III v2 `eq_nab_square_split` are
integrable and obey the signed equality on a closed earlier band. All moving
measures are the actual conjugate rows of the same supplied closed kernel.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar defect term splits into its actual potential-gradient and
Laplacian terms in physical time. Their integrability is an output. -/
theorem closedTangent_source_defect_weighted_green_time
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (e u : ℝ → M → ℝ)
    (he : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry e) (Icc c d ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ)) :
    let ν (t : ℝ) := conjugateKernelMeasure g K T p t
    let f (t : ℝ) := kernelPotential g K t T p
    let P (t : ℝ) := ∫ x, (g t).inner x (gradientFun (g t) (e t) x)
      (gradientFun (g t) (u t) x) ∂ν t
    let A (t : ℝ) := ∫ x, e t x*(g t).inner x (gradientFun (g t) (f t) x)
      (gradientFun (g t) (u t) x) ∂ν t
    let D (t : ℝ) := ∫ x, e t x*sliceLaplacian g t (u t) x ∂ν t
    IntervalIntegrable P volume c d ∧ IntervalIntegrable A volume c d ∧
      IntervalIntegrable D volume c d ∧
      (∫ t in c..d, P t) = (∫ t in c..d, A t)-(∫ t in c..d, D t) := by
  intro ν f P A D
  have htime : Icc c d ⊆ Ico a T := fun t ht =>
    ⟨hac.trans ht.1,ht.2.trans_lt hdT⟩
  have hkernel : Icc c d ⊆ Icc a T := fun t ht =>
    ⟨(htime ht).1,(htime ht).2.le⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc c d ⊆ Icc a b from fun t ht =>
      ⟨(htime ht).1,(htime ht).2.le.trans hTb⟩) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono htime Subset.rfl)
  have hp := (gradient_pairing_contMDiffOn_family g hm e u he hu).continuousOn
  have ha := he.continuousOn.mul
    (gradient_pairing_contMDiffOn_family g hm f u hf hu).continuousOn
  have hl := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hm hu).continuousOn
  have hd := he.continuousOn.mul hl
  have hPc : ContinuousOn P (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg ((hac.trans hcd).trans_lt hdT) hTb p
      hkernel _ hp
  have hAc : ContinuousOn A (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg ((hac.trans hcd).trans_lt hdT) hTb p
      hkernel _ ha
  have hDc : ContinuousOn D (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg ((hac.trans hcd).trans_lt hdT) hTb p
      hkernel _ hd
  have hPi : IntervalIntegrable P volume c d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hcd] using hPc)
  have hAi : IntervalIntegrable A volume c d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hcd] using hAc)
  have hDi : IntervalIntegrable D volume c d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hcd] using hDc)
  refine ⟨hPi,hAi,hDi,?_⟩
  rw [← intervalIntegral.integral_sub hAi hDi]
  apply intervalIntegral.integral_congr
  intro t ht
  have hts : t ∈ Icc c d := by simpa only [uIcc_of_le hcd] using ht
  have het : ContMDiff I 𝓘(ℝ) ∞ (e t) := he.comp_contMDiff
    (f := fun x : M => (t,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨hts,mem_univ _⟩)
  have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) := hu.comp_contMDiff
    (f := fun x : M => (t,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨hts,mem_univ _⟩)
  have hh := (closedTangent_source_defect_weighted_green hK (htime hts).1
    (htime hts).2 hTb p (e t) (u t) het hut).2.2
  have hai : Integrable (fun x => e t x*(g t).inner x (gradientFun (g t) (f t) x)
      (gradientFun (g t) (u t) x)) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime hts).1 (htime hts).2.le hTb p
    have hc : Continuous (fun x => e t x*(g t).inner x (gradientFun (g t) (f t) x)
        (gradientFun (g t) (u t) x)) :=
      (ha.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hts,mem_univ _⟩))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdi : Integrable (fun x => e t x*sliceLaplacian g t (u t) x) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime hts).1 (htime hts).2.le hTb p
    have hc : Continuous (fun x => e t x*sliceLaplacian g t (u t) x) :=
      hd.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hts,mem_univ _⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change P t = A t-D t
  calc
    P t = ∫ x, e t x*((g t).inner x (gradientFun (g t) (f t) x)
        (gradientFun (g t) (u t) x)-sliceLaplacian g t (u t) x) ∂ν t := hh
    _ = ∫ x, (e t x*(g t).inner x (gradientFun (g t) (f t) x)
        (gradientFun (g t) (u t) x)-e t x*sliceLaplacian g t (u t) x) ∂ν t := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = A t-D t := integral_sub hai hdi

end RicciFlow.VolumeDichotomy
