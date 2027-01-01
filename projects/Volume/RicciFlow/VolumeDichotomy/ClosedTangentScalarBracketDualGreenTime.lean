/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualGreen
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Physical-time integration of the full weighted multiplier Green identity

All three post-Green terms are retained on the same original source band.
The gradient of the signed multiplier is explicit, and all temporal
integrabilities follow from the actual compact geometry.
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

/-- The actual source against a signed smooth multiplier has the exact
three-term physical-time Green identity, including its own gradient term.
Every displayed temporal integral is integrable without extra premises. -/
theorem closedTangent_source_defect_weighted_green_multiplier_time
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (e u v : ℝ → M → ℝ)
    (he : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry e) (Icc c d ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc c d ×ˢ univ)) :
    let ν (t : ℝ) := conjugateKernelMeasure g K T p t
    let f (t : ℝ) := kernelPotential g K t T p
    let P (t : ℝ) := ∫ x, v t x*(g t).inner x (gradientFun (g t) (e t) x)
      (gradientFun (g t) (u t) x) ∂ν t
    let A (t : ℝ) := ∫ x, (e t x*v t x)*(g t).inner x (gradientFun (g t) (f t) x)
      (gradientFun (g t) (u t) x) ∂ν t
    let D (t : ℝ) := ∫ x, (e t x*v t x)*sliceLaplacian g t (u t) x ∂ν t
    let C (t : ℝ) := ∫ x, e t x*(g t).inner x (gradientFun (g t) (v t) x)
      (gradientFun (g t) (u t) x) ∂ν t
    IntervalIntegrable P volume c d ∧ IntervalIntegrable A volume c d ∧
      IntervalIntegrable D volume c d ∧ IntervalIntegrable C volume c d ∧
      (∫ t in c..d, P t) = (∫ t in c..d, A t)-(∫ t in c..d, D t)-(∫ t in c..d, C t) := by
  intro ν f P A D C
  have htime : Icc c d ⊆ Ico a T := fun t ht => ⟨hac.trans ht.1,ht.2.trans_lt hdT⟩
  have hkernel : Icc c d ⊆ Icc a T := fun t ht => ⟨(htime ht).1,(htime ht).2.le⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (hkernel.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono htime Subset.rfl)
  have hp : ContinuousOn (Function.uncurry (fun t x => v t x*(g t).inner x
      (gradientFun (g t) (e t) x) (gradientFun (g t) (u t) x))) (Icc c d ×ˢ univ) :=
    hv.continuousOn.mul
    (gradient_pairing_contMDiffOn_family g hm e u he hu).continuousOn
  have ha : ContinuousOn (Function.uncurry (fun t x => (e t x*v t x)*(g t).inner x
      (gradientFun (g t) (f t) x) (gradientFun (g t) (u t) x))) (Icc c d ×ˢ univ) :=
    (he.mul hv).continuousOn.mul
    (gradient_pairing_contMDiffOn_family g hm f u hf hu).continuousOn
  have hl := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hm hu).continuousOn
  have hd : ContinuousOn (Function.uncurry (fun t x => (e t x*v t x)*
      sliceLaplacian g t (u t) x)) (Icc c d ×ˢ univ) := (he.mul hv).continuousOn.mul hl
  have hc : ContinuousOn (Function.uncurry (fun t x => e t x*(g t).inner x
      (gradientFun (g t) (v t) x) (gradientFun (g t) (u t) x))) (Icc c d ×ˢ univ) :=
    he.continuousOn.mul
    (gradient_pairing_contMDiffOn_family g hm v u hv hu).continuousOn
  have hmoving (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans_lt hdT)) hTb p
      hkernel F hF
  have hPi : IntervalIntegrable P volume c d := (hmoving _ hp).intervalIntegrable_of_Icc hcd
  have hAi : IntervalIntegrable A volume c d := (hmoving _ ha).intervalIntegrable_of_Icc hcd
  have hDi : IntervalIntegrable D volume c d := (hmoving _ hd).intervalIntegrable_of_Icc hcd
  have hCi : IntervalIntegrable C volume c d := (hmoving _ hc).intervalIntegrable_of_Icc hcd
  have hspace (t : ℝ) (ht : t ∈ Icc c d) (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ)) : Integrable (F t) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2.le hTb p
    have hs : Continuous (F t) := hF.comp_continuous
      (f := fun x : M => (t,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht,mem_univ _⟩)
    exact hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hPi,hAi,hDi,hCi,?_⟩
  rw [← intervalIntegral.integral_sub hAi hDi,
    ← intervalIntegral.integral_sub (hAi.sub hDi) hCi]
  apply intervalIntegral.integral_congr
  intro t ht
  have hts : t ∈ Icc c d := by simpa only [uIcc_of_le hcd] using ht
  have smooth (F : ℝ → M → ℝ)
      (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry F) (Icc c d ×ˢ univ)) :
      ContMDiff I 𝓘(ℝ) ∞ (F t) := hF.comp_contMDiff
    (f := fun x : M => (t,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨hts,mem_univ _⟩)
  have hh := closedTangent_source_defect_weighted_green_multiplier hK (htime hts).1
    (htime hts).2 hTb p (e t) (u t) (v t) (smooth e he) (smooth u hu) (smooth v hv)
  have hs₁ := integral_sub ((hspace t hts _ ha).sub (hspace t hts _ hd)) (hspace t hts _ hc)
  have hs₂ := integral_sub (hspace t hts _ ha) (hspace t hts _ hd)
  simp only [Pi.sub_apply] at hs₁ hs₂
  dsimp only [P,A,D,C,Pi.sub_apply]
  rw [← hs₂,← hs₁]
  apply hh.2.2.trans
  apply integral_congr_ae
  filter_upwards with x
  ring

end RicciFlow.VolumeDichotomy
