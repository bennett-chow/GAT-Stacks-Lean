/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.ParametricRegularity
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Geometry.Operator.IntrinsicHessian
/-! # Actual source Fisher information and its heat evolution

The same supplied kernel defines the information density, probability measure,
Fisher energy and source Hessian. Joint parameter smoothness supplies genuine
differentiation under the fixed earlier volume. Time derivatives are interior
to the physical slab. No heat-kernel existence construction is imported.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
include I in
omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem compactSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- Actual source heat-information density with respect to the fixed earlier volume. -/
def kernelInformationDensity (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x y : M) : ℝ :=
  (g t).inner x (gradientFun (g t) (fun z => K z t y s) x)
    (gradientFun (g t) (fun z => K z t y s) x) / K x t y s

/-- Actual unnormalized source Fisher energy. -/
def kernelFisherEnergy (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : ℝ := ∫ y, kernelInformationDensity g K s t x y ∂sliceVolume g s

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t < b)
include hK hg has

/-- Source information is jointly smooth in later time, pole and earlier sample. -/
theorem kernelInformationDensity_contMDiffOn :
    ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => kernelInformationDensity g K s q.1.1 q.1.2 q.2)
      ((Ioo s b ×ˢ univ) ×ˢ univ) := by
  have hk : ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => K q.2 q.1.1 q.1.2 s)
      ((Ioo s b ×ˢ univ) ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      (((contMDiff_fst.fst.contMDiffOn).prodMk contMDiffOn_snd).prodMk
        (contMDiffOn_const.prodMk (contMDiff_fst.snd.contMDiffOn)))
      (fun q hq => ⟨has, hq.1.1.1, hq.1.1.2.le⟩)
  have hmetric : ContMDiffOn ((𝓘(ℝ).prod I).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : (ℝ × M) × M => (⟨q.2, (g q.1.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      ((Ioo s b ×ˢ univ) ×ˢ univ) :=
    hg.contMDiffOn.comp ((contMDiff_fst.fst.contMDiffOn).prodMk contMDiffOn_snd)
      (fun q hq => ⟨⟨has.trans hq.1.1.1.le, hq.1.1.2.le⟩, mem_univ _⟩)
  have hn := RicciFlow.Geometry.Metric.Parameter.contMDiffOn_gradient_norm_sq
    (fun p : ℝ × M => g p.1) (isOpen_Ioo.prod isOpen_univ) hmetric
    (f := fun p z => K z p.1 p.2 s) hk
  have hd : ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × M) × M => kernelInformationDensity g K s q.1.1 q.2 q.1.2)
      ((Ioo s b ×ˢ univ) ×ˢ univ) := by
    intro q hq
    have hne := (hK.positive s q.1.1 has hq.1.1.1 hq.1.1.2.le q.2 q.1.2).ne'
    have hi := (contDiffAt_inv _ hne).contMDiffAt.comp_contMDiffWithinAt q (hk q hq)
    convert (hn q hq).mul hi using 2
    exact div_eq_mul_inv _ _
  exact hd.comp
    (((contMDiff_fst.fst.contMDiffOn).prodMk contMDiffOn_snd).prodMk
      (contMDiff_fst.snd.contMDiffOn))
    (fun q hq => ⟨⟨hq.1.1, mem_univ _⟩, mem_univ _⟩)

/-- Actual source Fisher energy is jointly smooth on the physical open later slab. -/
theorem kernelFisherEnergy_contMDiffOn :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => kernelFisherEnergy g K s q.1 q.2) (Ioo s b ×ˢ univ) := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  simpa only [one_smul, kernelFisherEnergy] using
    ContMDiffOn.integral_smul_continuous (isOpen_Ioo.prod isOpen_univ)
      (sliceVolume g s) _ (kernelInformationDensity_contMDiffOn hK hg has)
      (fun _ => (1 : ℝ)) continuous_const

include hst htb
omit hg [I.Boundaryless] in
/-- The fixed-volume source energy equals the same-kernel probability expectation. -/
theorem kernelFisherEnergy_eq_integral (x : M) :
    kernelFisherEnergy g K s t x =
      ∫ y, (g t).inner x (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        ∂conjugateKernelMeasure g K t x s := by
  rw [conjugateKernelMeasure_of_lt g K hst]
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb.le).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb.le x y).le, smul_eq_mul]
  exact norm_gradient_sq_div_eq_mul_log (g t)
    (((hK.smooth.contMDiff_spatial has hst htb.le).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x)
    (hK.positive s t has hst htb.le x y).ne'

/-- Actual squared source log-Hessian, measured in the later metric. -/
def kernelLogHessianNormSq (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x y : M) : ℝ :=
  normSq0S (g t) x 2 (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x)

omit hg in
private theorem kernelInformationDensity_heatOperator (x y : M)
    (hRicci : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g t) x (vec2 v w)) t) :
    deriv (fun r => kernelInformationDensity g K s r x y) t -
      laplacian (LeviCivita (g t)) (g t) (fun z => kernelInformationDensity g K s t z y) x =
      -2 * K x t y s * kernelLogHessianNormSq g K s t x y := by
  have hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => K q.2 q.1 y s) (Ioo s b ×ˢ univ) :=
    hK.smooth.contMDiffOn.comp
      (contMDiffOn_id.prodMk (contMDiffOn_const.prodMk contMDiffOn_const))
      (fun q hq => ⟨has, hq.1.1, hq.1.2.le⟩)
  have hu := (hK.smooth.contMDiff_spatial has hst htb.le).comp
    (contMDiff_id.prodMk (contMDiff_const (c := y)))
  have hh := heat_information_evolution_ricci isOpen_Ioo ⟨hst, htb⟩ g
    (hF.of_le (by simp)) hu (fun r hr z => hK.positive s r has hr.1 hr.2.le z y) x hRicci
    (fun z => (hK.forward s t has hst htb.le z y).hasDerivAt (Icc_mem_nhds hst htb))
  rw [hessianSec_eq_hessTensorAt] at hh
  simpa only [kernelInformationDensity, kernelLogHessianNormSq, metricCov, LeviCivita] using hh

/-- Integrating the actual pointwise information identity gives the full Fisher
heat evolution and genuine integrability of the source Hessian square. -/
theorem kernelFisherEnergy_heatOperator (x : M)
    (hRicci : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g t) x (vec2 v w)) t) :
    Integrable (kernelLogHessianNormSq g K s t x) (conjugateKernelMeasure g K t x s) ∧
    deriv (fun r => kernelFisherEnergy g K s r x) t -
      laplacian (LeviCivita (g t)) (g t) (kernelFisherEnergy g K s t) x =
        -2 * ∫ y, kernelLogHessianNormSq g K s t x y
          ∂conjugateKernelMeasure g K t x s := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  have hf := kernelInformationDensity_contMDiffOn hK hg has
  have htime : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => kernelInformationDensity g K s q.1 x q.2) (Ioo s b ×ˢ univ) :=
    hf.comp ((contMDiffOn_fst.prodMk contMDiffOn_const).prodMk contMDiffOn_snd)
      (fun q hq => ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩)
  have hspace : ContMDiff (I.prod I) 𝓘(ℝ) ∞
      (fun q : M × M => kernelInformationDensity g K s t q.1 q.2) := by
    rw [← contMDiffOn_univ]
    exact hf.comp ((contMDiffOn_const.prodMk contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun q _ => ⟨⟨⟨hst, htb⟩, mem_univ _⟩, mem_univ _⟩)
  have ht := DifferentialGeometry.Analysis.hasDerivAt_integral_of_contMDiffOn
    (sliceVolume g s) isOpen_Ioo _ htime ⟨hst, htb⟩
  have hl := laplacian_integral_smooth (g t) (sliceVolume g s) _ hspace x
  have hd : Integrable (fun y => deriv (fun r => kernelInformationDensity g K s r x y) t)
      (sliceVolume g s) := by
    have hc : Continuous (fun y => deriv (fun r => kernelInformationDensity g K s r x y) t) := by
      rw [continuous_iff_continuousAt]
      intro y
      have h := ((htime.contMDiffAt (x := (t, y))
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hst, htb⟩, mem_univ y⟩)).fderiv_fst
        (m := ∞) (by simp)).continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))
      exact h.comp (continuousAt_const.prodMk continuousAt_id)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := kernelInformationDensity_heatOperator hK has hst htb x
  have hweighted : Integrable (fun y => K x t y s * kernelLogHessianNormSq g K s t x y)
      (sliceVolume g s) := by
    convert ((hd.sub hl.1).const_mul (-1/2 : ℝ)) using 1
    funext y
    dsimp only [Pi.sub_apply, Prod.fst, Prod.snd]
    rw [hp y hRicci]
    ring
  have hc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb.le).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hi : Integrable (kernelLogHessianNormSq g K s t x)
      (conjugateKernelMeasure g K t x s) := by
    rw [conjugateKernelMeasure_of_lt g K hst,
      integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal (by simp)]
    simpa only [ENNReal.toReal_ofReal (hK.positive s t has hst htb.le x _).le,
      smul_eq_mul] using hweighted
  refine ⟨hi, ?_⟩
  change deriv (fun r => ∫ y, kernelInformationDensity g K s r x y ∂sliceVolume g s) t -
    laplacian (LeviCivita (g t)) (g t)
      (fun z => ∫ y, kernelInformationDensity g K s t z y ∂sliceVolume g s) x = _
  rw [ht.deriv, hl.2, ← integral_sub hd hl.1]
  simp_rw [hp _ hRicci]
  rw [conjugateKernelMeasure_of_lt g K hst,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb.le x _).le, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

omit hg in
/-- The actual source log-Hessian has integrable trace with mean minus Fisher energy. -/
theorem kernelLogHessian_integral_trace (x : M) :
    Integrable (fun y => metricTracePair0SAt (g t)
      (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x))
      (conjugateKernelMeasure g K t x s) ∧
    (∫ y, metricTracePair0SAt (g t)
      (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x)
      ∂conjugateKernelMeasure g K t x s) = -kernelFisherEnergy g K s t x := by
  classical
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb.le x
  obtain ⟨B, hB⟩ := exists_orthonormal_basis (g t) x
  have he (y : M) : metricTracePair0SAt (g t)
      (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) =
      ∑ i, hessFun (g t) (fun z => Real.log (K z t y s)) x (B i) (B i) := by
    rw [metricTracePair0SAt_eq_sum_basis (g t) B _
      (metricInverseInBasis_of_orthonormal (g t) B hB)]
    simp [identityInvMetric, diagonalInvMetric, hessTensorAt_apply]
  have hh (i : Fin (Module.finrank ℝ (TangentSpace I x))) :=
    kernel_log_hessian_integrable hK has hst htb.le x (B i) (B i)
  have hi (i : Fin (Module.finrank ℝ (TangentSpace I x))) : Integrable
      (fun y => kernelScore (I := I) K t s x (B i) y * kernelScore K t s x (B i) y)
      (conjugateKernelMeasure g K t x s) :=
    ((kernelScore_contMDiff hK has hst htb.le x (B i)).continuous.mul
      (kernelScore_contMDiff hK has hst htb.le x (B i)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hh i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hh i), kernelFisherEnergy_eq_integral hK has hst htb]
  have hgexp (y : M) : (g t).inner x
      (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
      (gradientFun (g t) (fun z => Real.log (K z t y s)) x) =
      ∑ i, kernelScore (I := I) K t s x (B i) y * kernelScore K t s x (B i) y := by
    rw [inner_self_eq_sum_sq_of_orthonormalBasis (g t) x B hB]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_gradientFun]
    change (kernelScore (I := I) K t s x (B i) y)^2 = _
    ring
  simp_rw [hgexp]
  rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_kernel_log_hessian hK has hst htb.le,
    kernelFisherForm_apply hK has hst htb.le]
  field_simp [(sub_pos.mpr hst).ne']

/-- Actual heat defect of the pointed Nash entropy, with canonical derivatives. -/
def pointedNashHeatDefect (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : ℝ :=
  deriv (fun r => pointedNashEntropy g K s r x) t -
    laplacian (LeviCivita (g t)) (g t) (pointedNashEntropy g K s t) x

omit hg in
/-- The actual Nash heat defect equals source Fisher energy minus n/(2 tau). -/
theorem pointedNashHeatDefect_eq_fisherEnergy (x : M) :
    pointedNashHeatDefect g K s t x =
      kernelFisherEnergy g K s t x - (Module.finrank ℝ E : ℝ)/(2 * (t - s)) := by
  unfold pointedNashHeatDefect
  rw [pointedNashEntropy_heatOperator_eq_fisherTrace hK has hst htb,
    kernelFisherTrace_eq_integral, ← kernelFisherEnergy_eq_integral hK has hst htb]
  field_simp [(sub_pos.mpr hst).ne']

end RicciFlow.Bamler.Entropy
