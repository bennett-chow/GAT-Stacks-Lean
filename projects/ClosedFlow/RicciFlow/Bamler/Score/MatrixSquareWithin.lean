/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.MatrixSquare
import RicciFlow.Bamler.Score.FisherTensorWithin
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison

/-! # Actual closed-slab Fisher matrix-square and covariance identities -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Bamler.Score
variable [CompactSpace M] [I.Boundaryless]
/-- The sample uses its canonical Borel measurable space. -/
private local instance : MeasurableSpace M := borel M
/-- The sample Borel structure is fixed throughout. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual Ricci-flow evolution of the weighted deficit before square completion.
The derivative is within the closed slab, including its terminal endpoint;
the source measure remains fixed at the earlier time. -/
theorem kernelWeightedFisherDeficit_heatOperatorWithin_apply {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hslab : Icc s b ⊆ D.carrier) (hreg : Ioo s b ⊆ D.regular)
    (x : M) (v w : TangentSpace I x) :
    covariantTimeDerivWithin S.family.metric
      (fun r => kernelWeightedFisherDeficit S.family.metric K s r x) (Icc s b) t (vec2 v w) -
      roughLap0SField (S.family.metric t)
        (kernelWeightedFisherDeficitField hK has hst htb) x (vec2 v w) =
      (1/2 : ℝ) * (S.family.metric t).inner x v w -
      2*(t-s) * kernelInformationIntegral S.family.metric K s t x (vec2 v w) +
      2*(t-s)^2 * ∫ y, K x t y s * tensorSquare (S.family.metric t)
        (hessTensorAt (S.family.metric t) (fun z => Real.log (K z t y s)) x) (vec2 v w)
        ∂sliceVolume S.family.metric s := by
  let g := S.family.metric
  have hf : ∀ v w : TangentSpace I x, HasDerivWithinAt (fun r => (g r).inner x v w)
      (-2 * ricciTensor (g t) x v w) (Icc s b) t := by
    intro v w
    exact metricPDE_Icc S hS hslab hreg t ⟨hst.le,htb⟩ x v w
  have hg := hasDerivWithinAt_metric_of_ricciFlow g (Icc s b) t x hf
  have hC := hasDerivWithinAt_kernelInformationIntegral hK has hst htb x
  change HasDerivWithinAt (fun r => kernelInformationIntegral g K s r x)
    (∫ y, derivWithin (fun r => kernelInformationFiber (I :=
    I) K s r y x) (Icc s b) t ∂sliceVolume g s) (Icc s b) t at hC
  have hhalf : HasDerivWithinAt (fun r : ℝ => (r-s)/2) (1/2 : ℝ) (Icc s b) t := by
    convert ((hasDerivAt_id t).sub_const s).div_const 2 |>.hasDerivWithinAt using 1; norm_num
  have hsq : HasDerivWithinAt (fun r : ℝ => (r-s)^2) (2*(t-s)) (Icc s b) t := by
    convert ((hasDerivAt_id t).sub_const s).pow 2 |>.hasDerivWithinAt using 1 <;> simp; rfl
  have hfun : (fun r => kernelWeightedFisherDeficit g K s r x) =
      (fun r => ((r-s)/2) • metricTensorField (g r) x -
        (r-s)^2 • kernelInformationIntegral g K s r x) :=
    by
    funext r
    exact kernelWeightedFisherDeficit_expansion g K s r x
  have htime := covariantTimeDerivWithin_sub g
    (fun r => ((r-s)/2) • metricTensorField (g r) x)
    (fun r => (r-s)^2 • kernelInformationIntegral g K s r x)
    (hhalf.smul hg).differentiableWithinAt (hsq.smul hC).differentiableWithinAt
  rw [covariantTimeDerivWithin_smul g _ _ _ _ (Icc s b) t (uniqueDiffOn_Icc (hst.trans_le
    htb) t ⟨hst.le,htb⟩) hg hhalf,
    covariantTimeDerivWithin_smul g _ _ _ _ (Icc s b) t (uniqueDiffOn_Icc (hst.trans_le htb)
      t ⟨hst.le,htb⟩) hC hsq,
    covariantTimeDerivWithin_metric g (Icc s b) t (uniqueDiffOn_Icc (hst.trans_le htb) t
      ⟨hst.le,htb⟩) x hf,
    smul_zero, add_zero] at htime
  change covariantTimeDerivWithin g _ (Icc s b) t (vec2 v w) - _ = _
  rw [hfun, htime, kernelWeightedFisherDeficitField_expansion,
    roughLap_tensor_sub, roughLap_tensor_smul, roughLap_tensor_smul, roughLap_metric,
    smul_zero, zero_sub]
  change ((1/2 : ℝ) • metricTensorField (g t) x -
    ((2*(t-s)) • kernelInformationIntegral g K s t x + (t-s)^2 •
      covariantTimeDerivWithin g (fun r => kernelInformationIntegral g K s r x) (Icc s b) t))
      (vec2 v w) - (-((t-s)^2 • roughLap0SField (g t)
        (kernelInformationIntegralField hK has hst htb) x)) (vec2 v w) = _
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.neg_apply, Tensor0SSpace.smul_apply,
    smul_eq_mul, metricTensorField_apply]
  have he := kernelInformationIntegral_heatOperatorWithin_apply hK has hst htb x v w
  dsimp only [g] at *
  simp only [vec2, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at *
  linear_combination -(t-s)^2 * he
end RicciFlow.Bamler.Score

namespace RicciFlow.Bamler.Score
variable [CompactSpace M] [I.Boundaryless]
/-- The sample uses its canonical Borel measurable space. -/
private local instance : MeasurableSpace M := borel M
/-- The sample Borel structure is fixed throughout. -/
private local instance : BorelSpace M := ⟨rfl⟩
/-- Compactness makes the fixed earlier Riemannian volume finite. -/
private local instance volumeFiniteMatrixWithin (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (g s)
/-- The canonical tensor-fiber norm supplies a continuous extended norm. -/
private local instance tensorFiberENormMatrixWithin (q : ℕ) (x : M) : ContinuousENorm
  (Tensor0SSpace q I x) :=
  @SeminormedAddGroup.toContinuousENorm _
    (@SeminormedAddCommGroup.toSeminormedAddGroup _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ (tensor0SSpaceNormedAddCommGroup q x)))
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}

/-- Actual weighted log-Hessian square integrability, derived from the terminal-inclusive
  pointwise heat
equation. -/
theorem kernel_weighted_log_hessian_square_integrable_closed
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    Integrable (fun y => K x t y s * tensorSquare (g t)
      (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) (vec2 v w)) (sliceVolume g s) := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let A := kernelInformationTensor hK has hst htb
  have hA := contMDiff_kernelInformationTensor hK has hst htb
  have hD := (tensor0SEvalCLM (I := I) (vec2 v w)).integrable_comp
    (integrable_kernelInformationFiber_time_derivativeWithin hK has hst htb x)
  change Integrable (fun y => derivWithin (fun r => kernelInformationFiber (I := I) K s r y
    x) (Icc s b) t
    (vec2 v w)) (sliceVolume g s) at hD
  have hE (V : Fin 2 → TangentSpace I x) :=
    (tensor0SEvalCLM (I := I) V).integrable_comp
      (tensorFamily_integrable (J := I) A hA (sliceVolume g s) x)
  change ∀ V : Fin 2 → TangentSpace I x, Integrable (fun y => A y x V) (sliceVolume g s) at hE
  have hR := roughLap_tensorFamily_eval_integrable (J := I) A hA
    (sliceVolume g s) (g t) x (vec2 v w)
  have hh := (((hD.add (hE (vec2 (ricciSharp (g t) x v) w))).add
    (hE (vec2 v (ricciSharp (g t) x w)))).sub hR).const_mul (-1/2 : ℝ)
  apply hh.congr
  filter_upwards with y
  change (-1/2 : ℝ) * (derivWithin (fun r => kernelInformationFiber (I := I) K s r y x) (Icc s b) t
    (vec2 v w) + A y x (vec2 (ricciSharp (g t) x v) w) +
    A y x (vec2 v (ricciSharp (g t) x w)) - roughLap0SField (g t) (A y) x (vec2 v w)) = _
  rw [kernelInformationFiber_derivWithin_apply hK has hst htb]
  have he := kernelInformationTensor_heatOperatorWithin hK has hst htb x y v w
  dsimp only [A]
  linarith [he]

/-- The actual log-Hessian square is integrable under the same earlier conjugate probability. -/
theorem kernel_log_hessian_square_integrable_closed
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    Integrable (fun y => tensorSquare (g t)
      (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) (vec2 v w))
      (conjugateKernelMeasure g K t x s) := by
  have hc : Continuous (fun y => K x t y s) :=
    ((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_const.prodMk contMDiff_id)).continuous
  rw [conjugateKernelMeasure_of_lt g K hst,
    integrable_withDensity_ofReal_iff hc.aemeasurable
      (Filter.Eventually.of_forall fun y => (hK.positive s t has hst htb x y).le)]
  exact kernel_weighted_log_hessian_square_integrable_closed hK has hst htb x v w

/-- Terminal-inclusive second-moment integrability of the actual shifted log-Hessian. -/
theorem kernelShiftedLogHessian_square_integrable_closed
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    Integrable (fun y => tensorSquare (g t) (kernelShiftedLogHessian g K s t y x) (vec2 v w))
      (conjugateKernelMeasure g K t x s) := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hA (v w : TangentSpace I x) :
      Integrable (fun y => hessTensorAt (g t) (fun z => Real.log (K z t y s)) x (vec2 v w))
        (conjugateKernelMeasure g K t x s) := by
    simpa only [hessTensorAt_apply] using kernel_log_hessian_integrable hK has hst htb x v w
  have hh := integrable_tensorSquare_sub (conjugateKernelMeasure g K t x s) (g t)
    (fun y => hessTensorAt (g t) (fun z => Real.log (K z t y s)) x)
    (-((2*(t-s))⁻¹ • metricTensorField (g t) x)) hA v w
    (kernel_log_hessian_square_integrable_closed hK has hst htb x v w)
  simpa only [sub_neg_eq_add, kernelShiftedLogHessian] using hh

/-- Exact expected shifted-square expansion with its source normalization. -/
theorem integral_kernelShiftedLogHessian_square_closed
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    2*(t-s)^2 * (∫ y, tensorSquare (g t) (kernelShiftedLogHessian g K s t y x) (vec2 v w)
      ∂conjugateKernelMeasure g K t x s) =
      (1/2 : ℝ)*(g t).inner x v w - 2*(t-s)*kernelInformationIntegral g K s t x (vec2 v w) +
        2*(t-s)^2 * (∫ y, tensorSquare (g t)
          (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x) (vec2 v w)
          ∂conjugateKernelMeasure g K t x s) := by
  let ν := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let A (y : M) := hessTensorAt (g t) (fun z => Real.log (K z t y s)) x
  have hA (u z : TangentSpace I x) : Integrable (fun y => A y (vec2 u z)) ν := by
    simpa only [A, hessTensorAt_apply] using kernel_log_hessian_integrable hK has hst htb x u z
  have hQ := kernel_log_hessian_square_integrable_closed hK has hst htb x v w
  have hX : Integrable (fun y => (2*(t-s))⁻¹ * (A y (vec2 v w) + A y (vec2 w v))) ν :=
    ((hA v w).add (hA w v)).const_mul _
  have hU : Integrable (fun y => tensorSquare (g t) (A y) (vec2 v w) +
      (2*(t-s))⁻¹ * (A y (vec2 v w) + A y (vec2 w v))) ν := hQ.add hX
  simp_rw [kernelShiftedLogHessian, tensorSquare_add_metric_apply]
  change 2*(t-s)^2 * (∫ y, tensorSquare (g t) (A y) (vec2 v w) +
    (2*(t-s))⁻¹ * (A y (vec2 v w) + A y (vec2 w v)) +
    ((2*(t-s))⁻¹)^2 * (g t).inner x v w ∂ν) = _
  rw [integral_add hU (integrable_const _), integral_add hQ hX,
    integral_const_mul, integral_add (hA v w) (hA w v), integral_const, probReal_univ, one_smul]
  rw [integral_kernel_log_hessian_eq_information hK has hst htb,
    integral_kernel_log_hessian_eq_information hK has hst htb,
    kernelInformationIntegral_symm hK has hst htb x w v]
  field_simp [(sub_pos.mpr hst).ne']
  ring
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
variable [CompactSpace M] [I.Boundaryless]
/-- The sample uses its canonical Borel measurable space. -/
private local instance : MeasurableSpace M := borel M
/-- The sample Borel structure is fixed throughout. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual closed-slab matrix-square identity on a Ricci-flow solution.
Every term uses the same supplied kernel, actual connection and earlier probability;
the terminal endpoint is included, with no heat-kernel existence assertion. -/
theorem kernelWeightedFisherDeficit_square_within {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hslab : Icc s b ⊆ D.carrier) (hreg : Ioo s b ⊆ D.regular)
    (x : M) (v w : TangentSpace I x) :
    covariantTimeDerivWithin S.family.metric
      (fun r => kernelWeightedFisherDeficit S.family.metric K s r x) (Icc s b) t (vec2 v w) -
      roughLap0SField (S.family.metric t)
        (kernelWeightedFisherDeficitField hK has hst htb) x (vec2 v w) =
      2*(t-s)^2 * ∫ y, tensorSquare (S.family.metric t)
        (kernelShiftedLogHessian S.family.metric K s t y x) (vec2 v w)
        ∂conjugateKernelMeasure S.family.metric K t x s := by
  rw [kernelWeightedFisherDeficit_heatOperatorWithin_apply S hS hK has hst htb hslab hreg]
  have he := integral_kernelShiftedLogHessian_square_closed hK has hst htb x v w
  have hc : Continuous (fun y => K x t y s) :=
    ((hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_const.prodMk contMDiff_id)).continuous
  have hm : (∫ y, tensorSquare (S.family.metric t)
      (hessTensorAt (S.family.metric t) (fun z => Real.log (K z t y s)) x) (vec2 v w)
      ∂conjugateKernelMeasure S.family.metric K t x s) =
      ∫ y, K x t y s * tensorSquare (S.family.metric t)
        (hessTensorAt (S.family.metric t) (fun z => Real.log (K z t y s)) x) (vec2 v w)
        ∂sliceVolume S.family.metric s := by
    rw [conjugateKernelMeasure_of_lt S.family.metric K hst,
      integral_withDensity_ofReal hc.aemeasurable
        (Filter.Eventually.of_forall fun y => (hK.positive s t has hst htb x y).le)]
  rw [hm] at he
  exact he.symm

/-- Exact centered-square decomposition of the shifted log-Hessian, with no commuting-tensor
assumption. -/
theorem kernelShiftedLogHessian_covariance_closed {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    2*(t-s)^2 * (∫ y, tensorSquare (g t) (kernelShiftedLogHessian g K s t y x)
      (vec2 v w) ∂conjugateKernelMeasure g K t x s) =
      (1/2 : ℝ) * tensorSquare (g t)
        (metricTensorField (g t) x - kernelFisherTensor g K s t x) (vec2 v w) +
      2*(t-s)^2 * ∫ y, tensorSquare (g t)
        (kernelShiftedLogHessian g K s t y x -
          (2*(t-s))⁻¹ • (metricTensorField (g t) x - kernelFisherTensor g K s t x))
        (vec2 v w) ∂conjugateKernelMeasure g K t x s := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb x
  have he := integral_tensorSquare_sub_mean (conjugateKernelMeasure g K t x s) (g t)
    (fun y => kernelShiftedLogHessian g K s t y x)
    ((2*(t-s))⁻¹ • (metricTensorField (g t) x - kernelFisherTensor g K s t x))
    (kernelShiftedLogHessian_integrable hK has hst htb x)
    (integral_kernelShiftedLogHessian hK has hst htb x) v w
    (kernelShiftedLogHessian_square_integrable_closed hK has hst htb x v w)
  rw [tensorSquare_smul, Tensor0SSpace.smul_apply, smul_eq_mul] at he
  field_simp [(sub_pos.mpr hst).ne'] at he
  simp only [one_div] at he
  linear_combination -(1/2 : ℝ) * he

/-- The actual closed-slab matrix evolution as deficit square plus centered Hessian square. -/
theorem kernelWeightedFisherDeficit_covariance_within {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hslab : Icc s b ⊆ D.carrier) (hreg : Ioo s b ⊆ D.regular)
    (x : M) (v w : TangentSpace I x) :
    covariantTimeDerivWithin S.family.metric
      (fun r => kernelWeightedFisherDeficit S.family.metric K s r x) (Icc s b) t (vec2 v w) -
      roughLap0SField (S.family.metric t)
        (kernelWeightedFisherDeficitField hK has hst htb) x (vec2 v w) =
      (1/2 : ℝ) * tensorSquare (S.family.metric t)
        (metricTensorField (S.family.metric t) x - kernelFisherTensor S.family.metric K s t x)
        (vec2 v w) +
      2*(t-s)^2 * ∫ y, tensorSquare (S.family.metric t)
        (kernelShiftedLogHessian S.family.metric K s t y x - (2*(t-s))⁻¹ •
          (metricTensorField (S.family.metric t) x - kernelFisherTensor S.family.metric K s t x))
        (vec2 v w) ∂conjugateKernelMeasure S.family.metric K t x s := by
  rw [kernelWeightedFisherDeficit_square_within S hS hK has hst htb hslab hreg,
    kernelShiftedLogHessian_covariance_closed hK has hst htb]
end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
variable [CompactSpace M] [I.Boundaryless]
/-- The sample uses its canonical Borel measurable space. -/
private local instance : MeasurableSpace M := borel M
/-- The sample Borel structure is fixed throughout. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Terminal-inclusive integrability of the actual centered log-Hessian square. -/
theorem kernel_centered_log_hessian_square_integrable_closed {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    Integrable (fun y => tensorSquare (g t)
      (kernelShiftedLogHessian g K s t y x -
        (2*(t-s))⁻¹ • (metricTensorField (g t) x - kernelFisherTensor g K s t x)) (vec2 v w))
      (conjugateKernelMeasure g K t x s) := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb x
  exact integrable_tensorSquare_sub (conjugateKernelMeasure g K t x s) (g t)
    (fun y => kernelShiftedLogHessian g K s t y x)
    ((2*(t-s))⁻¹ • (metricTensorField (g t) x - kernelFisherTensor g K s t x))
    (kernelShiftedLogHessian_integrable hK has hst htb x) v w
    (kernelShiftedLogHessian_square_integrable_closed hK has hst htb x v w)

/-- The directional matrix heat operator dominates half the actual deficit square.
No positivity of the deficit is assumed. -/
theorem kernelWeightedFisherDeficit_heatOperator_lower_within {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hslab : Icc s b ⊆ D.carrier) (hreg : Ioo s b ⊆ D.regular)
    (x : M) (v : TangentSpace I x) :
    (1/2 : ℝ) * tensorSquare (S.family.metric t)
      (metricTensorField (S.family.metric t) x - kernelFisherTensor S.family.metric K s t x)
      (vec2 v v) ≤
    covariantTimeDerivWithin S.family.metric
      (fun r => kernelWeightedFisherDeficit S.family.metric K s r x) (Icc s b) t (vec2 v v) -
      roughLap0SField (S.family.metric t)
        (kernelWeightedFisherDeficitField hK has hst htb) x (vec2 v v) := by
  rw [kernelWeightedFisherDeficit_covariance_within S hS hK has hst htb hslab hreg]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (integral_nonneg fun y => tensorSquare_nonneg (S.family.metric t) _ v))
end RicciFlow.Bamler.Score
