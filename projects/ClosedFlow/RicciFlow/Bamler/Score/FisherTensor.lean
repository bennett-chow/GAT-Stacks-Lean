/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.InformationTensor
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.Geometry.Operator.CovariantTensor.Integral
import RicciFlow.Geometry.Operator.CovariantTensor.ParametricRegularity
/-! # Actual same-kernel Fisher tensors -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Tensor.Multilinear
namespace RicciFlow.Bamler.Score
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
/-- The sample measurable space is the canonical Borel space. -/
private local instance : MeasurableSpace M := borel M
/-- The sample Borel structure is fixed throughout each integral. -/
private local instance : BorelSpace M := ⟨rfl⟩
/-- The canonical tensor fiber norm supplies its continuous extended norm. -/
private local instance tensorFiberENorm (q : ℕ) (x : M) : ContinuousENorm (Tensor0SSpace q I x) :=
  @SeminormedAddGroup.toContinuousENorm _
    (@SeminormedAddCommGroup.toSeminormedAddGroup _
      (@NormedAddCommGroup.toSeminormedAddCommGroup _ (tensor0SSpaceNormedAddCommGroup q x)))
/-- Compactness makes the fixed earlier Riemannian volume finite. -/
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (g s)
include I in
omit [IsManifold I ∞ M] [T2Space M] in
private theorem compactSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

/-- The information tensor is jointly smooth in sample and later pole, including terminal time. -/
theorem contMDiff_kernelInformationTensor
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × M => (⟨p.2, kernelInformationTensor hK has hst htb p.1 p.2⟩ :
        TotalSpace (Tensor0SModel 2 ℝ E) (fun x => Tensor0SSpace 2 I x))) := by
  intro p
  apply contMDiffAt_tensorFamily_of_local_evaluations _ contMDiffAt_snd
  intro v
  let V (i : Fin 2) (z : M) :=
    (trivializationAt E (TangentSpace I) p.2).symmL ℝ z (v i)
  have hV (i : Fin 2) : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun z => (⟨z, V i z⟩ : TangentBundle I M)) p.2 := by
    exact (tangentConstInChart_contMDiffOn_baseSet (n := ∞) p.2 (v i)).contMDiffAt
      ((trivializationAt E (TangentSpace I) p.2).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' p.2))
  have hk : ContMDiff (I.prod I) 𝓘(ℝ) ∞ (fun q : M × M => K q.2 t q.1 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp (contMDiff_snd.prodMk contMDiff_fst)
  have hd (i : Fin 2) : ContMDiffAt (I.prod I) 𝓘(ℝ) ∞
      (fun q : M × M => mvfderiv I (fun z => K z t q.1 s) q.2 (V i q.2)) p :=
    RicciFlow.Geometry.Metric.Parameter.contMDiffAt_partial_mvfderiv_apply
      (IP := I) (f := fun y z => K z t y s) (p := p) (hk p) (hV i)
  have hs := ((hd 0).mul (hd 1)).div₀ (hk p) (hK.positive s t has hst htb p.2 p.1).ne'
  apply hs.congr_of_eventuallyEq
  filter_upwards with q
  have hv : (fun i => V i q.2) = vec2 (V 0 q.2) (V 1 q.2) := by
    ext i
    fin_cases i <;> rfl
  change kernelInformationTensor hK has hst htb q.1 q.2 (fun i => V i q.2) = _
  rw [hv, kernelInformationTensor_apply]
  rfl

/-- Actual raw later-pole differential product divided by the same kernel. -/
def kernelInformationFiber (K : KernelFunction M) (s t : ℝ) (y x : M) : Tensor0SSpace 2 I x :=
  (K x t y s)⁻¹ • Tensor0SSpace.product
    (differential1FormFun (I := I) (fun z => K z t y s) x)
    (differential1FormFun (I := I) (fun z => K z t y s) x)

/-- The smooth information field equals its actual raw fiber on the positive-gap slab. -/
theorem kernelInformationTensor_eq_fiber
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x y : M) :
    kernelInformationTensor hK has hst htb y x = kernelInformationFiber K s t y x := by
  unfold kernelInformationTensor heatInformationTensor
  rw [tensor0SField_smulByFun_apply]
  apply tensor0SSpace_ext 2 x
  intro slots
  rw [Tensor0SSpace.smul_apply, tensor0SField_product_apply]
  simp only [kernelInformationFiber, Tensor0SSpace.smul_apply,
    Tensor0SSpace.product_apply, duSec_apply]

/-- The unnormalized actual information tensor integrated in fixed earlier volume. -/
def kernelInformationIntegral (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : Tensor0SSpace 2 I x :=
  ∫ y, kernelInformationFiber K s t y x ∂sliceVolume g s

/-- The actual integrated information tensor as a smooth spatial field. -/
def kernelInformationIntegralField [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    Tensor0SField (I := I) (M := M) ∞ 2 := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  exact tensorFieldIntegral (kernelInformationTensor hK has hst htb)
    (contMDiff_kernelInformationTensor hK has hst htb) (sliceVolume g s)

/-- The smooth integral field equals the actual raw Bochner integral. -/
theorem kernelInformationIntegralField_eq_fiber [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    kernelInformationIntegralField hK has hst htb x = kernelInformationIntegral g K s t x := by
  change (∫ y, kernelInformationTensor hK has hst htb y x ∂sliceVolume g s) = _
  simp only [kernelInformationTensor_eq_fiber, kernelInformationIntegral]

/-- Evaluation commutes with the actual information integral at every admissible positive gap. -/
theorem kernelInformationIntegral_apply [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (slots : Fin 2 → TangentSpace I x) :
    kernelInformationIntegral g K s t x slots =
      ∫ y, kernelInformationTensor hK has hst htb y x slots ∂sliceVolume g s := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  rw [← kernelInformationIntegralField_eq_fiber hK has hst htb]
  exact tensorFieldIntegral_apply (J := I) (kernelInformationTensor hK has hst htb)
    (contMDiff_kernelInformationTensor hK has hst htb) (sliceVolume g s) x slots

/-- Normalized raw Fisher tensor, using exactly twice the positive time gap. -/
def kernelFisherTensor (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) : Tensor0SSpace 2 I x :=
  (2 * (t-s)) • kernelInformationIntegral g K s t x

/-- The normalized actual Fisher tensor as a smooth spatial field. -/
def kernelFisherTensorField [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    Tensor0SField (I := I) (M := M) ∞ 2 := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  exact (2 * (t-s)) • tensorFieldIntegral (kernelInformationTensor hK has hst htb)
    (contMDiff_kernelInformationTensor hK has hst htb) (sliceVolume g s)

/-- The smooth normalized field agrees with its actual raw fiber. -/
theorem kernelFisherTensorField_eq_fiber [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) : kernelFisherTensorField hK has hst htb x = kernelFisherTensor g K s t x := by
  change (2 * (t-s)) • (∫ y, kernelInformationTensor hK has hst htb y x ∂sliceVolume g s) = _
  simp only [kernelInformationTensor_eq_fiber, kernelFisherTensor, kernelInformationIntegral]

/-- The actual logarithmic score is the differential of the same kernel divided by it. -/
theorem kernelScore_eq_differential_div
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x y : M) (v : TangentSpace I x) :
    kernelScore K t s x v y = mvfderiv (I := I) (fun z => K z t y s) x v / K x t y s := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ (fun z => K z t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
    (contMDiff_id.prodMk (contMDiff_const (c := y)))
  change mvfderiv (I := I) (fun z => Real.log (K z t y s)) x v = _
  rw [← inner_gradientFun (g t), gradientFun_comp (g t)
    (Real.differentiableAt_log (hK.positive s t has hst htb x y).ne')
    (hf.mdifferentiable (by simp) x), Real.deriv_log']
  simp only [map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
  ring

/-- The smooth actual tensor recovers the previously constructed same-kernel Fisher form. -/
theorem kernelFisherTensorField_apply [I.Boundaryless]
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v w : TangentSpace I x) :
    kernelFisherTensorField hK has hst htb x (vec2 v w) =
      kernelFisherForm hK has hst htb x v w := by
  let : SecondCountableTopology M := compactSecondCountable (I := I)
  change (2 * (t-s)) * tensorFieldIntegral (kernelInformationTensor hK has hst htb)
    (contMDiff_kernelInformationTensor hK has hst htb) (sliceVolume g s) x (vec2 v w) = _
  rw [tensorFieldIntegral_apply, kernelFisherForm_apply,
    ← hK.kernelEvolution_eq_integral has hst.le htb]
  simp only [kernelEvolution, ite_eq_right hst.ne']
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [kernelInformationTensor_apply, kernelScore_eq_differential_div hK has hst htb,
    kernelScore_eq_differential_div hK has hst htb]
  field_simp [(hK.positive s t has hst htb x y).ne']
end RicciFlow.Bamler.Score
