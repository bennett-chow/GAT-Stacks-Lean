/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashInformation
import RicciFlow.Analysis.Integration.TensorTraceSquare
import RicciFlow.Bamler.Entropy.NashBasepoint
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
/-! # Scalar Nash heat-defect square identity

EntropyRevision iteration136 cor:nash-square. The actual source Hessian shift
and actual Nash heat defect yield the exact weighted heat identity and sharp
trace-square inequality. Time derivatives are interior to the supplied slab.
Heat-kernel existence and pseudolocality remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual source log-Hessian shifted by the later metric divided by twice the time gap. -/
def kernelShiftedLogHessian (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x y : M) : Tensor0SSpace 2 I x :=
  hessTensorAt (g t) (fun z => Real.log (K z t y s)) x +
    (1 / (2 * (t - s))) • metricTensor0S (g t) x

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t < b)
include hK hg has hst htb

private theorem shiftedHessian_integral (x : M)
    (hRicci : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g t) x (vec2 v w)) t) :
    Integrable (fun y => normSq0S (g t) x 2 (kernelShiftedLogHessian g K s t x y))
      (conjugateKernelMeasure g K t x s) ∧
    (∫ y, normSq0S (g t) x 2 (kernelShiftedLogHessian g K s t x y)
      ∂conjugateKernelMeasure g K t x s) =
      (∫ y, kernelLogHessianNormSq g K s t x y ∂conjugateKernelMeasure g K t x s) -
        kernelFisherEnergy g K s t x/(t - s) + (Module.finrank ℝ E : ℝ)/(4 * (t - s) ^ 2) := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb.le x
  have hA := (kernelFisherEnergy_heatOperator hK hg has hst htb x hRicci).1
  have htr := kernelLogHessian_integral_trace hK has hst htb x
  have hi := integrable_normSq0S_sub_smul_metricTensor0S (g t) x
    (conjugateKernelMeasure g K t x s) _ hA htr.1 (-(1 / (2 * (t - s))))
  have he := integral_normSq0S_sub_smul_metricTensor0S (g t) x
    (conjugateKernelMeasure g K t x s) _ hA htr.1 (-(1 / (2 * (t - s))))
  simp only [neg_smul,sub_neg_eq_add] at hi he
  refine ⟨hi, ?_⟩
  change (∫ y, normSq0S (g t) x 2
    (hessTensorAt (g t) (fun z => Real.log (K z t y s)) x +
      (1 / (2 * (t - s))) • metricTensor0S (g t) x) ∂conjugateKernelMeasure g K t x s) = _
  rw [he, htr.2]
  dsimp only [kernelLogHessianNormSq]
  field_simp
  ring

private theorem weightedDefect_heatOperator (x : M)
    (hRicci : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w)
        (-2 * metricRicciAt (g t) x (vec2 v w)) t) :
    deriv (fun r => (r - s) ^ 2 * pointedNashHeatDefect g K s r x) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun z => (t - s) ^ 2 * pointedNashHeatDefect g K s t z) x =
      2 * (t - s)*kernelFisherEnergy g K s t x -
        2 * (t - s) ^ 2 * (∫ y, kernelLogHessianNormSq g K s t x y
          ∂conjugateKernelMeasure g K t x s) - (Module.finrank ℝ E : ℝ)/2 := by
  let J := kernelFisherEnergy g K s
  let n : ℝ := Module.finrank ℝ E
  have hJs : ContMDiff I 𝓘(ℝ) ∞ (J t) := by
    rw [← contMDiffOn_univ]
    exact (kernelFisherEnergy_contMDiffOn hK hg has).comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun z _ => ⟨⟨hst, htb⟩, mem_univ z⟩)
  have hJt : DifferentiableAt ℝ (fun r => J r x) t := by
    have h := (kernelFisherEnergy_contMDiffOn hK hg has).contMDiffAt (x := (t, x))
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hst, htb⟩, mem_univ x⟩)
    exact ((h.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt).differentiableAt
      (by simp)
  have he (r : ℝ) (hr : r ∈ Ioo s b) (z : M) :
      (r - s) ^ 2 * pointedNashHeatDefect g K s r z = (r - s) ^ 2 * J r z - n / 2 * (r - s) := by
    rw [pointedNashHeatDefect_eq_fisherEnergy hK has hr.1 hr.2]
    dsimp only [J,n]
    field_simp [(sub_pos.mpr hr.1).ne']
  have hd := ((((hasDerivAt_id t).sub_const s).pow 2).mul hJt.hasDerivAt).sub
    (((hasDerivAt_id t).sub_const s).const_mul (n / 2))
  have hde : (fun r => (r - s) ^ 2 * pointedNashHeatDefect g K s r x) =ᶠ[𝓝 t]
      (fun r => (r - s) ^ 2 * J r x - n / 2 * (r - s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo s b from ⟨hst, htb⟩)] with r hr
    exact he r hr x
  change HasDerivAt (fun r => (r - s) ^ 2 * J r x - n / 2 * (r - s)) _ t at hd
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply, id] at hd
  rw [hde.deriv_eq, hd.deriv, funext (he t ⟨hst, htb⟩)]
  have hl : laplacian (LeviCivita (g t)) (g t)
      (fun z => (t - s) ^ 2 * J t z - n / 2 * (t - s)) x =
      (t - s) ^ 2 * laplacian (LeviCivita (g t)) (g t) (J t) x := by
    have hm : MDifferentiable I 𝓘(ℝ) (fun z => (t - s) ^ 2 * J t z) :=
      (contMDiff_const.mul hJs).mdifferentiable (by simp)
    rw [laplacian_sub_const _ _ _ hm x]
    exact laplacian_const_smul (LeviCivita (g t)) (g t) ((t - s) ^ 2)
      (hJs.mdifferentiable (by simp))
      ((gradientFun_smooth (g t) hJs).mdifferentiable (by simp) x)
  rw [hl]
  have hh := (kernelFisherEnergy_heatOperator hK hg has hst htb x hRicci).2
  change deriv (fun r => J r x) t - laplacian (LeviCivita (g t)) (g t) (J t) x = _ at hh
  change _ = 2 * (t - s)*J t x - 2 * (t - s) ^ 2 * _ - n / 2
  linear_combination (t - s) ^ 2 * hh

omit hK hg has hst htb [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The shifted actual source log-Hessian has nonnegative squared norm. -/
theorem kernelShiftedLogHessian_normSq_nonneg (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x y : M) :
    0 ≤ normSq0S (g t) x 2 (kernelShiftedLogHessian g K s t x y) :=
  normSq0S_nonneg _ _ _ _

end RicciFlow.Bamler.Entropy
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {a b s t : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
  (has : a ≤ s) (hst : s < t) (htb : t < b) (htreg : t ∈ D.regular)
include hS hK hg has hst htb htreg

/-- Genuine L1 of the shifted source log-Hessian square on the same kernel measure. -/
theorem kernelShiftedLogHessian_normSq_integrable (x : M) :
    Integrable (fun y => normSq0S (S.family.metric t) x 2
      (kernelShiftedLogHessian S.family.metric K s t x y))
      (conjugateKernelMeasure S.family.metric K t x s) :=
  (shiftedHessian_integral hK hg has hst htb x
    (fun v w => metricDerivAt S hS ⟨t, htreg⟩ x v w)).1

/-- The exact scalar Nash square identity on an actual Ricci flow, conditional
on the supplied evolving heat kernel. Both differentiated quantities are actual. -/
theorem pointedNashHeatDefect_square_identity (x : M) :
    deriv (fun r => (r - s) ^ 2 * pointedNashHeatDefect S.family.metric K s r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t)
        (fun z => (t - s) ^ 2 * pointedNashHeatDefect S.family.metric K s t z) x =
      -2 * (t - s) ^ 2 * ∫ y, normSq0S (S.family.metric t) x 2
        (kernelShiftedLogHessian S.family.metric K s t x y)
        ∂conjugateKernelMeasure S.family.metric K t x s := by
  have hRicci := fun v w => metricDerivAt S hS ⟨t, htreg⟩ x v w
  rw [weightedDefect_heatOperator hK hg has hst htb x hRicci,
    (shiftedHessian_integral hK hg has hst htb x hRicci).2]
  field_simp [(sub_pos.mpr hst).ne']
  ring

/-- The sharp trace-square differential inequality for the actual Nash heat defect. -/
theorem pointedNashHeatDefect_square_le (hn : 0 < Module.finrank ℝ E) (x : M) :
    deriv (fun r => (r - s) ^ 2 * pointedNashHeatDefect S.family.metric K s r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t)
        (fun z => (t - s) ^ 2 * pointedNashHeatDefect S.family.metric K s t z) x ≤
      -(2/(Module.finrank ℝ E : ℝ))*(t - s) ^ 2 *
        (pointedNashHeatDefect S.family.metric K s t x) ^ 2 := by
  let : IsProbabilityMeasure (conjugateKernelMeasure S.family.metric K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb.le x
  let g := S.family.metric
  let J := kernelFisherEnergy g K s t x
  let Q := ∫ y, kernelLogHessianNormSq g K s t x y ∂conjugateKernelMeasure g K t x s
  let n : ℝ := Module.finrank ℝ E
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have hRicci := fun v w => metricDerivAt S hS ⟨t, htreg⟩ x v w
  have hA := (kernelFisherEnergy_heatOperator hK hg has hst htb x hRicci).1
  have htr := kernelLogHessian_integral_trace hK has hst htb x
  have hJ := sq_integral_metricTrace_le_rank_mul_integral_normSq
    (g t) x (conjugateKernelMeasure g K t x s) _ hA htr.1 hn
  rw [htr.2, neg_sq] at hJ
  change J ^ 2 ≤ n * Q at hJ
  rw [weightedDefect_heatOperator hK hg has hst htb x hRicci,
    pointedNashHeatDefect_eq_fisherEnergy hK has hst htb]
  change 2 * (t - s)*J - 2 * (t - s) ^ 2 * Q - n / 2 ≤
    -(2/n)*(t - s) ^ 2 * (J - n / (2 * (t - s))) ^ 2
  have hgap : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  have he : -(2/n)*(t - s) ^ 2 * (J - n / (2 * (t - s))) ^ 2 -
      (2 * (t - s)*J - 2 * (t - s) ^ 2 * Q - n / 2) = (2 * (t - s) ^ 2/n)*(n * Q - J ^ 2) := by
    field_simp [hnpos.ne', hgap]
    ring
  have hp : 0 ≤ (2 * (t - s) ^ 2/n)*(n * Q - J ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hnpos.le)
      (sub_nonneg.mpr hJ)
  linarith

end RicciFlow.Bamler.Entropy
