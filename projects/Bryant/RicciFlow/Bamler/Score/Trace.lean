/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.Calculus
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
/-!
# The actual source Fisher trace

The metric-raised actual Fisher form gives a basis-independent LinearMap.trace.
Its integral formula retains the same explicit kernel and scale2(t-s).
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb

/-- Basis-independent metric trace of the actual normalized Fisher form. -/
def kernelFisherTrace (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((metricFlatEquiv (g t) x).symm.toLinearMap.comp (kernelFisherForm hK has hst htb x))

omit [I.Boundaryless] in
/-- The trace of the actual form is the normalized mean squared source loggradient. -/
theorem kernelFisherTrace_eq_integral (x : M) :
    kernelFisherTrace hK has hst htb x = 2*(t-s) *
      ∫ y, (g t).inner x
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
        ∂conjugateKernelMeasure g K t x s := by
  classical
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb x
  obtain ⟨B,hB⟩ := exists_orthonormal_basis (g t) x
  have hi (i : Fin (Module.finrank ℝ (TangentSpace I x))) : Integrable
      (fun y => kernelScore (I := I) K t s x (B i) y * kernelScore (I := I) K t s x (B i) y)
      (conjugateKernelMeasure g K t x s) :=
    ((kernelScore_contMDiff hK has hst htb x (B i)).continuous.mul
      (kernelScore_contMDiff hK has hst htb x (B i)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (y : M) : (g t).inner x
      (gradientFun (g t) (fun z => Real.log (K z t y s)) x)
      (gradientFun (g t) (fun z => Real.log (K z t y s)) x) =
      ∑ i, kernelScore (I := I) K t s x (B i) y * kernelScore (I := I) K t s x (B i) y := by
    rw [inner_self_eq_sum_sq_of_orthonormalBasis (g t) x B hB]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_gradientFun]
    change (kernelScore (I := I) K t s x (B i) y)^2 = _
    ring
  unfold kernelFisherTrace
  rw [linearMap_trace_eq_sum_inv_inner_apply (g t) x B _
    (metricInverseInBasis_of_orthonormal (g t) B hB)]
  have hpair (v w : TangentSpace I x) :
      (g t).inner x
        (((metricFlatEquiv (g t) x).symm.toLinearMap.comp
          (kernelFisherForm hK has hst htb x)) v) w =
        kernelFisherForm hK has hst htb x v w := by
    change metricFlatEquiv (g t) x ((metricFlatEquiv (g t) x).symm
      (kernelFisherForm hK has hst htb x v)) w = _
    rw [LinearEquiv.apply_symm_apply]
  simp only [identityInvMetric,diagonalInvMetric,ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [hpair,kernelFisherForm_apply]
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun y => (he y).symm))
end RicciFlow.Bamler.Score
