/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.SecondOrderOperator
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
import DifferentialGeometry.Geometry.Operator.Hessian.Basic
/-!
# Intrinsic Hessians through compact kernel integrals

The metric, pole and tangent vectors are fixed when integrating the sample.
The actual Hessian includes its connection correction. Joint smoothness of the
kernel and mere continuity of the sample multiplier supply all required jets
and integrability; no output derivative is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Geometry.Operator
variable {E H M F G X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

omit [I.Boundaryless] in
private theorem hess_coordinate (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    hessFun g f x v w =
      coordinateSecondOrderOperator
        (fun i j _ => (centeredChartTangentBasis (I := I) x).repr v i *
          (centeredChartTangentBasis (I := I) x).repr w j)
        (fun k z => -∑ i, ∑ j,
          (centeredChartTangentBasis (I := I) x).repr v i *
          (centeredChartTangentBasis (I := I) x).repr w j *
          chartChristoffel g x i j k z)
        (fun _ => 0) (scalarOnE (I := I) x f) (extChartAt I x x) := by
  classical
  simp only [hessFun_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def,
    coordinateSecondOrderOperator, zero_mul, add_zero, mul_sub,
    Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The actual intrinsic Hessian commutes with a compact fixed-measure kernel
integral. The sample multiplier needs only continuity; integrability is proved. -/
theorem hessFun_integral_mul
    (g : SmoothRiemannianMetric I M) (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set M} (hU : IsOpen U) (k : M × X → ℝ)
    (hk : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ))
    (φ : X → ℝ) (hφ : Continuous φ) {x : M} (hx : x ∈ U)
    (v w : TangentSpace I x) :
    Integrable (fun y => φ y * hessFun g (fun z => k (z, y)) x v w) μ ∧
      hessFun g (fun z => ∫ y, φ y * k (z, y) ∂μ) x v w =
        ∫ y, φ y * hessFun g (fun z => k (z, y)) x v w ∂μ := by
  let W := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hxW : extChartAt I x x ∈ W := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    simpa only [mem_preimage, (extChartAt I x).left_inv (mem_extChartAt_source x)] using hx
  let f : E × X → ℝ := fun z => k ((extChartAt I x).symm z.1, z.2)
  have hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞ f (W ×ˢ univ) := by
    exact hk.comp (((contMDiffOn_extChartAt_symm x).comp contMDiffOn_fst
      (fun _ hz => hz.1.1)).prodMk contMDiffOn_snd)
      (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hs (y : X) : ContDiffOn ℝ ∞ (fun z => f (z, y)) W :=
    (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hz => ⟨hz, mem_univ _⟩)).contDiffOn
  have hs2 (y : X) : ContDiffOn ℝ 2 (fun z => φ y * f (z, y)) W :=
    ((hs y).const_smul (φ y)).of_le (by simp)
  have hjets (q : ℕ) (_hq : q ≤ 2) : ContinuousOn
      (fun z : E × X => iteratedFDeriv ℝ q (fun w => φ z.2 * f (w, z.2)) z.1)
      (W ×ˢ univ) := by
    have hc := (hφ.comp continuous_snd).continuousOn.smul
      (ContMDiffOn.iteratedFDeriv_fst hW hf q).continuousOn
    apply hc.congr
    intro z hz
    exact iteratedFDeriv_const_smul_apply' (a := φ z.2) (i := q)
      (((hs z.2).of_le (by simp)).contDiffAt (hW.mem_nhds hz.1))
  obtain ⟨hi, he⟩ := coordinateSecondOrderOperator_integral μ hW
    (fun i j _ => (centeredChartTangentBasis (I := I) x).repr v i *
      (centeredChartTangentBasis (I := I) x).repr w j)
    (fun k z => -∑ i, ∑ j,
      (centeredChartTangentBasis (I := I) x).repr v i *
      (centeredChartTangentBasis (I := I) x).repr w j * chartChristoffel g x i j k z)
    (fun _ => 0) (fun z y => φ y * f (z, y)) hs2 hjets hxW
  have hcoord (y : X) := hess_coordinate g (fun z => φ y * k (z, y)) x v w
  have hsmul (y : X) : hessFun g (fun z => φ y * k (z, y)) x v w =
      φ y * hessFun g (fun z => k (z, y)) x v w := by
    change hessFun g ((φ y) • (fun z => k (z, y))) x v w = _
    rw [hessFun_smul]
    rfl
  simp_rw [hsmul] at hcoord
  refine ⟨hi.congr (Eventually.of_forall (fun y => (hcoord y).symm)), ?_⟩
  rw [hess_coordinate]
  exact he.trans (integral_congr_ae (Eventually.of_forall (fun y => (hcoord y).symm)))
end DifferentialGeometry.Geometry.Operator
