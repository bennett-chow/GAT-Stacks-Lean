import IndexTheory.Index.ActualDivergenceMetricFrame4
import IndexTheory.Index.SpinCBundleCliffordCompatibility4
import IndexTheory.Index.SpinCDeterminantConnection4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualDivergenceFrameCoefficients4
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor
open Spin4 DifferentialGeometry.Tensor0SBundle
open ActualDivergenceMetricFrame4 Spin4.BundleCliffordCompatibility4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem inner_frame_coordinate
    (g : SmoothRiemannianMetric I M) (x : M) (p : MetricTangentCoframe g x)
    (v : TangentSpace I x) (j : Fin 4) :
    g.inner x v ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) =
      (p.toContinuousLinearEquiv g v) j := by
  have h := p.inner_symm_continuousLinearEquiv g (p.toContinuousLinearEquiv g v)
    (EuclideanSpace.single j 1)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h,EuclideanSpace.inner_single_right]
  simp

private theorem linearMap_coordinates (T : R4 →L[ℝ] R4) (v : R4) (i : Fin 4) :
    T v i = ∑ k : Fin 4, realEndMatrix T i k * v k := by
  have h := congrArg (fun L : R4 →ₗ[ℝ] R4 => L v i) (realEndMatrix_toEuclideanLin T)
  simpa only [Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,ContinuousLinearMap.coe_coe] using h.symm

/-- The genuine divergence in a variable orthonormal frame is the directional
trace of its actual coefficients plus the actual Levi-Civita connection trace. -/
theorem divergence_eq_frame_coefficients
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    (Z : ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _)) (x : M) (hx : x ∈ U) :
    divergenceG g Z x = ∑ i : Fin 4,
      (mvfderiv I (fun y => ((q y).toContinuousLinearEquiv g (Z y)) i) x
        (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1)) +
      ∑ k : Fin 4,
        realEndMatrix (leviCivitaCartanForm g q x
          (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1))) i k *
            ((q x).toContinuousLinearEquiv g (Z x)) k) := by
  have hq' : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x :=
    fun u => ((hq u).contMDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hcoord := (contMDiffAt_metricCoframe_section g q hU hq hx (Z.contMDiff x)).mdifferentiableAt (by simp)
  rw [divergence_eq_metric_frame_trace g Z x (q x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_frame_coordinate]
  have hd := congrArg (fun v : R4 => v i)
    (leviCivitaCartanForm_covariantDerivative g q (s := Z.toFun) hq'
      ((Z.contMDiff x).mdifferentiableAt (by simp))
      (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1)))
  apply hd.trans
  change ((_ : ℝ) + _) = ((_ : ℝ) + _)
  congr 1
  · exact (Spin4.DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply
      (EuclideanSpace.proj i) hcoord _).symm
  · exact linearMap_coordinates
      (leviCivitaCartanForm g q x
        (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1)))
      ((q x).toContinuousLinearEquiv g (Z.toFun x)) i
end IndexTheory.Index.ActualDivergenceFrameCoefficients4
#print axioms IndexTheory.Index.ActualDivergenceFrameCoefficients4.divergence_eq_frame_coefficients
#lint- only unusedArguments simpNF synTaut
