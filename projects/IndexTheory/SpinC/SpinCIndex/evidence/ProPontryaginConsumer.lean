import IndexTheory.Index.MetricPontryaginForm
import IndexTheory.Geometry.PontryaginForm4

/-!
Original-carrier comparison of the two published curvature Pontryagin forms.
This is an Air integration consumer, with unchanged Pro/Ayush inputs. It does
not identify a curvature form with an integral topological class.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open IndexTheory.Index
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.SpinCIndex.ProPontryaginConsumer

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

omit [T2Space M] in
private theorem repr_eq_metric_inner
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace 𝓘(ℝ, Euclidean4) x) (i : Fin 4) :
    b.repr v i = g.inner x v (b i) := by
  have h := congrArg ((g.inner x).flip (b i)) (b.sum_repr v)
  simpa only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.flip_apply, hb,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

/-- The Pro's intrinsic metric contraction is the trace of the SAME original
Levi-Civita curvature endomorphisms used in Ayush's Pontryagin form. -/
theorem metricCurvatureTraceTensor_eq_original_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    metricCurvatureTraceTensor g x v =
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)
        ((riemannOp (LeviCivita g) x (v 0) (v 1)).toLinearMap.comp
          (riemannOp (LeviCivita g) x (v 2) (v 3)).toLinearMap) := by
  have heval := congrArg
    (fun T : ContinuousMultilinearMap ℝ
      (fun _ : Fin 4 => TangentSpace 𝓘(ℝ, Euclidean4) x) ℝ => T v)
    (metricCurvatureTraceTensor_eq_traceTensor g b hb)
  refine heval.trans ?_
  rw [curvatureTraceTensor_apply, LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.toMatrix_comp b b b, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [metricCurvatureTwoFormMatrixAt, metricCurvatureTwoFormAt_apply,
    Fin.isValue,
    LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    repr_eq_metric_inner g x b hb]
  simp only [metricRm04StandardAt_apply, DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner]
  rfl

/-- Both actual curvature-form definitions have identical values, including
the normalized-versus-unnormalized alternatization factor. No orientation or
topological Pontryagin comparison is substituted for this equality. -/
theorem metricPontryaginFourForm_eq_pontryaginFormAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    metricPontryaginFourForm g x = pontryaginFormAt g x := by
  obtain ⟨b, hb, _⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  ext v
  change ((-(3 / (4 * Real.pi ^ 2))) •
    ContinuousMultilinearMap.alternatizationCLM (metricCurvatureTraceTensor g x)) v = _
  rw [metricCurvatureTraceTensor_eq_traceTensor g b hb, pontryaginFormAt_apply]
  simp only [ContinuousMultilinearMap.alternatizationCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply,
    Units.smul_def, zsmul_eq_mul, smul_eq_mul]
  have ht : ∀ w : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x,
      curvatureTraceTensor (metricCurvatureTwoFormMatrixAt g b) w =
        LinearMap.trace ℝ _ ((riemannOp (LeviCivita g) x (w 0) (w 1)).toLinearMap.comp
          (riemannOp (LeviCivita g) x (w 2) (w 3)).toLinearMap) := by
    intro w
    have h := metricCurvatureTraceTensor_eq_original_trace g x b hb w
    change (metricCurvatureTraceTensor g x : ContinuousMultilinearMap ℝ
      (fun _ : Fin 4 => TangentSpace 𝓘(ℝ, Euclidean4) x) ℝ) w = _ at h
    rwa [metricCurvatureTraceTensor_eq_traceTensor g b hb] at h
  simp_rw [ht]
  norm_num [Fintype.card_perm, Nat.factorial]
  ring

#check @metricCurvatureTraceTensor_eq_original_trace
#check @metricPontryaginFourForm_eq_pontryaginFormAt
#print axioms metricCurvatureTraceTensor_eq_original_trace
#print axioms metricPontryaginFourForm_eq_pontryaginFormAt

end IndexTheory.SpinCIndex.ProPontryaginConsumer
