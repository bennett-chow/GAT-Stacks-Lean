import Continuation.DiracCurvatureWedge.NativeForm
import Continuation.DiracCurvatureSmooth.BundleComposition
import Continuation.DiracCurvatureSmooth.BundleTrace
import Continuation.DiracCurvatureSmooth.TopFormRegularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import Continuation.DiracCurvatureSmooth.TopFormClosed

/-! Smoothness of the original tangent curvature trace four-form. -/
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

private theorem curvature_trace_eval_smoothOn {U : Set M}
    (X : Fin 4 → (x : M) → TangentSpace I x)
    (hX : ∀ i, ContMDiffOn I (I.tangent) ∞
      (fun x => TotalSpace.mk' F x (X i x)) U) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => s.tangentCurvatureTraceFourForm x (fun i => X i x)) U := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let R := CovariantDerivative.curvatureTensorCLM (I := I) (M := M) (F := F) (V := TangentSpace I)
    s.tangentMetricConnection
  let _ : NormedAddCommGroup (F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] F) := inferInstance
  let hn : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let hv : ∀ y : M, @NormedSpace ℝ (TangentSpace I y) _
      (hn y).toSeminormedAddCommGroup := fun _ => inferInstance
  -- Supply the original metric fibre instances explicitly; inference through the
  -- tangent model otherwise selects the model norm before the fibre family is fixed.
  have hTensor := @CovariantDerivative.contMDiff_curvatureTensorCLM
    F inferInstance inferInstance inferInstance H inferInstance I M inferInstance inferInstance
    inferInstance inferInstance F inferInstance inferInstance inferInstance (TangentSpace I)
    inferInstance hn hv inferInstance inferInstance inferInstance s.tangentMetricConnection
    inferInstance
  have hR (i j : Fin 4) :
      ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
        (fun x => (⟨x, R x (X i x) (X j x)⟩ :
          Bundle.TotalSpace (F →L[ℝ] F) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) U := by
    exact (hTensor.contMDiffOn.clm_bundle_apply (hX i)).clm_bundle_apply (hX j)
  have ht (k l i j : Fin 4) : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => LinearMap.trace ℝ (TangentSpace I x)
        ((s.tangentMetricConnection.curvatureTensor x (X i x) (X j x)).comp
          (s.tangentMetricConnection.curvatureTensor x (X k x) (X l x)))) U := by
    exact ((hR i j).clm_bundle_comp (hR k l)).trace_bundle
  have hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => (1 / 4 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        LinearMap.trace ℝ (TangentSpace I x)
          ((s.tangentMetricConnection.curvatureTensor x (X i x) (X j x)).comp
            (s.tangentMetricConnection.curvatureTensor x (X k x) (X l x))) *
          Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1]) U := by
    apply contMDiffOn_const.mul
    apply contMDiffOn_finsetSum
    intro k _
    apply contMDiffOn_finsetSum
    intro l _
    apply contMDiffOn_finsetSum
    intro i _
    apply contMDiffOn_finsetSum
    intro j _
    exact (ht k l i j).mul contMDiffOn_const
  exact hf.congr (fun x _ => s.tangentCurvatureTraceFourForm_apply x (fun i => X i x))

/-- The original curvature trace wedge is a smooth section of the original alternating
bundle. No regularity of the principal identity-frame section is assumed. -/
theorem isSmoothBundleForm_tangentCurvatureTraceFourForm :
    TauCeti.IsSmoothBundleForm (I := I) (F := ℝ) (V := Bundle.Trivial M ℝ) ∞
      (fun x => s.tangentCurvatureTraceFourForm x) := by
  classical
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let b : Module.Basis (Fin 4) ℝ F := Module.finBasisOfFinrankEq ℝ F s.modelRank
  intro x
  apply (TauCeti.contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply (ContinuousAlternatingMap.contMDiffAt_iff_apply_basis b).mpr
  let e := trivializationAt F (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F (TangentSpace I) x
  have hX (i : Fin 4) := e.contMDiffOn_localFrame_baseSet (I := I) ∞ b i
  have hs := (curvature_trace_eval_smoothOn s (e.localFrame b) hX).contMDiffAt
    (e.open_baseSet.mem_nhds hx)
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change ContinuousAlternatingMap.inCoordinates (𝕜 := ℝ)
    (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) F ℝ x y x y
    (s.tangentCurvatureTraceFourForm y) b = _
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [Bundle.Trivial.eq_trivialization M ℝ
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x),
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  change s.tangentCurvatureTraceFourForm y (fun i => e.symmL ℝ y (b i)) = _
  congr 1
  funext i
  rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hy,
    Bundle.Trivialization.basisAt, Module.Basis.map_apply,
    Bundle.Trivialization.linearEquivAt_symm_apply, ← e.symmL_apply (R := ℝ) hy]

/-- The existing curvature trace four-form, bundled with its proved smoothness in the
established smooth differential-form carrier. -/
def tangentCurvatureTraceSmoothFourForm : TauCeti.SmoothForm I M ℝ 4 :=
  ⟨fun x => s.tangentCurvatureTraceFourForm x,
    s.isSmoothBundleForm_tangentCurvatureTraceFourForm⟩

/-- Forgetting smoothness recovers exactly the original curvature trace wedge. -/
@[simp]
theorem tangentCurvatureTraceSmoothFourForm_toRoughForm :
    (s.tangentCurvatureTraceSmoothFourForm).1 =
      (fun x => s.tangentCurvatureTraceFourForm x) := rfl

/-- The original smooth curvature trace four-form is closed in the actual rank-four
manifold. Neither compactness nor a boundaryless hypothesis is needed. -/
theorem tangentCurvatureTraceSmoothFourForm_isClosed :
    s.tangentCurvatureTraceSmoothFourForm.IsClosed := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact s.tangentCurvatureTraceSmoothFourForm.isClosed_of_finrank_le s.modelRank.le

end Smoothability.TangentSpinLift
