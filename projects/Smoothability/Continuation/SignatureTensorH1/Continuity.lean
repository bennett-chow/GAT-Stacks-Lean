import Continuation.SignatureTensorH1.Support
import Continuation.SignatureTensorH1.Frame
import Continuation.DiracRawConnection.ChartBasisSupport
import Continuation.SignatureTensorL2.LoweringRegularity
import Continuation.DiracParametricVolume.ChartDensityContinuity

/-! Original tensor H1 energy and its completion, on the actual connection and volume. -/
open DifferentialGeometry.TensorMetric
  (lowerAllUpperIndices
    lowerAllUpperIndices_apply
    separableFormAt
    separableFormAt_apply
    tensorInnerPointwise)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


open DifferentialGeometry.Tensor.Coordinates

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
  ⟨metricCov_smooth g isOpen_univ⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma tensorCovDeriv_chartBasis_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun b : M =>
        TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun y : M => TensorRSSpace r s I y) b
          (tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (chartBasisVecFiber (I := I) α i b))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  set covLC := tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
  have hcovLC_inst : CovariantDerivative.ContMDiffCovariantDerivative covLC ∞ :=
    inferInstance
  have hop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun b : M => (⟨b, covLC.toFun (fun y : M => S.toSection y) b⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
          fun b : M => TangentSpace I b →L[ℝ] TensorRSSpace r s I b)) Set.univ :=
    hcovLC_inst.contMDiff.contMDiff (σ := fun y : M => S.toSection y)
      (S.toSection.contMDiff.contMDiffOn)
  have hX_on : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
        (chartBasisVecFiber (I := I) α i b))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    have := chartBasisVec_contMDiffOn (I := I) α i
    exact this
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hcov_at : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun b : M => (⟨b, covLC.toFun (fun y : M => S.toSection y) b⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
          fun b : M => TangentSpace I b →L[ℝ] TensorRSSpace r s I b)) x₀ :=
    hop.contMDiffAt (Filter.univ_mem)
  have hX_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
        (chartBasisVecFiber (I := I) α i b)) x₀ :=
    (hX_on x₀ hx₀).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx₀)
  exact hcov_at.clm_bundle_apply hX_at

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma tensorCovDeriv_chartBasis_trivImage_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (chartBasisVecFiber (I := I) α i b))⟩).2)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hsection := tensorCovDeriv_chartBasis_contMDiffOn (I := I) (M := M) g r s S α i
  have hbase_eq : (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet =
        (trivializationAt E (TangentSpace I) α).baseSet := by
    change ((trivializationAt (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
        ((trivializationAt (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x) α).baseSet) =
          (trivializationAt E (TangentSpace I) α).baseSet
    change (trivializationAt E (TangentSpace I) α).baseSet ∩
          (trivializationAt E (TangentSpace I) α).baseSet =
            (trivializationAt E (TangentSpace I) α).baseSet
    exact Set.inter_self _
  rw [← hbase_eq]
  rw [← Bundle.Trivialization.contMDiffOn_section_baseSet_iff
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α)]
  rw [hbase_eq]
  exact hsection


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartGramMatrixInv_entry_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => (chartGramMatrix (I := I) g α b)⁻¹ i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hdet : ∀ (A : M → Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ),
      (∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => A x i j)
        (trivializationAt E (TangentSpace I) α).baseSet) →
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (A x).det)
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro A hA
    have hexp : (fun x : M => (A x).det) = fun x : M =>
        ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
          (Equiv.Perm.sign σ : ℝ) * ∏ k, A x (σ k) k := by
      funext x
      rw [Matrix.det_apply]
      simp [Units.smul_def]
    rw [hexp]
    refine contMDiffOn_finsetSum fun σ _ => ?_
    refine ContMDiffOn.mul contMDiffOn_const ?_
    exact contMDiffOn_finsetProd fun k _ => hA (σ k) k
  have hd := hdet (fun b => chartGramMatrix g α b)
    (chartGramMatrix_entry_contMDiffOn g α)
  have ha : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b => (chartGramMatrix g α b).adjugate i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
    simp_rw [Matrix.adjugate_apply]
    apply hdet
    intro k l
    by_cases hkj : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contMDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact chartGramMatrix_entry_contMDiffOn g α k l
  have hexp : (fun b : M => (chartGramMatrix g α b)⁻¹ i j) =
      fun b : M => (chartGramMatrix g α b).det⁻¹ *
        (chartGramMatrix g α b).adjugate i j := by
    funext b
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hexp]
  exact (hd.inv₀ (fun b hb => ne_of_gt (chartGramMatrix_det_pos g α hb))).mul ha

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma lifted_lower_contMDiffAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : ∀ b : M, TensorRSSpace r s I b) (α : M)
    (hS : ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun b => TotalSpace.mk' (TensorRSModel r s ℝ E) b (S b))
      (trivializationAt E (TangentSpace I) α).baseSet)
    {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E)) ∞
      (fun b => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
        (E := fun y : M => Tensor0SSpace (r + s) I y) b
        (Tensor0SSpace.ofModel (lowerAllUpperIndices g r s b
          (TensorRSSpace.toModel (S b))))) x := by
  let e := trivializationAt (Tensor0SModel (r + s) ℝ E)
    (fun y : M => Tensor0SSpace (r + s) I y) α
  have hs := TensorMetricLowering.contMDiffOn_loweredCompose_of_section_contMDiffOn
    g r s S α hS
  have hsec : ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E)) ∞
      (fun b => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
        (E := fun y : M => Tensor0SSpace (r + s) I y) b
        (Tensor0SSpace.ofModel (lowerAllUpperIndices g r s b
          (TensorRSSpace.toModel (S b))))) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff]
    exact hs
  exact hsec.contMDiffAt (e.open_baseSet.mem_nhds hx)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma continuousOn_tensorInnerPointwise_chartCov
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun b : M => tensorInnerPointwise g r s b
        (TensorRSSpace.toModel
          (tensorCovDerivAt g r s S b (chartBasisVecFiber (I := I) α i b)))
        (TensorRSSpace.toModel
          (tensorCovDerivAt g r s T b (chartBasisVecFiber (I := I) α j b))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  intro x hx
  have hS := lifted_lower_contMDiffAt g r s
    (fun b => tensorCovDerivAt g r s S b (chartBasisVecFiber (I := I) α i b)) α
    (tensorCovDeriv_chartBasis_contMDiffOn g r s S α i) hx
  have hT := lifted_lower_contMDiffAt g r s
    (fun b => tensorCovDerivAt g r s T b (chartBasisVecFiber (I := I) α j b)) α
    (tensorCovDeriv_chartBasis_contMDiffOn g r s T α j) hx
  have h := Tensor0SBundle.contMDiffAt_inner0S (m := ∞) g _ _ hS hT
  convert h.continuousAt.continuousWithinAt using 1
  funext b
  exact TensorMetric.covariantTensorInnerPointwise_eq_inner0S_ofModel g b (r + s) _ _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma chartTensorCovDerivPointwiseInner_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    ContinuousOn
      (chartTensorCovDerivPointwiseInner (I := I) (M := M) g α r s S T)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  unfold chartTensorCovDerivPointwiseInner
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · exact (chartGramMatrixInv_entry_contMDiffOn (I := I) (M := M) g α i j).continuousOn
  · exact continuousOn_tensorInnerPointwise_chartCov (I := I) (M := M) g r s S T α i j

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    Continuous (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) x).baseSet :=
    (trivializationAt E (TangentSpace I) x).open_baseSet
  have h_chart_cont := chartTensorCovDerivPointwiseInner_continuousOn
    (I := I) (M := M) g r s S T x
  have h_cong : ∀ b ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T b =
        chartTensorCovDerivPointwiseInner (I := I) (M := M) g x r s S T b := by
    intro b hb
    exact (chartTensorCovDerivPointwiseInner_eq_tensorCovDerivPointwiseInner
      (I := I) (M := M) g x r s S T hb).symm
  have h_local : ContinuousOn
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T)
      (trivializationAt E (TangentSpace I) x).baseSet :=
    h_chart_cont.congr h_cong
  exact h_local.continuousAt (hOpen.mem_nhds hx_base)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorCovDerivPointwiseInner_integrable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    MeasureTheory.Integrable
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  exact (tensorCovDerivPointwiseInner_continuous
      (I := I) (M := M) g r s S T).integrable_of_hasCompactSupport
    (tensorCovDerivPointwiseInner_hasCompactSupport
      (I := I) (M := M) g r s S T)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
