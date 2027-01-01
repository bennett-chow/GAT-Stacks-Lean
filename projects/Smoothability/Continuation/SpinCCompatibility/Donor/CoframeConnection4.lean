import Continuation.SpinCCompatibility.Donor.ConnectionForm4
import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness

/-! Literal donor coframe connection data, with an identity-base evaluation proof. -/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

def coframeConnectionForm (cov : CovariantDerivative I F V)
    {b : P → M} (q : ∀ z, V (b z) ≃ₗᵢ[ℝ] F) (p : P) :
    TangentSpace IP p →L[ℝ] F →L[ℝ] F := by
  let e := trivializationAt F V (b p)
  let A : P → F →L[ℝ] F := fun z =>
    (e.continuousLinearMapAt ℝ (b z)).comp (q z).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B := (q p).toContinuousLinearEquiv.toContinuousLinearMap.comp (e.symmL ℝ (b p))
  let C := mvfderiv IP A p + ((ContinuousLinearMap.compL ℝ F F F).flip (A p)).comp
      ((cov.connectionForm e (b p)).comp (mfderiv IP I b p))
  exact -((ContinuousLinearMap.compL ℝ F F F B).comp C)

private theorem mdifferentiableAt_coframe_coord {b : P → M}
    (q : ∀ z, V (b z) ≃ₗᵢ[ℝ] F) {p : P}
    (hq : ∀ w : F, ContMDiffAt IP (I.prod 𝓘(ℝ, F)) 1
      (fun z => (⟨b z, (q z).symm w⟩ : TotalSpace F V)) p)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (he : b p ∈ e.baseSet) :
    MDifferentiableAt IP 𝓘(ℝ, F →L[ℝ] F)
      (fun z => (e.continuousLinearMapAt ℝ (b z)).comp
        (q z).symm.toContinuousLinearEquiv.toContinuousLinearMap) p := by
  apply (contMDiffAt_clm_of_pointwise (n := 1) ?_).mdifferentiableAt (by simp)
  intro w
  have h := (e.contMDiffAt_iff (IB := I)
    (e.mem_source.mpr he)).mp (hq w)
  apply h.2.congr_of_eventuallyEq
  filter_upwards [h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with z hz
  exact e.continuousLinearMapAt_apply_of_mem ℝ hz ((q z).symm w)

/-- Evaluation on a genuine differentiable frame section over the identity base map. -/
theorem coframeConnectionForm_identity_apply (cov : CovariantDerivative I F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) (w : F) :
    cov.coframeConnectionForm q x X w = -q x (cov (fun y => (q y).symm w) x X) := by
  let e := trivializationAt F V x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  let A : M → F →L[ℝ] F := fun y =>
    (e.continuousLinearMapAt ℝ y).comp (q y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hA : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) A x :=
    mdifferentiableAt_coframe_coord q hq e he
  have hd : mvfderiv I (fun y => A y w) x X = (mvfderiv I A x X) w := by
    have h := (ContinuousLinearMap.apply ℝ F w).hasMFDerivAt.comp x hA.hasMFDerivAt
    change HasMFDerivAt I 𝓘(ℝ, F) (fun y => A y w) x
      ((ContinuousLinearMap.apply ℝ F w).comp (mfderiv I 𝓘(ℝ, F →L[ℝ] F) A x)) at h
    simp only [mvfderiv]
    rw [h.mfderiv]
    rfl
  have hc := cov.covariant_derivative_coord e he
    ((hq w).mdifferentiableAt (by simp)) X
  unfold coframeConnectionForm
  change -q x (e.symmL ℝ x ((mvfderiv I A x X) w +
    cov.connectionForm e x (mfderiv I I id x X) (A x w))) = _
  rw [mfderiv_id]
  change -q x (e.symmL ℝ x ((mvfderiv I A x X) w +
    cov.connectionForm e x X (A x w))) = _
  rw [← hd]
  change e.continuousLinearMapAt ℝ x (cov (fun y => (q y).symm w) x X) =
    mvfderiv I (fun y => A y w) x X + cov.connectionForm e x X (A x w) at hc
  rw [← hc, e.symmL_continuousLinearMapAt he]

end CovariantDerivative
end
