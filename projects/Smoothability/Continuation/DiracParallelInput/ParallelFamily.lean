import Continuation.DiracParallelInput.ScalarProduct
import Continuation.DiracParallelInput.PointwiseDerivative

/-! # Differentiation of a variable vector in a parallel linear family -/
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

omit [FiniteDimensional ℝ F] in
private theorem parallel_family_coord_differentiable
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {J : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s a⟩ : TotalSpace F V)) J t) :
    let e := trivializationAt F V (γ t)
    DifferentiableWithinAt ℝ (fun s => (e.continuousLinearMapAt ℝ (γ s)).comp (T s)) J t := by
  dsimp only
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply differentiableWithinAt_clm_apply.mpr
  intro a
  have hc := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun s => (⟨γ s, T s a⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp (hT a)
  apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hc.2).congr_of_eventuallyEq
  · filter_upwards [hc.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs _
  · exact e.continuousLinearMapAt_apply_of_mem ℝ he _

omit [FiniteDimensional ℝ F] in
/-- Applying a pointwise differentiable finite-dimensional linear family to a differentiable
input gives a differentiable section along the base curve. -/
theorem mdifferentiableWithinAt_linear_family_apply
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {J : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s a⟩ : TotalSpace F V)) J t)
    {a : ℝ → A} (ha : DifferentiableWithinAt ℝ a J t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s (a s)⟩ : TotalSpace F V)) J t := by
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hγ := ((mdifferentiableWithinAt_totalSpace I _).mp (hT 0)).1
  apply (e.mdifferentiableWithinAt_totalSpace_iff I _ (e.mem_source.mpr he)).mpr
  refine ⟨hγ, ?_⟩
  have hB := parallel_family_coord_differentiable hT
  apply ((hB.clm_apply ha).mdifferentiableWithinAt).congr_of_eventuallyEq
  · filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hs _).symm
  · exact (e.continuousLinearMapAt_apply_of_mem ℝ he _).symm

/-- A variable vector differentiates through a linear family which is covariantly constant
at the differentiation point. -/
theorem derivAlongWithin_parallel_family_apply (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {J : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s a⟩ : TotalSpace F V)) J t)
    (hpar : ∀ a, cov.derivAlongWithin γ (fun s => T s a) J t = 0)
    {a : ℝ → A} (ha : DifferentiableWithinAt ℝ a J t) :
    cov.derivAlongWithin γ (fun s => T s (a s)) J t = T t (derivWithin a J t) := by
  let e := trivializationAt F V (γ t)
  let B := fun s => (e.continuousLinearMapAt ℝ (γ s)).comp (T s)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hB : DifferentiableWithinAt ℝ B J t := parallel_family_coord_differentiable hT
  let C := cov.connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1))
  have hz := hpar (a t)
  change e.symmL ℝ (γ t) (derivWithin (fun s => B s (a t)) J t + C (B t (a t))) = 0 at hz
  change e.symmL ℝ (γ t) (derivWithin (fun s => B s (a s)) J t + C (B t (a t))) = _
  rw [derivWithin_clm_apply hB (differentiableWithinAt_const (a t)),
    derivWithin_fun_const, Pi.zero_apply, map_zero, add_zero] at hz
  rw [derivWithin_clm_apply hB ha, add_right_comm, map_add, hz, zero_add]
  exact e.symmL_continuousLinearMapAt he _

end CovariantDerivative
