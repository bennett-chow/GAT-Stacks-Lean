import Continuation.DiracParallelInput.ParallelFamily

/-! The covariant product rule for a variable input in a finite-dimensional linear family. -/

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


/-- Differentiate both a varying linear family and its varying input in the original bundle. -/
theorem derivAlongWithin_linear_family_apply (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {J : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s a⟩ : TotalSpace F V)) J t)
    {a : ℝ → A} (ha : DifferentiableWithinAt ℝ a J t) :
    cov.derivAlongWithin γ (fun s => T s (a s)) J t =
      cov.derivAlongWithin γ (fun s => T s (a t)) J t + T t (derivWithin a J t) := by
  let e := trivializationAt F V (γ t)
  let B := fun s => (e.continuousLinearMapAt ℝ (γ s)).comp (T s)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hB : DifferentiableWithinAt ℝ B J t := by
    apply differentiableWithinAt_clm_apply.mpr
    intro v
    have hc := (e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, T s v⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp (hT v)
    apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hc.2).congr_of_eventuallyEq
    · filter_upwards [hc.1.continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds he)] with s hs
      exact e.continuousLinearMapAt_apply_of_mem ℝ hs _
    · exact e.continuousLinearMapAt_apply_of_mem ℝ he _
  let C := cov.connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1))
  change e.symmL ℝ (γ t) (derivWithin (fun s => B s (a s)) J t + C (B t (a t))) =
    e.symmL ℝ (γ t) (derivWithin (fun s => B s (a t)) J t + C (B t (a t))) + _
  rw [derivWithin_clm_apply hB ha,
    derivWithin_clm_apply hB (differentiableWithinAt_const (a t)),
    derivWithin_fun_const, Pi.zero_apply, map_zero, add_zero,
    add_right_comm, map_add]
  rw [show e.symmL ℝ (γ t) (B t (derivWithin a J t)) = T t (derivWithin a J t) from
    e.symmL_continuousLinearMapAt he _]

end CovariantDerivative
