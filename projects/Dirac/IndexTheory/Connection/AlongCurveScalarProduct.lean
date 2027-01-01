import DifferentialGeometry.Geometry.Connection.AlongCurve

/-! # Scalar multiplication for covariant derivatives along curves -/
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- The scalar product rule on an arbitrary parameter domain, including endpoints. -/
theorem derivAlongWithin_smul (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)} {f : ℝ → ℝ} {J : Set ℝ} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f J t)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J t) :
    cov.derivAlongWithin γ (fun s => f s • Z s) J t =
      f t • cov.derivAlongWithin γ Z J t + derivWithin f J t • Z t := by
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ t)
  have hz : DifferentiableWithinAt ℝ
      (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) J t := by
    have h := (e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ
    apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    apply h.2.congr_of_eventuallyEq
    · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds he)] with s hs
      exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)
    · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z t)
  simp only [derivAlongWithin, map_smul]
  change e.symmL ℝ (γ t)
    (derivWithin (fun s => f s • e.continuousLinearMapAt ℝ (γ s) (Z s)) J t +
      f t • cov.connectionForm e (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1))
        (e.continuousLinearMapAt ℝ (γ t) (Z t))) = _
  have hd := derivWithin_smul hf hz
  change derivWithin (fun s => f s • e.continuousLinearMapAt ℝ (γ s) (Z s)) J t = _ at hd
  rw [hd]
  simp only [map_add, map_smul, smul_add, e.symmL_continuousLinearMapAt he]
  abel

end CovariantDerivative
