import Continuation.DeterminantCurvature.Chart.ConnectionForm

/-! # Smooth coefficients of the original connection along a curve family

The time velocity is the actual derivative of each time slice. The existing pulled-back
connection form identifies it with the derivative in the joint parameter/time direction.
-/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem time_velocity_eq {γ : P → ℝ → M} {p : P} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, P × ℝ) I (uncurry γ) (p, t)) :
    mfderiv 𝓘(ℝ, P × ℝ) I (uncurry γ) (p, t)
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, P × ℝ)) (p, t)).symm (0, 1)) =
      mfderiv 𝓘(ℝ, ℝ) I (γ p) t ((NormedSpace.fromTangentSpace t).symm 1) := by
  have hι : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, P × ℝ) (fun r => (p, r)) t := by
    exact mdifferentiableAt_iff_differentiableAt.mpr
      (hasFDerivAt_prodMk_right p t).differentiableAt
  have hι' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P × ℝ) (fun r => (p, r)) t
      ((NormedSpace.fromTangentSpace t).symm 1) =
      (DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, P × ℝ)) (p, t)).symm (0, 1) := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right p t).fderiv]
    rfl
  have h := mfderiv_comp_apply t hγ hι ((NormedSpace.fromTangentSpace t).symm 1)
  rw [hι'] at h
  exact h.symm

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- The actual connection coefficient along each time slice varies jointly smoothly
where the given curve family is smooth and remains in the supplied bundle chart. -/
theorem contDiffOn_connectionForm_along
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {U : Set P} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) {γ : P → ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (uncurry γ) (U ×ˢ J))
    (he : MapsTo (uncurry γ) (U ×ˢ J) e.baseSet) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ =>
      cov.connectionForm e (γ q.1 q.2)
        (mfderiv 𝓘(ℝ, ℝ) I (γ q.1) q.2
          ((NormedSpace.fromTangentSpace q.2).symm 1))) (U ×ˢ J) := by
  have hloc (q : P × ℝ) (hq : q ∈ U ×ˢ J) :
      ContMDiffAt 𝓘(ℝ, P × ℝ) I ∞ (uncurry γ) q :=
    (hγ q hq).contMDiffAt ((hU.prod hJ).mem_nhds hq)
  have hC : ContDiffOn ℝ ∞ (fun q : P × ℝ =>
      chartConnectionForm cov e (uncurry γ) q (0, 1)) (U ×ˢ J) := by
    intro q hq
    exact ((contDiffAt_chartConnectionForm cov hcov e (hloc q hq) (he hq)).clm_apply
      contDiffAt_const).contDiffWithinAt
  apply hC.congr
  intro q hq
  unfold chartConnectionForm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [time_velocity_eq ((hloc q hq).mdifferentiableAt (by simp))]
  rfl

end CovariantDerivative
