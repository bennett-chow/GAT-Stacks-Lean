/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.Coframe
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.AlongCurve

/-! # Actual covariant differentiation along a curve in a coframe

Metric compatibility and differentiation of the scalar pairings identify the
coframe-coordinate ODE of an arbitrary differentiable field along a curve.
The curve need not be an immersion, and the field need not extend off it.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CovariantDerivative
section Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- The actual derivative of a field's coframe coordinates along an arbitrary
curve. The pinned coframe connection form has the negative coefficient sign. -/
theorem IsMetricCompatible.deriv_coframe_apply
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff I (I.prod 𝓘(ℝ, F)) 1
      (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V)))
    {γ : ℝ → M} {Z : ∀ t, V (γ t)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hZ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) t) :
    deriv (fun s => q (γ s) (Z s)) t =
      q (γ t) (cov.derivAlongWithin γ Z univ t) +
        cov.coframeConnectionForm q (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1))
          (q (γ t) (Z t)) := by
  have hqm : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) 1
      (fun z : TotalSpace F V => (z.proj, q z.proj z.snd)) := by
    apply contMDiffOn_univ.mp
    simpa only [preimage_univ] using
      LinearIsometryEquiv.contMDiffOn_coframe (fun w => (hq w).contMDiffOn (s := univ))
  have hcoord : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (γ s, q (γ s) (Z s))) t :=
    (hqm.mdifferentiable (by simp) ⟨γ t, Z t⟩).comp t hZ
  have hz : DifferentiableAt ℝ (fun s => q (γ s) (Z s)) t := hcoord.snd.differentiableAt
  let X := mfderiv 𝓘(ℝ, ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1)
  let A := cov.coframeConnectionForm q (γ t) X
  have hsk : star A = -A := hcov.coframeConnectionForm_mem_skewAdjoint q
    (fun w => hq w (γ t)) X
  apply ext_inner_left ℝ
  intro w
  have hi := hcov.derivAlongWithin_inner (J := univ)
    (((hq w (γ t)).mdifferentiableAt (by simp)).comp t hγ).mdifferentiableWithinAt
    hZ.mdifferentiableWithinAt
  rw [derivWithin_univ, cov.derivAlongWithin_section hγ.mdifferentiableWithinAt
    ((hq w (γ t)).mdifferentiableAt (by simp)), mfderivWithin_univ] at hi
  have he (s : ℝ) : inner ℝ ((q (γ s)).symm w) (Z s) =
      inner ℝ w (q (γ s) (Z s)) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      ((q (γ s)).inner_map_map ((q (γ s)).symm w) (Z s)).symm
  simp only [he] at hi
  rw [(hasDerivAt_const t w |>.inner ℝ hz.hasDerivAt).deriv] at hi
  simp only [inner_zero_left, add_zero] at hi
  have hw := cov.coframeConnectionForm_apply q (fun v => hq v (γ t)) X w
  rw [cov.connector_mfderiv_section ((hq w (γ t)).mdifferentiableAt (by simp))] at hw
  have hAw : q (γ t) (cov (fun y => (q y).symm w) (γ t) X) = -A w := by
    exact neg_eq_iff_eq_neg.mp hw.symm
  have hskw : inner ℝ (A w) (q (γ t) (Z t)) =
      -inner ℝ w (A (q (γ t) (Z t))) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hsk, neg_apply, inner_neg_right]
  rw [← (q (γ t)).inner_map_map, hAw, inner_neg_left, hskw, neg_neg] at hi
  rw [← (q (γ t)).inner_map_map ((q (γ t)).symm w)
    (cov.derivAlongWithin γ Z univ t), LinearIsometryEquiv.apply_symm_apply] at hi
  rw [inner_add_right]
  exact hi.trans (add_comm _ _)

end Manifold

section VectorBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]

/-- A genuinely parallel field solves the negative positive-coefficient ODE
in any smooth orthonormal coframe on a vector-space base. -/
theorem IsMetricCompatible.deriv_coframe_apply_of_parallel
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V)))
    {γ : ℝ → E} {Z : ∀ t, V (γ t)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t)
    (hZ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) t)
    (hp : cov.derivAlongWithin γ Z univ t = 0) :
    deriv (fun s => q (γ s) (Z s)) t =
      -cov.coframeCoefficients q (γ t) (deriv γ t) (q (γ t) (Z t)) := by
  rw [hcov.deriv_coframe_apply q hq hγ.mdifferentiableAt hZ, hp, map_zero, zero_add]
  simp only [coframeCoefficients, neg_apply, ContinuousLinearMap.comp_apply, neg_neg]
  congr 2
  rw [mfderiv_eq_fderiv]
  rfl

end VectorBase
end CovariantDerivative
