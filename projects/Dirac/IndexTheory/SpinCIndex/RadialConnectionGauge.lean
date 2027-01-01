import IndexTheory.SpinCIndex.ConnectionColumnCurvature
import DifferentialGeometry.Geometry.Connection.AlongCurve

/-!
# Original parallel inverse-frame sections give radial gauge

The coefficient is the actual pulled-back column connection, defined using
the same covariant derivative, coframe and parameter differential. The proof
uses the original along-curve equation and the velocity of s |-> Phi(s v) at
s=1, retaining the one-sided interval derivative. The endpoint coframe and its
parallel-section property must still be constructed before this bridge closes
a geometric radial-frame producer.
-/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Parallel inverse-frame sections along each actual radial curve imply the
radial gauge equation for the same pulled-back column connection. -/
theorem pulledColumnConnection_radial_zero_of_parallel
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    {Φ : D → M} (v : D)
    (hq : ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ v))
    (hΦ : MDifferentiableAt 𝓘(ℝ, D) I Φ v)
    (hpar : ∀ ξ : F, cov.derivAlongWithin (fun s : ℝ => Φ (s • v))
      (fun s => (q (Φ (s • v))).symm ξ) (Icc 0 1) 1 = 0) :
    pulledColumnConnectionForm cov q Φ v v = 0 := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 (by constructor <;> norm_num)
  have hr : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hrM : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, D)
      (fun s : ℝ => s • v) (Icc 0 1) 1 :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hr.differentiableAt.differentiableWithinAt
  have hΦ' : MDifferentiableAt 𝓘(ℝ, D) I Φ ((1 : ℝ) • v) := by
    simpa only [one_smul] using hΦ
  have hγ := hΦ'.comp_mdifferentiableWithinAt 1 hrM
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1))
    (mfderiv_comp_mfderivWithin 1 hΦ' hrM hu.uniqueMDiffWithinAt)
  have hrd : derivWithin (fun s : ℝ => s • v) (Icc 0 1) 1 = v :=
    hr.hasDerivWithinAt.derivWithin hu
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    mfderivWithin_eq_fderivWithin, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderivWithin_derivWithin, hrd] at hv
  ext ξ
  have hq' := (hq ξ).mdifferentiableAt (by simp)
  have hq'' : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ ((1 : ℝ) • v)) := by
    simpa only [one_smul] using hq'
  have h := (cov.derivAlongWithin_section hγ hq'').symm.trans (hpar ξ)
  simp only [Function.comp_def] at h
  rw [hv] at h
  change columnConnectionForm cov q (Φ v)
    (mfderiv 𝓘(ℝ, D) I Φ v ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) v).symm v)) ξ = 0
  rw [columnConnectionForm_apply cov q hq]
  let b (z : D) : F := q (Φ z) (cov (fun y => (q y).symm ξ) (Φ z)
    (mfderiv 𝓘(ℝ, D) I Φ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))
  have hb : b ((1 : ℝ) • v) = 0 := by
    simpa only [b, map_zero] using congrArg (q (Φ ((1 : ℝ) • v))) h
  rw [one_smul] at hb
  exact hb

end IndexTheory.SpinCIndex
