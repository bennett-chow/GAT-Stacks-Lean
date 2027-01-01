import Continuation.SignatureBallIntegral.Model
import Continuation.SignatureDeRhamLocal.Primitive
import Continuation.SignatureOrientedSimplex.Diffeomorph
import Continuation.SignatureSupportedPeriod.Local

/-! The period on a supported parameter simplex as its positive Pi-coordinate integral. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open Set TopologicalSpace MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory.DeRham
namespace OrientedBallParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)

private theorem closedBall_subset_domain {r : ℝ} (hr : r ≤ 1) :
    Metric.closedBall (0 : Fin (m + 1) → ℝ) r ⊆ ψ.domain :=
  (Metric.closedBall_subset_closedBall hr).trans ψ.closedBall_subset

def parameterPullback (η : DifferentialForm I M (m + 1)) :
    DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) ψ.domainOpens (m + 1) :=
  pullback (fun x : ψ.domainOpens => ψ.toFun x)
    (ψ.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun x => x.property)) η

theorem parameterPullback_apply (η : DifferentialForm I M (m + 1))
    (x : ψ.domainOpens) : ψ.parameterPullback η x = pullbackModel η ψ.toFun x := by
  let J := 𝓘(ℝ, Fin (m + 1) → ℝ)
  have hd : MDifferentiableAt J I ψ.toFun (x : Fin (m + 1) → ℝ) :=
    ((ψ.contMDiffOn _ x.2).contMDiffAt (ψ.isOpen_domain.mem_nhds x.2)).mdifferentiableAt
      (by simp)
  have h := mfderiv_comp (I := J) (I' := J) (I'' := I) x (g := ψ.toFun)
    (f := (Subtype.val : ψ.domainOpens → _)) hd
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
  rw [TauCeti.Manifold.mfderiv_subtype_val] at h
  exact congrArg (fun A => (η (ψ.toFun x)).compContinuousLinearMap A) h

private theorem pullbackModel_eq_zero_of_not_mem_ball
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ ψ.domain) (hxr : x ∉ Metric.ball 0 r) :
    pullbackModel η ψ.toFun x = 0 := by
  have hzero : η (ψ.toFun x) = 0 := by
    apply eq_zero_of_not_mem_formTSupport
    intro h
    obtain ⟨y, hy, heq⟩ := hsupp h
    have hyD := ψ.closedBall_subset_domain hr (Metric.ball_subset_closedBall hy)
    exact hxr ((ψ.injOn hyD hx heq) ▸ hy)
  unfold pullbackModel
  rw [hzero]
  ext v
  rfl

private theorem extend_parameterPullback_eq_zero
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r)
    {x : Fin (m + 1) → ℝ} (hx : x ∉ Metric.closedBall 0 r) :
    extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.parameterPullback η) x = 0 := by
  by_cases hxD : x ∈ ψ.domain
  · rw [extendByZero_of_mem _ _ hxD, ψ.parameterPullback_apply]
    exact ψ.pullbackModel_eq_zero_of_not_mem_ball hr η hsupp hxD
      (fun h => hx (Metric.ball_subset_closedBall h))
  · exact dite_eq_right hxD

private theorem contDiff_extend_parameterPullback
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    ContDiff ℝ ∞ (extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.parameterPullback η)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ ψ.domain
  · exact (contDiffOn_extendByZero_modelSpace ψ.domainOpens (ψ.parameterPullback η)).contDiffAt
      (ψ.isOpen_domain.mem_nhds hx)
  · have hxK : x ∉ Metric.closedBall (0 : Fin (m + 1) → ℝ) r :=
      fun h => hx (ψ.closedBall_subset_domain hr h)
    have he : extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.parameterPullback η) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hxK] with y hy
      exact ψ.extend_parameterPullback_eq_zero hr η hsupp hy
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem integralSimplex_eq_integralSimplex_extend_parameterPullback
    {r : ℝ} (hr : r ≤ 1) (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    integralSimplex η ψ.simplex =
      integralSimplex (DifferentialForm.ofContDiff
        (extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.parameterPullback η))
        (ψ.contDiff_extend_parameterPullback hr η hsupp)) (tauSimplex (m + 1)) := by
  let δ := DifferentialForm.ofContDiff
    (extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.parameterPullback η))
    (ψ.contDiff_extend_parameterPullback hr η hsupp)
  calc integralSimplex η ψ.simplex = integralStd (pullbackModel η (ψ.toFun ∘ tauMap (m + 1))) :=
        (integralStd_pullbackModel_eq_integralSimplex η ψ.simplex (fun _ => rfl)).symm
    _ = integralStd (pullbackModel δ (tauMap (m + 1))) := by
      apply integralStd_congr
      intro x hx
      rw [pullbackModel_comp_of_mdifferentiableAt η
        ((ψ.contMDiffOn.contMDiffAt
          (ψ.isOpen_domain.mem_nhds (ψ.tauMap_mem x hx))).mdifferentiableAt
          (by simp)) ((contDiff_tauMap (m + 1)).differentiable (by simp) x)]
      change _ = (δ (tauMap (m + 1) x)).compContinuousLinearMap
        (mfderiv _ _ (tauMap (m + 1)) x)
      rw [mfderiv_eq_fderiv]
      change _ = (extendByZero _ (ψ.parameterPullback η)
        (tauMap (m + 1) x)).compContinuousLinearMap _
      rw [extendByZero_of_mem _ _ (ψ.tauMap_mem x hx), ψ.parameterPullback_apply]
      rfl
    _ = integralSimplex δ (tauSimplex (m + 1)) :=
        integralStd_pullbackModel_eq_integralSimplex δ (tauSimplex (m + 1)) (fun _ => rfl)


/-- The supported manifold form and its coefficient-one parameter simplex give the same
real integral on the model, with its standard ordered coordinates. -/
theorem integralSimplex_eq_parameterIntegral {r : ℝ} (hr : r ≤ 1 / ((m : ℝ) + 1))
    (η : DifferentialForm I M (m + 1)) (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    integralSimplex η ψ.simplex =
      ∫ y, extendByZero 𝓘(ℝ, Fin (m + 1) → ℝ) (ψ.parameterPullback η) y (stdBasis (m + 1)) := by
  have hr1 : r ≤ 1 := hr.trans (by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [ψ.integralSimplex_eq_integralSimplex_extend_parameterPullback hr1 η hsupp]
  apply integralSimplex_tau_of_support
  intro y hy
  have hyn : ‖y‖ ≤ r := by
    by_contra h
    exact hy (ψ.extend_parameterPullback_eq_zero hr1 η hsupp
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using h))
  constructor
  · intro i
    have h := (norm_le_pi_norm y i).trans (hyn.trans hr1)
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  · calc ∑ i, y i ≤ ∑ _i : Fin (m + 1), r := Finset.sum_le_sum fun i _ =>
          (le_abs_self _).trans ((norm_le_pi_norm y i).trans hyn)
      _ = ((m : ℝ) + 1) * r := by simp
      _ ≤ 1 := by
        have hm : 0 < (m : ℝ) + 1 := by positivity
        simpa only [mul_comm] using (le_div_iff₀ hm).mp hr

end OrientedBallParam
end IndexTheory.DeRham
