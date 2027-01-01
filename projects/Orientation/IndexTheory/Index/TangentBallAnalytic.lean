import IndexTheory.Index.TangentBallGeometry
import IndexTheory.Index.AbsorbedSystem
import IndexTheory.Index.TangentBallPropagation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.TangentBallAnalytic
open Set Filter MeasureTheory TangentBallGeometry CarlemanBallWeight ExponentialPrincipal
open scoped ContDiff Topology InnerProductSpace
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- Actual tangent-ball continuation from the finite C2 scalar system,
using the constructed curved weight and the proved Carleman/absorption
chain. No continuation or weighted estimate premise is supplied. -/
theorem continuation_of_symmetric {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j=G x j i)
    (ell k : ℝ) (hell : 0 < ell) (hk : 0 ≤ k)
    (hEll : ∀ x ∈ Ω, ∀ ξ : E, ell*‖ξ‖^2 ≤ ∑ i, ∑ j, G x i j*ξ i*ξ j)
    (w : E → F) (hw : ContDiffOn ℝ 2 w Ω)
    (hL : ∀ x ∈ Ω, ‖ScalarPrincipalCutoff.principal G dirs w x‖ ≤ k*(‖fderiv ℝ w x‖+‖w x‖))
    {z p : E} (hp : p ∈ Ω) (hpz : p ≠ z)
    (hzero : EqOn w 0 (Metric.ball z (dist p z))) :
    ∃ δ > 0, EqOn w 0 (Metric.ball p δ) := by
  obtain ⟨R,m,δ,χ,hR,hm,hδ,hδR,hRΩ,henergy,hχ,hχc,hχs,hχone,hgap,hsep⟩ :=
    exists_tangent_weight_data (F := F) hΩ G hG hp hpz ell hell hEll
  have hbound : ∀ x ∈ Metric.closedBall p R,
      ‖ScalarPrincipalCutoff.principal G dirs w x‖ ≤
        k*((∑ j, ‖fderiv ℝ w x (dirs j)‖)+‖w x‖) := by
    intro x hx
    exact (hL x (hRΩ hx)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (EuclideanSobolevFour.norm_le_sum_coordinate (fderiv ℝ w x)) le_rfl) hk)
  obtain ⟨lam,hlam,_,hvan⟩ := AbsorbedSystem.exists_scalar_system_weight (F := F)
    hΩ (isCompact_closedBall p R) hRΩ G hG hGs (base z p) (base_smooth z p)
    ell m hell hm (fun x hx => hEll x (hRΩ hx)) henergy k hk
  have hr4 : 0 < R/4 := by linarith
  have hδr4 : δ < R/4 := by linarith
  have hSK : Metric.closedBall p δ ⊆ Metric.closedBall p R :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hχS : EqOn χ (fun _ => 1) (Metric.closedBall p δ) :=
    hχone.mono (Metric.closedBall_subset_ball hδr4)
  have hab : Real.exp (-lam*(R/4)^2) < Real.exp (-lam*(R/4)^2/2) := by
    apply Real.exp_lt_exp.mpr
    have hpos := mul_pos hlam (sq_pos_of_pos hr4)
    nlinarith
  have hinner : ∀ x ∈ Metric.closedBall p δ,
      Real.exp (-lam*(R/4)^2/2) ≤ Real.exp (lam*base z p x) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hh := mul_lt_mul_of_pos_left (hgap x hx) hlam
    nlinarith only [hh]
  have herror : ∀ x ∈ Function.support (SeparatedCutoffError.density G dirs χ w),
      Real.exp (lam*base z p x) ≤ Real.exp (-lam*(R/4)^2) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hsep w hzero x hx) hlam.le
    nlinarith only [hh]
  have hv := hvan χ hχ (hχs.trans Metric.ball_subset_interior_closedBall) w hw hbound
    (Metric.closedBall p δ) (isCompact_closedBall p δ) hSK hχS
    (Real.exp (-lam*(R/4)^2)) (Real.exp (-lam*(R/4)^2/2)) hab hinner herror
  exact ⟨δ,hδ,hv.2.2.2.mono Metric.ball_subset_interior_closedBall⟩

/-- Local symmetry suffices: the globally symmetric average agrees with
the original scalar principal operator throughout the true domain. -/
theorem continuation {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) Ω)
    (hGs : ∀ x ∈ Ω, ∀ i j, G x i j=G x j i)
    (ell k : ℝ) (hell : 0 < ell) (hk : 0 ≤ k)
    (hEll : ∀ x ∈ Ω, ∀ ξ : E, ell*‖ξ‖^2 ≤ ∑ i, ∑ j, G x i j*ξ i*ξ j)
    (w : E → F) (hw : ContDiffOn ℝ 2 w Ω)
    (hL : ∀ x ∈ Ω, ‖ScalarPrincipalCutoff.principal G dirs w x‖ ≤ k*(‖fderiv ℝ w x‖+‖w x‖))
    {z p : E} (hp : p ∈ Ω) (hpz : p ≠ z)
    (hzero : EqOn w 0 (Metric.ball z (dist p z))) :
    ∃ δ > 0, EqOn w 0 (Metric.ball p δ) := by
  apply continuation_of_symmetric hΩ (symmetricGram G) (symmetricGram_smooth hΩ G hG)
    (symmetricGram_symm G) ell k hell hk _ w hw _ hp hpz hzero
  · intro x hx ξ
    simpa only [symmetricGram_eq G hGs hx] using hEll x hx ξ
  · intro x hx
    simpa only [principal_symmetricGram G hGs w hx] using hL x hx

/-- The exact frozen ordinary real-four tangent-ball analytic contract is
now proved, including its locally symmetric coefficients and C2 solution. -/
theorem real4_tangent_ball_continuation : Spin4.TangentBallKernel4.Real4TangentBallContinuation := by
  intro x r hr G k hk ell hell upper hupper hG hGs hEll w hw hL z p hzp hball hzero
  apply continuation Metric.isOpen_ball G hG hGs ell k hell hk _ w hw hL
    (hball (by simp only [Metric.mem_closedBall,le_refl])) (Ne.symm hzp) hzero
  intro y hy ξ
  simpa only [mul_assoc,mul_comm,mul_left_comm] using (hEll y hy ξ).1

/-- Genuine ordinary local scalar-system UCP, by the already proved
proper-metric propagation theorem and the actual analytic producer. -/
theorem real4_localUCP : Spin4.Real4ConditionalGlobalZero4.Real4ScalarPrincipalLocalUCP :=
  Spin4.TangentBallKernel4.real4_localUCP_of_tangent_ball real4_tangent_ball_continuation

end IndexTheory.Index.TangentBallAnalytic
#lint- only unusedArguments simpNF synTaut
