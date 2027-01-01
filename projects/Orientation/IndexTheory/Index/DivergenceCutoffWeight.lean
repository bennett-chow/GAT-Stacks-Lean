import IndexTheory.Index.CarlemanBallWeight
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DivergenceCutoffWeight
open Set Filter ScalarPrincipalCutoff DivergencePrincipal CarlemanBallWeight
open scoped ContDiff Topology
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- The additional variable-Gram derivative term in the true divergence
cutoff commutator. -/
def driftCutoff (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) (x : E) : F :=
  ∑ i, ∑ j, (fderiv ℝ (fun y => G y i j) x (e i) * fderiv ℝ χ x (e j)) • w x

def cutoffError (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) (x : E) : F :=
  ScalarPrincipalCutoff.error G e χ w x + driftCutoff G e χ w x

theorem correction_cutoff (G : E → ι → ι → ℝ) (e : ι → E)
    {χ : E → ℝ} {w : E → F} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hw : DifferentiableAt ℝ w x) :
    correction G e (fun y => χ y • w y) x =
      χ x • correction G e w x + driftCutoff G e χ w x := by
  rw [correction,fderiv_fun_smul hχ hw]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_add,Finset.sum_add_distrib,correction,driftCutoff,
    Finset.smul_sum,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

/-- The complete local product rule for the SAME divergence operator.
No coefficient derivative is discarded. -/
theorem divergence_cutoff (G : E → ι → ι → ℝ) (e : ι → E)
    {χ : E → ℝ} {w : E → F} {x : E}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hGs : ∀ i j, G x i j = G x j i)
    (hχ : ContDiffAt ℝ 2 χ x) (hw : ContDiffAt ℝ 2 w x) :
    divergence G e (fun y => χ y • w y) x =
      χ x • divergence G e w x + cutoffError G e χ w x := by
  rw [divergence_eq G e (w := fun y => χ y • w y) hG (hχ.smul hw),divergence_eq G e hG hw,
    principal_cutoff G e hGs hχ hw,correction_cutoff G e
      (hχ.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num))]
  simp only [smul_add,cutoffError]
  abel

theorem cutoffError_zero_of_eventually_zero (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E} (hw : w =ᶠ[𝓝 x] fun _ => 0) :
    cutoffError G e χ w x = 0 := by
  rw [cutoffError,CarlemanBallWeight.error_zero_of_eventually_zero G e χ w hw]
  simp only [driftCutoff,hw.eq_of_nhds,smul_zero,Finset.sum_const_zero,zero_add]

theorem cutoffError_zero_of_eventually_const (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E} (c : ℝ)
    (hχ : χ =ᶠ[𝓝 x] fun _ => c) : cutoffError G e χ w x = 0 := by
  have hd : fderiv ℝ χ x = 0 := by rw [hχ.fderiv_eq]; exact fderiv_const_apply _
  rw [cutoffError,ScalarPrincipalCutoff.error_zero_of_eventually_const G e χ w c hχ]
  simp only [driftCutoff,hd,zero_apply,mul_zero,zero_smul,Finset.sum_const_zero,zero_add]

theorem cutoffError_support (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) : Function.support (cutoffError G e χ w) ⊆ tsupport χ := by
  intro x hx
  by_contra hn
  exact hx (cutoffError_zero_of_eventually_const G e χ w 0
    ((notMem_tsupport_iff_eventuallyEq).mp hn))

/-- The full divergence cutoff error obeys the same genuine tangent-ball
weight drop, including its additional derivative-Gram term. -/
theorem cutoffError_weight_separation {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (G : D → ι → ι → ℝ) (e : ι → D)
    (χ : D → ℝ) (w : D → F) (z p : D) (r : ℝ) (hr : 0 < r)
    (hw : EqOn w 0 (Metric.ball z (dist p z)))
    (hχ : EqOn χ (fun _ => 1) (Metric.ball p r)) :
    ∀ x ∈ Function.support (cutoffError G e χ w), base z p x ≤ -r^2 := by
  intro x hx
  have hout : x ∉ Metric.ball z (dist p z) := by
    intro h
    apply hx
    apply cutoffError_zero_of_eventually_zero
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball z (dist p z),Metric.isOpen_ball.mem_nhds h,hw⟩
  have hann : x ∉ Metric.ball p r := by
    intro h
    apply hx
    apply cutoffError_zero_of_eventually_const G e χ w 1
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball p r,Metric.isOpen_ball.mem_nhds h,hχ⟩
  exact base_le_annulus hr.le hout (by simpa only [Metric.mem_ball,not_lt] using hann)

end IndexTheory.Index.DivergenceCutoffWeight
#lint- only unusedArguments simpNF synTaut
