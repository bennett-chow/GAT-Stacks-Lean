import IndexTheory.Index.KernelRealScalarSystem4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.ScalarPrincipalCutoff
open Filter Set
open scoped Topology ContDiff BigOperators
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Inner direction j, outer direction i; no derivative of G occurs. -/
def principal (G : E → ι → ι → ℝ) (v : ι → E) (w : E → F) (x : E) : F :=
  ∑ i, ∑ j, G x i j • fderiv ℝ (fun y => fderiv ℝ w y (v j)) x (v i)

/-- The exact scalar-principal cutoff commutator. -/
def error (G : E → ι → ι → ℝ) (v : ι → E) (χ : E → ℝ) (w : E → F) (x : E) : F :=
  (2 : ℝ) • (∑ i, ∑ j, G x i j • (fderiv ℝ χ x (v i) • fderiv ℝ w x (v j))) +
    principal G v χ x • w x

private theorem first_smul {χ : E → ℝ} {w : E → F} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hw : DifferentiableAt ℝ w x) (v : E) :
    fderiv ℝ (fun y => χ y • w y) x v =
      χ x • fderiv ℝ w x v + fderiv ℝ χ x v • w x := by
  rw [fderiv_fun_smul hχ hw]
  rfl

/-- Local C2 suffices for every one of the four ordered Leibniz terms. -/
theorem second_smul {χ : E → ℝ} {w : E → F} {x : E}
    (hχ : ContDiffAt ℝ 2 χ x) (hw : ContDiffAt ℝ 2 w x) (v u : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => χ z • w z) y v) x u =
      χ x • fderiv ℝ (fun y => fderiv ℝ w y v) x u +
      fderiv ℝ χ x u • fderiv ℝ w x v +
      fderiv ℝ χ x v • fderiv ℝ w x u +
      fderiv ℝ (fun y => fderiv ℝ χ y v) x u • w x := by
  have hc := hχ.differentiableAt (by norm_num)
  have hu := hw.differentiableAt (by norm_num)
  have hdc : DifferentiableAt ℝ (fun y => fderiv ℝ χ y v) x :=
    (((hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fun y => fderiv ℝ w y v) x :=
    (((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have he : (fun y => fderiv ℝ (fun z => χ z • w z) y v) =ᶠ[𝓝 x]
      fun y => χ y • fderiv ℝ w y v + fderiv ℝ χ y v • w y := by
    filter_upwards [hχ.eventually (by norm_num), hw.eventually (by norm_num)] with y hcy huy
    exact first_smul (hcy.differentiableAt (by norm_num)) (huy.differentiableAt (by norm_num)) v
  rw [he.fderiv_eq, fderiv_fun_add (hc.fun_smul hdu) (hdc.fun_smul hu)]
  change fderiv ℝ (fun y => χ y • fderiv ℝ w y v) x u +
      fderiv ℝ (fun y => fderiv ℝ χ y v • w y) x u = _
  rw [first_smul hc hdu, first_smul hdc hu]
  simp only [add_assoc]

/-- The full symmetric scalar-principal cutoff identity, pointwise on a
local C2 germ. The mixed spinor derivatives are never commuted. -/
theorem principal_cutoff {χ : E → ℝ} {w : E → F} {x : E}
    (G : E → ι → ι → ℝ) (v : ι → E)
    (hG : ∀ i j, G x i j = G x j i)
    (hχ : ContDiffAt ℝ 2 χ x) (hw : ContDiffAt ℝ 2 w x) :
    principal G v (fun y => χ y • w y) x =
      χ x • principal G v w x + error G v χ w x := by
  have hc : (∑ i, ∑ j, G x i j • (fderiv ℝ χ x (v j) • fderiv ℝ w x (v i))) =
      ∑ i, ∑ j, G x i j • (fderiv ℝ χ x (v i) • fderiv ℝ w x (v j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hG j i]))
  simp only [principal, second_smul hχ hw, smul_add, Finset.sum_add_distrib]
  rw [hc]
  rw [error, two_smul]
  simp only [principal, Finset.smul_sum, Finset.sum_smul,
    smul_smul, smul_eq_mul, mul_comm, add_assoc]

/-- Outside the derivative's topological support, the commutator vanishes
without any differentiability assumption on the input function. -/
theorem error_zero_of_notMem_tsupport (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E} (hx : x ∉ tsupport (fderiv ℝ χ)) :
    error G v χ w x = 0 := by
  have he : fderiv ℝ χ =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).mp hx
  have hv : fderiv ℝ χ x = 0 := he.eq_of_nhds
  have hsecond (j : ι) : fderiv ℝ (fun y => fderiv ℝ χ y (v j)) x = 0 := by
    have hh : (fun y => fderiv ℝ χ y (v j)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      he.mono (fun y hy => by simp only [hy,zero_apply,Pi.zero_apply])
    rw [hh.fderiv_eq]
    exact fderiv_const_apply _
  simp only [error,principal,hv,hsecond,zero_apply,zero_smul,
    smul_zero,Finset.sum_const_zero,add_zero]

theorem support_error_subset (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) : Function.support (error G v χ w) ⊆ tsupport (fderiv ℝ χ) := by
  intro x hx
  by_contra hn
  exact hx (error_zero_of_notMem_tsupport G v χ w hn)

/-- Local constancy is a whole-function germ, so every cutoff derivative
vanishes on it. In particular no false conclusion is drawn merely from χ(x)=1. -/
theorem error_zero_of_eventually_const (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E} (c : ℝ)
    (hc : χ =ᶠ[𝓝 x] fun _ => c) : error G v χ w x = 0 := by
  apply error_zero_of_notMem_tsupport G v χ w
  apply (notMem_tsupport_iff_eventuallyEq).mpr
  filter_upwards [hc.fderiv (𝕜 := ℝ)] with y hy
  simpa only [fderiv_const_apply,Pi.zero_apply] using hy

theorem error_eqOn_zero_of_const (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) {U : Set E} (hU : IsOpen U) (c : ℝ)
    (hc : EqOn χ (fun _ => c) U) : EqOn (error G v χ w) 0 U := by
  intro x hx
  exact error_zero_of_eventually_const G v χ w c
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hx,hc⟩)

/-- A pointwise coefficient envelope for the full error. It depends only on
G, the fixed cutoff and the fixed directions, never on w. -/
def envelope (G : E → ι → ι → ℝ) (v : ι → E) (χ : E → ℝ) (x : E) : ℝ :=
  2 * (∑ i, ∑ j, ‖G x i j‖ * ‖fderiv ℝ χ x (v i)‖ * ‖v j‖) +
    ‖principal G v χ x‖

private theorem scalar_bound {a b d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hz : 0 ≤ z) : a*d+b*z ≤ (a+b)*(d+z) := by
  nlinarith [mul_nonneg ha hz,mul_nonneg hb hd]

theorem norm_error_le_envelope (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) (x : E) :
    ‖error G v χ w x‖ ≤ envelope G v χ x * (‖fderiv ℝ w x‖ + ‖w x‖) := by
  have hs : ‖∑ i, ∑ j, G x i j • (fderiv ℝ χ x (v i) • fderiv ℝ w x (v j))‖ ≤
      (∑ i, ∑ j, ‖G x i j‖ * ‖fderiv ℝ χ x (v i)‖ * ‖v j‖) * ‖fderiv ℝ w x‖ := by
    simp only [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,norm_smul]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((fderiv ℝ w x).le_opNorm (v j)) (norm_nonneg (fderiv ℝ χ x (v i)))) (norm_nonneg (G x i j))
    convert h using 1
    ring
  have htwo : ‖(2 : ℝ) • (∑ i, ∑ j, G x i j •
      (fderiv ℝ χ x (v i) • fderiv ℝ w x (v j)))‖ ≤
      2 * ((∑ i, ∑ j, ‖G x i j‖ * ‖fderiv ℝ χ x (v i)‖ * ‖v j‖) * ‖fderiv ℝ w x‖) := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hh : ‖error G v χ w x‖ ≤
      2 * ((∑ i, ∑ j, ‖G x i j‖ * ‖fderiv ℝ χ x (v i)‖ * ‖v j‖) * ‖fderiv ℝ w x‖) +
      ‖principal G v χ x‖ * ‖w x‖ :=
    (norm_add_le _ _).trans (add_le_add htwo (le_of_eq (norm_smul (principal G v χ x) (w x))))
  exact hh.trans (by
    change 2 * ((∑ i, ∑ j, ‖G x i j‖ * ‖fderiv ℝ χ x (v i)‖ * ‖v j‖) * ‖fderiv ℝ w x‖) +
      ‖principal G v χ x‖ * ‖w x‖ ≤ _
    rw [← mul_assoc]
    exact scalar_bound (by positivity) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))

/-- A genuine uniform error bound on a compact ball, with K chosen before
ALL input functions. No input regularity or supplied error bound is needed. -/
theorem exists_closedBall_error_bound [ProperSpace E]
    (G : E → ι → ι → ℝ) (v : ι → E) (χ : E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (x : E) (r : ℝ)
    (hG : ∀ i j, ContinuousOn (fun y => G y i j) (Metric.closedBall x r)) :
    ∃ K ≥ 0, ∀ (w : E → F), ∀ y ∈ Metric.closedBall x r,
      ‖error G v χ w y‖ ≤ K * (‖fderiv ℝ w y‖ + ‖w y‖) := by
  have hd (j : ι) : ContDiff ℝ ∞ (fun y => fderiv ℝ χ y (v j)) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdd (i j : ι) : Continuous (fun y => fderiv ℝ (fun z => fderiv ℝ χ z (v j)) y (v i)) :=
    ((hd j).contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const) |>.continuous
  have hp : ContinuousOn (principal G v χ) (Metric.closedBall x r) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (hG i j).smul (hdd i j).continuousOn
  have he : ContinuousOn (envelope G v χ) (Metric.closedBall x r) := by
    apply ContinuousOn.add
    · apply continuousOn_const.mul
      apply continuousOn_finsetSum
      intro i _
      apply continuousOn_finsetSum
      intro j _
      exact ((hG i j).norm.mul (hd i).continuous.norm.continuousOn).mul continuousOn_const
    · exact hp.norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn he
  refine ⟨max B 0,le_max_right _ _,fun w y hy => ?_⟩
  exact (norm_error_le_envelope G v χ w y).trans (mul_le_mul_of_nonneg_right
    ((Real.le_norm_self _).trans ((hB y hy).trans (le_max_left _ _))) (by positivity))

/-- A scalar-system inequality localizes with an explicit derivative-support
error. This is only the algebraic cutoff step, not a Carleman estimate. -/
theorem cutoff_system_bound (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E} (k K : ℝ)
    (hG : ∀ i j, G x i j = G x j i)
    (hχ : ContDiffAt ℝ 2 χ x) (hw : ContDiffAt ℝ 2 w x)
    (h : ‖principal G v w x‖ ≤ k * (‖fderiv ℝ w x‖ + ‖w x‖))
    (he : ‖error G v χ w x‖ ≤ K * (‖fderiv ℝ w x‖ + ‖w x‖)) :
    ‖principal G v (fun y => χ y • w y) x‖ ≤
      ‖χ x‖ * (k * (‖fderiv ℝ w x‖ + ‖w x‖)) +
        (tsupport (fderiv ℝ χ)).indicator
          (fun y => K * (‖fderiv ℝ w y‖ + ‖w y‖)) x := by
  rw [principal_cutoff G v hG hχ hw]
  have hi : ‖error G v χ w x‖ ≤ (tsupport (fderiv ℝ χ)).indicator
      (fun y => K * (‖fderiv ℝ w y‖ + ‖w y‖)) x := by
    by_cases hx : x ∈ tsupport (fderiv ℝ χ)
    · simpa only [Set.indicator_of_mem hx] using he
    · simp only [Set.indicator_of_notMem hx,error_zero_of_notMem_tsupport G v χ w hx,norm_zero,le_refl]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)) hi)

/-- If the cutoff is constant on an open inner region, its error is supported
in the remaining part of its support. This is a genuine transition region. -/
theorem support_error_subset_transition (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) {U : Set E} (hU : IsOpen U) (c : ℝ)
    (hc : EqOn χ (fun _ => c) U) : Function.support (error G v χ w) ⊆ tsupport χ \ U := by
  intro x hx
  refine ⟨tsupport_fderiv_subset ℝ (support_error_subset G v χ w hx),?_⟩
  intro hxu
  exact hx (error_eqOn_zero_of_const G v χ w hU c hc hxu)

end IndexTheory.Index.ScalarPrincipalCutoff
#lint- only unusedArguments simpNF synTaut
