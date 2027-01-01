import IndexTheory.Index.DivergenceCutoffWeight
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SeparatedCutoffError
open Set Filter MeasureTheory ScalarPrincipalCutoff DivergenceCutoffWeight CarlemanBallWeight
open scoped Topology ContDiff BigOperators
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- The separate derivative-cutoff value term, without any cancellation
against the divergence commutator. -/
def derivativeValue (e : ι → E) (χ : E → ℝ) (w : E → F) (i : ι) (x : E) : F :=
  fderiv ℝ χ x (e i) • w x

/-- A nonnegative fixed error density retaining both required families. -/
def density (G : E → ι → ι → ℝ) (e : ι → E) (χ : E → ℝ) (w : E → F) (x : E) : ℝ :=
  ‖cutoffError G e χ w x‖^2 + ∑ i, ‖derivativeValue e χ w i x‖^2

theorem density_nonneg (G : E → ι → ι → ℝ) (e : ι → E) (χ : E → ℝ) (w : E → F) (x : E) :
    0 ≤ density G e χ w x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

omit [Fintype ι] in
theorem derivativeValue_zero_of_eventually_const (e : ι → E) (χ : E → ℝ) (w : E → F)
    {x : E} (c : ℝ) (hχ : χ =ᶠ[𝓝 x] fun _ => c) (i : ι) : derivativeValue e χ w i x=0 := by
  have hd : fderiv ℝ χ x=0 := by rw [hχ.fderiv_eq]; exact fderiv_const_apply _
  simp only [derivativeValue,hd,zero_apply,zero_smul]

omit [Fintype ι] in
theorem derivativeValue_support (e : ι → E) (χ : E → ℝ) (w : E → F) (i : ι) :
    Function.support (derivativeValue e χ w i) ⊆ tsupport χ ∩ Function.support w := by
  intro x hx
  constructor
  · by_contra hn
    exact hx (derivativeValue_zero_of_eventually_const e χ w 0
      ((notMem_tsupport_iff_eventuallyEq).mp hn) i)
  · intro hwx
    exact hx (by simp only [derivativeValue,hwx,smul_zero])

theorem density_zero_of_eventually_const (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E} (c : ℝ) (hχ : χ =ᶠ[𝓝 x] fun _ => c) :
    density G e χ w x=0 := by
  simp only [density,cutoffError_zero_of_eventually_const G e χ w c hχ,
    derivativeValue_zero_of_eventually_const e χ w c hχ,norm_zero,
    zero_pow (by norm_num : (2:ℕ) ≠ 0),Finset.sum_const_zero,add_zero]

theorem density_zero_of_eventually_zero (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E} (hw : w =ᶠ[𝓝 x] fun _ => 0) :
    density G e χ w x=0 := by
  simp only [density,cutoffError_zero_of_eventually_zero G e χ w hw,
    derivativeValue,hw.eq_of_nhds,smul_zero,norm_zero,
    zero_pow (by norm_num : (2:ℕ) ≠ 0),Finset.sum_const_zero,add_zero]

theorem density_support (G : E → ι → ι → ℝ) (e : ι → E) (χ : E → ℝ) (w : E → F) :
    Function.support (density G e χ w) ⊆ tsupport χ := by
  intro x hx
  by_contra hn
  exact hx (density_zero_of_eventually_const G e χ w 0 ((notMem_tsupport_iff_eventuallyEq).mp hn))

/-- Both fixed error families have the SAME curved level drop. Whole
constant/zero germs are used; a pointwise cutoff value is not sufficient. -/
theorem density_weight_separation (G : E → ι → ι → ℝ) (e : ι → E)
    (χ : E → ℝ) (w : E → F) (z p : E) (r : ℝ) (hr : 0 < r)
    (hw : EqOn w 0 (Metric.ball z (dist p z)))
    (hχ : EqOn χ (fun _ => 1) (Metric.ball p r)) :
    ∀ x ∈ Function.support (density G e χ w), base z p x ≤ -r^2 := by
  intro x hx
  have hout : x ∉ Metric.ball z (dist p z) := by
    intro h
    exact hx (density_zero_of_eventually_zero G e χ w
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball z (dist p z),Metric.isOpen_ball.mem_nhds h,hw⟩))
  have hann : x ∉ Metric.ball p r := by
    intro h
    exact hx (density_zero_of_eventually_const G e χ w 1
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball p r,Metric.isOpen_ball.mem_nhds h,hχ⟩))
  exact base_le_annulus hr.le hout (by simpa only [Metric.mem_ball,not_lt] using hann)

private theorem partial_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hf.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The combined fixed error is continuous on the true coefficient domain.
Only C1 of the original section and coefficient is needed for this error. -/
theorem density_continuousOn {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (w : E → F) (hw : ContDiffOn ℝ 1 w Ω) :
    ContinuousOn (density G e χ w) Ω := by
  have hg (i j : ι) : ContinuousOn (fun x => G x i j) Ω := (hG i j).continuousOn
  have hdg (i j : ι) : ContinuousOn (fun x => fderiv ℝ (fun y => G y i j) x (e i)) Ω :=
    ((hG i j).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdc (i : ι) : Continuous (fun x => fderiv ℝ χ x (e i)) := (partial_smooth hχ (e i)).continuous
  have hddc (i j : ι) : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (e j)) x (e i)) :=
    (partial_smooth (partial_smooth hχ (e j)) (e i)).continuous
  have hdw (i : ι) : ContinuousOn (fun x => fderiv ℝ w x (e i)) Ω :=
    (hw.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hw0 := hw.continuousOn
  unfold density cutoffError driftCutoff ScalarPrincipalCutoff.error ScalarPrincipalCutoff.principal derivativeValue
  fun_prop

/-- Fixed compact integrability is produced from the genuine supported
cutoff and local coefficient/section regularity; it is not a supplied error
integral premise. -/
theorem density_integrable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (G : (EuclideanSpace ℝ (Fin d)) → ι → ι → ℝ) (e : ι → (EuclideanSpace ℝ (Fin d)))
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ω) (w : (EuclideanSpace ℝ (Fin d)) → F) (hw : ContDiffOn ℝ 1 w Ω) :
    Integrable (density G e χ w) volume := by
  have hc := (density_continuousOn hΩ G e hG χ hχ w hw).mono hχΩ
  apply (hc.integrableOn_compact hχc).integrable_of_forall_notMem_eq_zero
  intro x hx
  exact not_ne_iff.mp (fun h => hx (density_support G e χ w h))

/-- The exact physical-weight bound on the nonnegative fixed density. -/
theorem weighted_density_integrable_bound {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (G : (EuclideanSpace ℝ (Fin d)) → ι → ι → ℝ) (e : ι → (EuclideanSpace ℝ (Fin d)))
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ω) (w : (EuclideanSpace ℝ (Fin d)) → F) (hw : ContDiffOn ℝ 1 w Ω)
    (ψ : (EuclideanSpace ℝ (Fin d)) → ℝ) (hψ : Continuous ψ) (a τ : ℝ) (hτ : 0 ≤ τ)
    (hlevel : ∀ x ∈ Function.support (density G e χ w), ψ x ≤ a) :
    Integrable (fun x => Real.exp (2*τ*ψ x)*density G e χ w x) volume ∧
    (∫ x, Real.exp (2*τ*ψ x)*density G e χ w x) ≤
      Real.exp (2*τ*a)*(∫ x, density G e χ w x) := by
  have hi := density_integrable hΩ G e hG χ hχ hχc hχΩ w hw
  have hcont : Continuous (fun x => Real.exp (2*τ*ψ x)) := by fun_prop
  have hc := hcont.continuousOn.mul ((density_continuousOn hΩ G e hG χ hχ w hw).mono hχΩ)
  have hwi : Integrable (fun x => Real.exp (2*τ*ψ x)*density G e χ w x) volume := by
    apply (hc.integrableOn_compact hχc).integrable_of_forall_notMem_eq_zero
    intro x hx
    have hz : density G e χ w x=0 := not_ne_iff.mp (fun h => hx (density_support G e χ w h))
    change Real.exp (2*τ*ψ x)*density G e χ w x=0
    rw [hz,mul_zero]
  refine ⟨hwi,?_⟩
  rw [← integral_const_mul]
  apply integral_mono hwi (hi.const_mul _)
  intro x
  by_cases hx : x ∈ Function.support (density G e χ w)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hlevel x hx) (by positivity))) (density_nonneg G e χ w x)
  · change Real.exp (2*τ*ψ x)*density G e χ w x ≤ Real.exp (2*τ*a)*density G e χ w x
    rw [not_ne_iff.mp hx,mul_zero,mul_zero]
end IndexTheory.Index.SeparatedCutoffError
#lint- only unusedArguments simpNF synTaut
