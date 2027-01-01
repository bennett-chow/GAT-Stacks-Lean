import IndexTheory.Index.ConvexifiedWeightEnergy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CarlemanBallWeight
open Set Filter ScalarPrincipalCutoff
open scoped Topology ContDiff InnerProductSpace
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A curved weight adapted to an actual known zero ball tangent at p. -/
def base (z p x : E) : ℝ := ‖p-z‖^2 - ‖x-z‖^2 - ‖x-p‖^2

theorem base_smooth (z p : E) : ContDiff ℝ ∞ (base z p) :=
  (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sub
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)

omit [InnerProductSpace ℝ E] in
theorem base_at_center (z p : E) : base z p p = 0 := by
  simp only [base,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]

theorem base_hasFDerivAt (z p x : E) :
    HasFDerivAt (base z p)
      (-(2 • innerSL ℝ (x-z)) - 2 • innerSL ℝ (x-p)) x := by
  convert! ((((hasFDerivAt_id x).sub_const z).norm_sq).const_sub (‖p-z‖^2)).sub
      (((hasFDerivAt_id x).sub_const p).norm_sq) using 1

theorem base_fderiv (z p x v : E) :
    fderiv ℝ (base z p) x v = -2 * ⟪x-z,v⟫_ℝ - 2 * ⟪x-p,v⟫_ℝ := by
  rw [(base_hasFDerivAt z p x).fderiv]
  simp only [sub_apply,neg_apply,
    smul_apply,innerSL_apply_apply]
  ring

theorem base_fderiv_ne_zero {z p : E} (hp : p ≠ z) :
    fderiv ℝ (base z p) p ≠ 0 := by
  intro h
  have hh := base_fderiv z p p (p-z)
  rw [h,zero_apply,sub_self,inner_zero_left,
    real_inner_self_eq_norm_sq] at hh
  have hn : 0 < ‖p-z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- Outside the actual known zero ball the weight has a strict quadratic
drop away from its tangent point. No PDE or vanishing principle is assumed. -/
theorem base_le_outside {z p x : E}
    (hx : x ∉ Metric.ball z (dist p z)) :
    base z p x ≤ -‖x-p‖^2 := by
  have hh : ‖p-z‖ ≤ ‖x-z‖ := by simpa only [Metric.mem_ball,not_lt,dist_eq_norm] using hx
  have hs := mul_self_le_mul_self (norm_nonneg (p-z)) hh
  unfold base
  nlinarith only [hs]

omit [InnerProductSpace ℝ E] in
theorem base_le_annulus {z p x : E} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∉ Metric.ball z (dist p z)) (hxr : r ≤ dist x p) :
    base z p x ≤ -r^2 := by
  have hs := mul_self_le_mul_self hr (show r ≤ ‖x-p‖ by simpa only [dist_eq_norm] using hxr)
  exact (base_le_outside hx).trans (by nlinarith only [hs])

/-- A positive inner neighborhood has a higher base weight than every
possible cutoff error outside the known zero ball. The radius is chosen
before either Carleman parameter. -/
theorem exists_inner_weight_gap (z p : E) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r / 2 ∧
      ∀ x ∈ Metric.closedBall p δ, -r^2 / 2 < base z p x := by
  have hp : -r^2 / 2 < base z p p := by
    rw [base_at_center]
    nlinarith [sq_pos_of_pos hr]
  have hn : {x | -r^2 / 2 < base z p x} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (base_smooth z p).continuous).mem_nhds hp
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨min s (r/2),lt_min hs (by linarith),min_le_right _ _,?_⟩
  intro x hx
  exact hsub ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hx)

omit [InnerProductSpace ℝ E] in
/-- Under the actual conjugation convention the physical weight is
exp(-tau phi), with phi=-exp(lambda f). The two inner exponential levels
are strictly separated before tau is selected. -/
theorem exponential_level_gap {z p x y : E} {r lam : ℝ}
    (hr : 0 < r) (hlam : 0 < lam)
    (hx : -r^2 / 2 < base z p x) (hy : base z p y ≤ -r^2) :
    Real.exp (lam * base z p y) ≤ Real.exp (-lam*r^2) ∧
      Real.exp (-lam*r^2) < Real.exp (-lam*r^2/2) ∧
      Real.exp (-lam*r^2/2) < Real.exp (lam * base z p x) := by
  refine ⟨Real.exp_le_exp.mpr (by nlinarith),Real.exp_lt_exp.mpr ?_,
    Real.exp_lt_exp.mpr (by nlinarith)⟩
  have hh : 0 < lam*r^2 := mul_pos hlam (sq_pos_of_pos hr)
  nlinarith

/-- Construct the fixed compact cutoff, with its entire inner germ equal
to one. Its outer radius fits strictly inside the supplied proof ball. -/
theorem exists_cutoff [FiniteDimensional ℝ E] (p : E) {R : ℝ} (hR : 0 < R) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball p R ∧
      EqOn χ (fun _ => 1) (Metric.ball p (R/4)) := by
  let χ : ContDiffBump p := ⟨R/4,R/2,by linarith,by linarith⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,?_,?_⟩
  · rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp only [χ]; linarith)
  · intro x hx
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

/-- The full scalar cutoff error is zero on every open region where the
original section is zero, independently of the cutoff and coefficient. -/
theorem error_zero_of_eventually_zero (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) {x : E}
    (hw : w =ᶠ[𝓝 x] fun _ => 0) : error G v χ w x = 0 := by
  have hval : w x = 0 := hw.eq_of_nhds
  have hd : fderiv ℝ w x = 0 := by rw [hw.fderiv_eq]; exact fderiv_const_apply _
  simp only [error,hval,hd,zero_apply,smul_zero,
    Finset.sum_const_zero,zero_add]

/-- Genuine cutoff-error level separation. Local constancy, rather than a
single value of the cutoff, removes the inner transition error. -/
theorem error_weight_separation (G : E → ι → ι → ℝ) (v : ι → E)
    (χ : E → ℝ) (w : E → F) (z p : E) (r : ℝ) (hr : 0 < r)
    (hw : EqOn w 0 (Metric.ball z (dist p z)))
    (hχ : EqOn χ (fun _ => 1) (Metric.ball p r)) :
    ∀ x ∈ Function.support (error G v χ w), base z p x ≤ -r^2 := by
  intro x hx
  have hout : x ∉ Metric.ball z (dist p z) := by
    intro h
    apply hx
    apply error_zero_of_eventually_zero
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball z (dist p z),Metric.isOpen_ball.mem_nhds h,hw⟩
  have hann : x ∉ Metric.ball p r := by
    intro h
    exact hx (error_eqOn_zero_of_const G v χ w Metric.isOpen_ball 1 hχ h)
  exact base_le_annulus hr.le hout (by simpa only [Metric.mem_ball,not_lt] using hann)

/-- Positive energy at the tangent point gives one genuine compact proof
ball and a uniform convexification threshold. Positivity elsewhere is derived
by continuity; it is not supplied as a neighborhood premise. -/
theorem exists_positive_energy_ball {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (G : (EuclideanSpace ℝ (Fin d)) → ι → ι → ℝ) (e : ι → (EuclideanSpace ℝ (Fin d)))
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ ∞ f) {p : (EuclideanSpace ℝ (Fin d))} (hp : p ∈ Ω)
    (hpos : 0 < ExponentialPrincipal.energy G e f p) :
    ∃ r m L : ℝ, 0 < r ∧ 0 < m ∧ 0 < L ∧
      Metric.closedBall p r ⊆ Ω ∧
      (∀ x ∈ Metric.closedBall p r, m ≤ ExponentialPrincipal.energy G e f x) ∧
      ∀ lam : ℝ, L ≤ lam → ∀ x ∈ Metric.closedBall p r,
        2*lam^4*Real.exp (lam*f x)^3*m^2 ≤
          -2*MultiplicationTransport.directional
            (WeightedDivergence.weightField G e (ConvexifiedWeightEnergy.negativeExponential f lam))
            e (ExponentialPrincipal.energy G e (ConvexifiedWeightEnergy.negativeExponential f lam)) x := by
  let m := ExponentialPrincipal.energy G e f p / 2
  have hm : 0 < m := by dsimp only [m]; linarith
  have hc := (ConvexifiedWeightEnergy.energy_smoothAt G e (hG p hp) hf.contDiffAt).continuousAt
  have hnear : {x | m < ExponentialPrincipal.energy G e f x} ∈ 𝓝 p :=
    hc.preimage_mem_nhds (Ioi_mem_nhds (by dsimp only [m]; linarith))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hΩ.mem_nhds hp) hnear)
  have hball : Metric.closedBall p r ⊆ Ω := fun x hx => (hsub hx).1
  have hm_lower : ∀ x ∈ Metric.closedBall p r, m ≤ ExponentialPrincipal.energy G e f x :=
    fun x hx => (hsub hx).2.le
  obtain ⟨L,hL,hlead⟩ := ConvexifiedWeightEnergy.exists_uniform_leading_threshold
    (isCompact_closedBall p r) hball G e hG f hf m hm hm_lower
  exact ⟨r,m,L,hr,hm,hL,hball,hm_lower,hlead⟩

end IndexTheory.Index.CarlemanBallWeight
#lint- only unusedArguments simpNF synTaut
