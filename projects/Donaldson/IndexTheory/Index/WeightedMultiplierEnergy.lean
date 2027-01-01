import IndexTheory.Index.ScalarSystemEnergy
import IndexTheory.Index.ExponentialPrincipal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.WeightedMultiplierEnergy
open Set Filter MeasureTheory DivergencePrincipal ScalarSystemEnergy
open scoped ContDiff Topology BigOperators InnerProductSpace
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "D" => EuclideanSpace ℝ (Fin d)

def gramEnergy (G : D → ι → ι → ℝ) (e : ι → D) (w : D → F) (x : D) : ℝ :=
  ∑ i, ∑ j, G x i j * ⟪fderiv ℝ w x (e i),fderiv ℝ w x (e j)⟫_ℝ

def crossTerm (G : D → ι → ι → ℝ) (e : ι → D) (a : D → ℝ) (w : D → F) (x : D) : ℝ :=
  ∑ i, ∑ j, G x i j * fderiv ℝ a x (e i) * ⟪w x,fderiv ℝ w x (e j)⟫_ℝ

/-- Exact weighted divergence integration by parts. All three integrabilities
come from genuine compact support and local C1 coefficients. -/
theorem weighted_identity {Ω : Set D} (hΩ : IsOpen Ω)
    (G : D → ι → ι → ℝ) (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (e : ι → D) (a : D → ℝ) (ha : ContDiff ℝ 2 a)
    (w : D → F) (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    Integrable (fun x => a x * gramEnergy G e w x) volume ∧
    Integrable (fun x => a x * ⟪w x,divergence G e w x⟫_ℝ) volume ∧
    Integrable (crossTerm G e a w) volume ∧
    (∫ x, a x * gramEnergy G e w x) =
      -(∫ x, a x * ⟪w x,divergence G e w x⟫_ℝ) - ∫ x, crossTerm G e a w x := by
  have hv := ha.smul hw
  have hvΩ : tsupport (fun x => a x • w x) ⊆ Ω := (tsupport_smul_subset_right a w).trans hwΩ
  have hi := integration_energy hΩ G hG e (fun x => a x • w x) w hv hw hwc.smul_left hvΩ
  have haG (i j : ι) : ContDiffOn ℝ 1 (fun x => a x * G x i j) Ω :=
    (ha.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffOn.mul (hG i j)
  have hiG := integration_energy hΩ (fun x i j => a x * G x i j) haG e w w hw hw hwc hwΩ
  have hgram : Integrable (fun x => a x * gramEnergy G e w x) volume := by
    convert hiG.2.1 using 1
    ext x
    simp only [gramEnergy,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he (x : D) : (∑ i, ∑ j, G x i j *
      ⟪fderiv ℝ (fun y => a y • w y) x (e i),fderiv ℝ w x (e j)⟫_ℝ) =
      a x * gramEnergy G e w x + crossTerm G e a w x := by
    rw [fderiv_fun_smul (ha.differentiable (by norm_num) x) (hw.differentiable (by norm_num) x)]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,inner_add_left,
      real_inner_smul_left,gramEnergy,crossTerm,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring)
  have hc : Integrable (crossTerm G e a w) volume := by
    convert hi.2.1.sub hgram using 1
    ext x
    simp only [Pi.sub_apply,he]
    ring
  have hp : Integrable (fun x => a x * ⟪w x,divergence G e w x⟫_ℝ) volume := by
    simpa only [real_inner_smul_left] using hi.1
  refine ⟨hgram,hp,hc,?_⟩
  have heq := hi.2.2
  simp only [real_inner_smul_left,he] at heq
  rw [integral_add hgram hc] at heq
  linarith

/-- The exact exponential derivative is kept inside the weighted cross term. -/
theorem exponential_cross (G : D → ι → ι → ℝ) (e : ι → D)
    {f : D → ℝ} {x : D} (hf : DifferentiableAt ℝ f x) (lam : ℝ) (w : D → F) :
    crossTerm G e (fun y => Real.exp (lam * f y)) w x =
      lam * Real.exp (lam * f x) * crossTerm G e f w x := by
  simp only [crossTerm,ExponentialPrincipal.first_exp hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact exponential-weighted identity; no ratio of maximum/minimum weights. -/
theorem exponential_identity {Ω : Set D} (hΩ : IsOpen Ω)
    (G : D → ι → ι → ℝ) (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (e : ι → D) (f : D → ℝ) (hf : ContDiff ℝ 2 f) (lam : ℝ)
    (w : D → F) (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    Integrable (fun x => Real.exp (lam * f x) * gramEnergy G e w x) volume ∧
    Integrable (fun x => Real.exp (lam * f x) * ⟪w x,divergence G e w x⟫_ℝ) volume ∧
    Integrable (fun x => lam * Real.exp (lam * f x) * crossTerm G e f w x) volume ∧
    (∫ x, Real.exp (lam * f x) * gramEnergy G e w x) =
      -(∫ x, Real.exp (lam * f x) * ⟪w x,divergence G e w x⟫_ℝ) -
        ∫ x, lam * Real.exp (lam * f x) * crossTerm G e f w x := by
  have h := weighted_identity hΩ G hG e (fun x => Real.exp (lam * f x))
    ((contDiff_const.mul hf).exp) w hw hwc hwΩ
  have he := funext (fun x => exponential_cross G e (hf.differentiable (by norm_num) x) lam w)
  rw [he] at h
  exact h


/-- Positive exponential weights preserve the actual vector Gram coercivity
under the integral, with no extremum ratio of exponential weights. -/
theorem exponential_coercivity [FiniteDimensional ℝ F] {Ω : Set D} (hΩ : IsOpen Ω)
    (G : D → Fin d → Fin d → ℝ) (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (e : Fin d → D) (f : D → ℝ) (hf : ContDiff ℝ 2 f) (lam : ℝ)
    (w : D → F) (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω)
    (ell : ℝ) (hell : ∀ x ∈ tsupport w, ∀ ξ : D,
      ell * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G x i j * ξ i * ξ j) :
    Integrable (fun x => Real.exp (lam * f x) *
      (∑ i, ‖fderiv ℝ w x (e i)‖ ^ 2)) volume ∧
    Integrable (fun x => Real.exp (lam * f x) * gramEnergy G e w x) volume ∧
    ell * (∫ x, Real.exp (lam * f x) * (∑ i, ‖fderiv ℝ w x (e i)‖ ^ 2)) ≤
      ∫ x, Real.exp (lam * f x) * gramEnergy G e w x := by
  have hi := exponential_identity hΩ G hG e f hf lam w hw hwc hwΩ
  have hg : Integrable (fun x => Real.exp (lam * f x) *
      (∑ i, ‖fderiv ℝ w x (e i)‖ ^ 2)) volume := by
    simp only [Finset.mul_sum]
    apply integrable_finsetSum
    intro i _
    have hc : HasCompactSupport (fun x => ‖fderiv ℝ w x (e i)‖ ^ 2) := by
      apply (hwc.fderiv_apply ℝ (e i)).mono
      intro x hx he
      apply hx
      simp only [he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    exact ((Real.continuous_exp.comp (continuous_const.mul hf.continuous)).mul
      (((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport hc.mul_left
  refine ⟨hg,hi.1,?_⟩
  rw [← integral_const_mul]
  apply integral_mono (hg.const_mul ell) hi.1
  intro x
  by_cases hx : x ∈ tsupport w
  · have hh := mul_le_mul_of_nonneg_left
      (vector_gram_lower_bound_inner (G x) ell (hell x hx) (fun i => fderiv ℝ w x (e i)))
      (Real.exp_pos (lam * f x)).le
    exact (show _ = _ by ring).trans_le hh
  · simp only [gramEnergy,fderiv_of_notMem_tsupport ℝ hx,zero_apply,norm_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0),inner_zero_left,mul_zero,Finset.sum_const_zero,le_refl]

end IndexTheory.Index.WeightedMultiplierEnergy
#lint- only unusedArguments simpNF synTaut
