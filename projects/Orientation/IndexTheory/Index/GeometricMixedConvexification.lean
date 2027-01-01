import IndexTheory.Index.GeometricGradientConvexification
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.GeometricMixedConvexification
open Filter Set CorrectedTransport WeightedDivergence WeightedDivergenceEnergy ExponentialPrincipal
  ConvexifiedWeightEnergy FiniteGradientConvexification GeometricGradientConvexification
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem partial_smooth {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem divergence_smoothAt {q : ι → E → ℝ} {x : E}
    (hq : ∀ i, ContDiffAt ℝ ∞ (q i) x) (e : ι → E) :
    ContDiffAt ℝ ∞ (fieldDivergence q e) x := by
  apply ContDiffAt.sum
  intro i _
  exact partial_smooth (hq i) (e i)

theorem divergence_negativeExponential {Ω : Set E} (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) (hx : x ∈ Ω) (lam : ℝ) :
    fieldDivergence (weightField G e (negativeExponential f lam)) e x =
      -lam*Real.exp (lam*f x)*fieldDivergence (weightField G e f) e x -
        lam^2*Real.exp (lam*f x)*energy G e f x := by
  unfold fieldDivergence
  simp_rw [derivative_weightField G e hG f hf x hx]
  have hp := field_pairing_self G e f x
  calc
    _ = -lam*Real.exp (lam*f x)*(∑ i, fderiv ℝ (weightField G e f i) x (e i)) -
        lam^2*Real.exp (lam*f x)*(∑ i, weightField G e f i x * fderiv ℝ f x (e i)) := by
      simp only [Finset.mul_sum,Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hp]

/-- The actual derivative of div(q_phi) is a cubic polynomial in lambda,
with every original variable-Gram derivative still in its coefficients. -/
theorem derivative_divergence_negativeExponential {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) (hx : x ∈ Ω) (lam : ℝ) (v : E) :
    fderiv ℝ (fieldDivergence (weightField G e (negativeExponential f lam)) e) x v =
      -Real.exp (lam*f x) * (lam*fderiv ℝ (fieldDivergence (weightField G e f) e) x v +
        lam^2*(fderiv ℝ f x v*fieldDivergence (weightField G e f) e x + fderiv ℝ (energy G e f) x v) +
        lam^3*fderiv ℝ f x v*energy G e f x) := by
  have hloc : fieldDivergence (weightField G e (negativeExponential f lam)) e =ᶠ[𝓝 x]
      fun y => -lam*Real.exp (lam*f y)*fieldDivergence (weightField G e f) e y -
        lam^2*Real.exp (lam*f y)*energy G e f y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact divergence_negativeExponential G e hG f hf y hy lam
  have hd := hf.differentiable (by simp) x
  have hdq := (divergence_smoothAt (weightField_smooth G e hG f hf x hx) e).differentiableAt (by simp)
  have hde := (energy_smoothAt G e (hG x hx) hf.contDiffAt).differentiableAt (by simp)
  have hex := (hd.const_mul lam).exp
  have h1 : DifferentiableAt ℝ (fun y => -lam*Real.exp (lam*f y)*fieldDivergence (weightField G e f) e y) x :=
    (hex.const_mul (-lam)).fun_mul hdq
  have h2 : DifferentiableAt ℝ (fun y => lam^2*Real.exp (lam*f y)*energy G e f y) x :=
    (hex.const_mul (lam^2)).fun_mul hde
  rw [hloc.fderiv_eq,fderiv_fun_sub h1 h2,
    fderiv_fun_mul (hex.const_mul (-lam)) hdq,fderiv_fun_mul (hex.const_mul (lam^2)) hde,
    fderiv_const_mul hex,fderiv_const_mul hex]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,first_exp hd]
  ring

def cubic0 (G : E → ι → ι → ℝ) (e : ι → E) (f : E → ℝ) (i : ι) (x : E) : ℝ :=
  -∑ j, G x i j * fderiv ℝ (fieldDivergence (weightField G e f) e) x (e j)
def cubic1 (G : E → ι → ι → ℝ) (e : ι → E) (f : E → ℝ) (i : ι) (x : E) : ℝ :=
  -∑ j, G x i j * (fderiv ℝ f x (e j)*fieldDivergence (weightField G e f) e x +
    fderiv ℝ (energy G e f) x (e j))
def cubic2 (G : E → ι → ι → ℝ) (e : ι → E) (f : E → ℝ) (i : ι) (x : E) : ℝ :=
  -∑ j, G x i j * fderiv ℝ f x (e j)*energy G e f x

theorem mixed_coefficient_polynomial {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) (hx : x ∈ Ω) (lam : ℝ) (i : ι) :
    (∑ j, G x i j * fderiv ℝ (fieldDivergence (weightField G e (negativeExponential f lam)) e) x (e j)) =
      Real.exp (lam*f x)*(lam*cubic0 G e f i x + lam^2*cubic1 G e f i x + lam^3*cubic2 G e f i x) := by
  simp_rw [derivative_divergence_negativeExponential hΩ G e hG f hf x hx]
  simp only [cubic0,cubic1,cubic2,Finset.mul_sum,mul_add,mul_neg,Finset.sum_add_distrib]
  ring_nf
  simp only [Finset.sum_neg_distrib]
  ring

private theorem cubic_smoothAt {Ω : Set E}
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) (hx : x ∈ Ω) (i : ι) :
    ContDiffAt ℝ ∞ (cubic0 G e f i) x ∧ ContDiffAt ℝ ∞ (cubic1 G e f i) x ∧
      ContDiffAt ℝ ∞ (cubic2 G e f i) x := by
  have hd := divergence_smoothAt (weightField_smooth G e hG f hf x hx) e
  have he := energy_smoothAt G e (hG x hx) hf.contDiffAt
  refine ⟨?_,?_,?_⟩
  · apply ContDiffAt.neg
    apply ContDiffAt.sum
    intro j _
    exact (hG x hx i j).mul (partial_smooth hd (e j))
  · apply ContDiffAt.neg
    apply ContDiffAt.sum
    intro j _
    exact (hG x hx i j).mul (((partial_smooth hf.contDiffAt (e j)).mul hd).add (partial_smooth he (e j)))
  · apply ContDiffAt.neg
    apply ContDiffAt.sum
    intro j _
    exact ((hG x hx i j).mul (partial_smooth hf.contDiffAt (e j))).mul he

def mixedForm (G : E → ι → ι → ℝ) (q : ι → E → ℝ) (e : ι → E)
    (x : E) (u : ι → F) (z : F) : ℝ :=
  (-2:ℝ) * (∑ i, ∑ j, G x i j*fderiv ℝ (fieldDivergence q e) x (e j)*⟪u i,z⟫_ℝ)

/-- Actual geometric mixed-term Young bound. One compact-set constant is
constructed before lambda>=1, points and all fiber vectors. The gradient
coefficient is exactly lambda exp(lambda f), with a lambda^5 value error. -/
theorem exists_uniform_mixed_bound {Ω S : Set E} (hΩ : IsOpen Ω)
    (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ x ∈ S, ∀ (u : ι → F) (z : F),
      |mixedForm G (weightField G e (negativeExponential f lam)) e x u z| ≤
        lam*Real.exp (lam*f x)*gradientEnergy u + C*lam^5*Real.exp (lam*f x)*‖z‖^2 := by
  let env := fun x => ∑ i, (|cubic0 G e f i x|+|cubic1 G e f i x|+|cubic2 G e f i x|)^2
  have henv : ContinuousOn env S := by
    apply continuousOn_finsetSum Finset.univ
    intro i _ x hx
    have hc := cubic_smoothAt G e hG f hf x (hSΩ hx) i
    exact (((hc.1.continuousAt.abs.add hc.2.1.continuousAt.abs).add hc.2.2.continuousAt.abs).pow 2).continuousWithinAt
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn henv
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro lam hlam x hx u z
  have hKx : |env x| ≤ K := by simpa only [Real.norm_eq_abs] using hK x hx
  have hbC : env x ≤ max K 0 := (le_abs_self _).trans (hKx.trans (le_max_left _ _))
  have hp : mixedForm G (weightField G e (negativeExponential f lam)) e x u z =
      (-2:ℝ) * (∑ i, (Real.exp (lam*f x)*(lam*cubic0 G e f i x+
        lam^2*cubic1 G e f i x+lam^3*cubic2 G e f i x))*⟪u i,z⟫_ℝ) := by
    unfold mixedForm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,mixed_coefficient_polynomial hΩ G e hG f hf x (hSΩ hx)]
  rw [hp]
  have hh := mixed_cubic_bound (fun i => cubic0 G e f i x) (fun i => cubic1 G e f i x)
    (fun i => cubic2 G e f i x) lam (Real.exp (lam*f x)) hlam (Real.exp_pos _).le u z
  apply hh.trans
  have hl : 0 ≤ lam := le_trans zero_le_one hlam
  have hmul := mul_le_mul_of_nonneg_right hbC
    (by positivity : 0 ≤ lam^5*Real.exp (lam*f x)*‖z‖^2)
  dsimp only [env] at hmul
  nlinarith only [hmul]
end IndexTheory.Index.GeometricMixedConvexification
#lint- only unusedArguments simpNF synTaut
