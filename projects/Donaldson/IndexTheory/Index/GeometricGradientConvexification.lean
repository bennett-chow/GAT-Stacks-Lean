import IndexTheory.Index.FiniteGradientConvexification
import IndexTheory.Index.ConvexifiedWeightEnergy
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.GeometricGradientConvexification
open Filter Set WeightedDivergence WeightedDivergenceEnergy ExponentialPrincipal
  ConvexifiedWeightEnergy FiniteGradientConvexification
open scoped Topology ContDiff BigOperators InnerProductSpace
variable {d : ℕ} {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem partial_smooth {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Actual derivative of the original field of the negative-exponential
weight, including the derivative of the original variable Gram. -/
theorem derivative_weightField {Ω : Set E} (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) (hx : x ∈ Ω) (lam : ℝ) (i : ι) (v : E) :
    fderiv ℝ (weightField G e (negativeExponential f lam) i) x v =
      -lam*Real.exp (lam*f x)*fderiv ℝ (weightField G e f i) x v -
        lam^2*Real.exp (lam*f x)*fderiv ℝ f x v*weightField G e f i x := by
  have hfun : weightField G e (negativeExponential f lam) i =
      fun y => (-lam*Real.exp (lam*f y))*weightField G e f i y := by
    funext y
    exact field_negativeExponential G e (hf.differentiable (by simp) y) lam i
  have hq := (weightField_smooth G e hG f hf x hx i).differentiableAt (by simp)
  have hd := hf.differentiable (by simp) x
  have he : DifferentiableAt ℝ (fun y => -lam*Real.exp (lam*f y)) x :=
    (hd.const_mul lam).exp.const_mul (-lam)
  rw [hfun,fderiv_fun_mul he hq,fderiv_const_mul ((hd.const_mul lam).exp)]
  simp only [add_apply,smul_apply,smul_eq_mul,first_exp hd]
  ring

def principalForm (G : E → ι → ι → ℝ) (q : ι → E → ℝ) (e : ι → E)
    (x : E) (u : ι → F) : ℝ :=
  2*(∑ i, ∑ j, ∑ k, q k x*fderiv ℝ (fun y => G y i j) x (e k)*⟪u i,u j⟫_ℝ) -
    4*(∑ i, ∑ j, ∑ k, G x i j*fderiv ℝ (q k) x (e j)*⟪u i,u k⟫_ℝ)

/-- One actual compact-set constant precedes lambda, the point, and every
fiber-valued gradient. No coefficient bound depending on lambda is supplied. -/
theorem exists_uniform_principal_lower {Ω S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam → ∀ x ∈ S, ∀ u : ι → F,
      4*lam^2*Real.exp (lam*f x)*‖∑ i, weightField G e f i x • u i‖^2 -
        C*lam*Real.exp (lam*f x)*gradientEnergy u ≤
          principalForm G (weightField G e (negativeExponential f lam)) e x u := by
  let Q := weightField G e f
  let dg := fun x k i j => fderiv ℝ (fun y => G y i j) x (e k)
  let dq := fun x j k => fderiv ℝ (Q k) x (e j)
  let env := fun x => errorEnvelope (G x) (fun i => Q i x) (dg x) (dq x)
  have hQ := weightField_smooth G e hG f hf
  have henv : ContinuousOn env S := by
    apply ContinuousOn.add
    · apply ContinuousOn.mul continuousOn_const
      apply continuousOn_finsetSum Finset.univ
      intro i _
      apply continuousOn_finsetSum Finset.univ
      intro j _
      apply continuousOn_finsetSum Finset.univ
      intro k _ x hx
      exact (((hQ x (hSΩ hx) k).continuousAt.mul
        (partial_smooth (hG x (hSΩ hx) i j) (e k)).continuousAt).abs).continuousWithinAt
    · apply ContinuousOn.mul continuousOn_const
      apply continuousOn_finsetSum Finset.univ
      intro i _
      apply continuousOn_finsetSum Finset.univ
      intro j _
      apply continuousOn_finsetSum Finset.univ
      intro k _ x hx
      exact (((hG x (hSΩ hx) i j).continuousAt.mul
        (partial_smooth (hQ x (hSΩ hx) k) (e j)).continuousAt).abs).continuousWithinAt
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn henv
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro lam hlam x hx u
  have hKx : |env x| ≤ K := by simpa only [Real.norm_eq_abs] using hK x hx
  have hb : env x ≤ max K 0 :=
    (le_abs_self (env x)).trans (hKx.trans (le_max_left _ _))
  have hh := principal_lower (G x) (fun i => fderiv ℝ f x (e i)) (dg x) (dq x)
    (max K 0) lam (Real.exp (lam*f x)) hb hlam (Real.exp_pos _).le u
  unfold principalForm
  simp_rw [field_negativeExponential G e (hf.differentiable (by simp) x),
    derivative_weightField G e hG f hf x (hSΩ hx)]
  exact hh
end IndexTheory.Index.GeometricGradientConvexification
#lint- only unusedArguments simpNF synTaut
