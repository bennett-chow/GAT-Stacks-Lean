import IndexTheory.Index.SeparatedCutoffError
import IndexTheory.Index.WeightedDivergence
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.TransformedSystem
open Set Filter MeasureTheory DivergencePrincipal DivergenceCutoffWeight SeparatedCutoffError
open scoped ContDiff Topology BigOperators
variable {d : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)

def transformed (ψ χ : E → ℝ) (τ : ℝ) (w : E → F) (x : E) : F :=
  Real.exp (τ*ψ x) • (χ x • w x)

/-- Whole-function cancellation fixes the physical weight and sign of Q. -/
theorem conjugated_transformed (G : E → ι → ι → ℝ) (e : ι → E)
    (ψ χ : E → ℝ) (τ : ℝ) (w : E → F) (x : E) :
    WeightedDivergence.weighted G e (fun y => -ψ y) τ (transformed ψ χ τ w) x =
      Real.exp (τ*ψ x) • divergence G e (fun y => χ y • w y) x := by
  have he : (fun y => Real.exp (τ * -ψ y) • transformed ψ χ τ w y) =
      (fun y => χ y • w y) := by
    funext y
    simp only [transformed,smul_smul]
    rw [← mul_assoc,← Real.exp_add]
    have h : τ * -ψ y + τ * ψ y = 0 := by ring
    rw [h,Real.exp_zero,one_mul]
  rw [WeightedDivergence.weighted,he]
  congr 2
  ring

omit [Fintype ι] in
theorem transformed_derivative (e : E) {ψ χ : E → ℝ} {τ : ℝ} {w : E → F} {x : E}
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x)
    (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (transformed ψ χ τ w) x e =
      (Real.exp (τ*ψ x)*χ x) • fderiv ℝ w x e +
      (τ * fderiv ℝ ψ x e) • transformed ψ χ τ w x +
      Real.exp (τ*ψ x) • (fderiv ℝ χ x e • w x) := by
  unfold transformed
  rw [fderiv_fun_smul ((hψ.const_mul τ).exp) (hχ.fun_smul hw),fderiv_fun_smul hχ hw]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ExponentialPrincipal.first_exp hψ,smul_add,smul_smul]
  have he : Real.exp (τ*ψ x) * (τ * fderiv ℝ ψ x e) * χ x =
      τ * fderiv ℝ ψ x e * (Real.exp (τ*ψ x)*χ x) := by ring
  rw [he]
  abel

omit [InnerProductSpace ℝ F] in
private theorem norm_first {a b c z : F} (h : z=a+b+c) : ‖a‖ ≤ ‖z‖+‖b‖+‖c‖ := by
  have ha : a=z-b-c := by rw [h]; abel
  rw [ha]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

omit [Fintype ι] in
/-- The cutoff derivative error survives separately from the full
second-order divergence commutator. -/
theorem derivative_recovery (e : ι → E) (i : ι) {ψ χ : E → ℝ} {τ : ℝ} {w : E → F} {x : E}
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x)
    (hw : DifferentiableAt ℝ w x) :
    Real.exp (τ*ψ x)*|χ x| *‖fderiv ℝ w x (e i)‖ ≤
      ‖fderiv ℝ (transformed ψ χ τ w) x (e i)‖ +
      |τ| *|fderiv ℝ ψ x (e i)| *‖transformed ψ χ τ w x‖ +
      Real.exp (τ*ψ x)*‖derivativeValue e χ w i x‖ := by
  have h := norm_first (transformed_derivative (τ := τ) (e i) hψ hχ hw)
  simpa only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
    derivativeValue,mul_assoc] using h

/-- Finite coefficient-derivative control for the actual divergence
operator; no principal coefficient is treated as constant. -/
theorem divergence_norm_le (G : E → ι → ι → ℝ) (e : ι → E)
    {w : E → F} {x : E} (k : ℝ)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (hw : ContDiffAt ℝ 2 w x)
    (hL : ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
      k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖)) :
    ‖divergence G e w x‖ ≤
      (k+∑ i, ∑ j, |fderiv ℝ (fun y => G y i j) x (e i)|)*
        ((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖) := by
  let D := ∑ j, ‖fderiv ℝ w x (e j)‖
  let H := ∑ i, ∑ j, |fderiv ℝ (fun y => G y i j) x (e i)|
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hj (j : ι) : ‖fderiv ℝ w x (e j)‖ ≤ D :=
    by
    dsimp only [D]
    exact Finset.single_le_sum (fun l _ => norm_nonneg (fderiv ℝ w x (e l))) (Finset.mem_univ j)
  have hc : ‖correction G e w x‖ ≤ H*D := by
    unfold correction
    calc
      _ ≤ ∑ i, ∑ j, ‖fderiv ℝ (fun y => G y i j) x (e i) • fderiv ℝ w x (e j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ i, ∑ j, |fderiv ℝ (fun y => G y i j) x (e i)| *D := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hj j) (abs_nonneg _)
      _ = H*D := by simp only [H,Finset.sum_mul]
  rw [divergence_eq G e hG hw]
  have hh := (norm_add_le _ _).trans (add_le_add hL hc)
  dsimp only [D,H] at *
  nlinarith only [hh,mul_nonneg hH (norm_nonneg (w x))]

/-- Uniform coefficient constants are constructed on the fixed compact
set, before tau and before every C2 solution satisfying the original
scalar-principal differential inequality. -/
theorem exists_transformed_norm_bound {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : E → ι → ι → ℝ) (e : ι → E)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (hGs : ∀ x ∈ K, ∀ i j, G x i j=G x j i)
    (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ) (k : ℝ) (hk : 0 ≤ k) :
    ∃ C ≥ 1, ∀ (χ : E → ℝ), ContDiff ℝ 2 χ → ∀ (τ : ℝ) (w : E → F),
      ContDiffOn ℝ 2 w Ω →
      (∀ x ∈ K, ‖ScalarPrincipalCutoff.principal G e w x‖ ≤
        k*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖)) → ∀ x ∈ K,
      ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ (transformed ψ χ τ w) x‖ ≤
        C*((∑ j, ‖fderiv ℝ (transformed ψ χ τ w) x (e j)‖)+
          (1+|τ|)*‖transformed ψ χ τ w x‖)+
        C*Real.exp (τ*ψ x)*((∑ j, ‖derivativeValue e χ w j x‖)+‖cutoffError G e χ w x‖) := by
  let H : E → ℝ := fun x => ∑ i, ∑ j, |fderiv ℝ (fun y => G y i j) x (e i)|
  let J : E → ℝ := fun x => ∑ j, |fderiv ℝ ψ x (e j)|
  have hH : ContinuousOn H K := by
    apply ContinuousOn.mono (s := Ω) _ hKΩ
    dsimp only [H]
    apply continuousOn_finsetSum; intro i _
    apply continuousOn_finsetSum; intro j _
    exact (((hG i j).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).abs
  have hJ : ContinuousOn J K := by
    dsimp only [J]
    apply continuousOn_finsetSum; intro j _
    exact (((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).abs).continuousOn
  obtain ⟨H0,hH0⟩ := hK.exists_bound_of_continuousOn hH
  obtain ⟨J0,hJ0⟩ := hK.exists_bound_of_continuousOn hJ
  let c := 1+k+|H0|
  let t := 1+|J0|
  let C := c*t+1
  have hc : 1 ≤ c := by dsimp [c]; linarith [abs_nonneg H0]
  have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg J0]
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,hC,?_⟩
  intro χ hχ τ w hw hL x hx
  have hwx := (hw x (hKΩ hx)).contDiffAt (hΩ.mem_nhds (hKΩ hx))
  have hGx (i j : ι) := ((hG i j x (hKΩ hx)).contDiffAt (hΩ.mem_nhds (hKΩ hx))).differentiableAt (by norm_num)
  have hHx : H x ≤ |H0| := by
    have hh := hH0 x hx
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans (le_abs_self _))
  have hJx : J x ≤ |J0| := by
    have hh := hJ0 x hx
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans (le_abs_self _))
  have hp := divergence_norm_le G e k hGx hwx (hL x hx)
  have hp' : ‖divergence G e w x‖ ≤ c*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖) := by
    apply hp.trans
    exact mul_le_mul_of_nonneg_right (by dsimp [c,H] at *; linarith) (by positivity)
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    derivative_recovery (τ := τ) e j (hψ.differentiable (by norm_num) x)
      (hχ.differentiable (by norm_num) x) (hwx.differentiableAt (by norm_num)))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hd
  have hv : ‖transformed ψ χ τ w x‖ = Real.exp (τ*ψ x)*|χ x| *‖w x‖ := by
    simp only [transformed,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_assoc]
  have hs : Real.exp (τ*ψ x)*|χ x| *((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖) ≤
      (∑ j, ‖fderiv ℝ (transformed ψ χ τ w) x (e j)‖)+
      (1+|τ| *J x)*‖transformed ψ χ τ w x‖+
      Real.exp (τ*ψ x)*(∑ j, ‖derivativeValue e χ w j x‖) := by
    dsimp only [J]
    nlinarith only [hd,hv]
  have hsmall : 1+|τ| *J x ≤ t*(1+|τ|) := by
    have hh := mul_le_mul_of_nonneg_left hJx (abs_nonneg τ)
    dsimp [t]; nlinarith only [hh,abs_nonneg J0,abs_nonneg τ]
  have hct : c ≤ C := by dsimp [C]; nlinarith
  have hct' : c*t ≤ C := by dsimp [C]; linarith
  have hq : ‖WeightedDivergence.weighted G e (fun y => -ψ y) τ (transformed ψ χ τ w) x‖ ≤
      c*((∑ j, ‖fderiv ℝ (transformed ψ χ τ w) x (e j)‖)+
        (1+|τ| *J x)*‖transformed ψ χ τ w x‖+
        Real.exp (τ*ψ x)*(∑ j, ‖derivativeValue e χ w j x‖))+
        Real.exp (τ*ψ x)*‖cutoffError G e χ w x‖ := by
    rw [conjugated_transformed,divergence_cutoff G e hGx (hGs x hx) hχ.contDiffAt hwx,norm_smul,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (τ*ψ x)*(|χ x| *‖divergence G e w x‖+‖cutoffError G e χ w x‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (χ x • divergence G e w x) (cutoffError G e χ w x)
      _ ≤ Real.exp (τ*ψ x)*(|χ x| *(c*((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖))+‖cutoffError G e χ w x‖) := by
        gcongr
      _ = c*(Real.exp (τ*ψ x)*|χ x| *((∑ j, ‖fderiv ℝ w x (e j)‖)+‖w x‖))+
          Real.exp (τ*ψ x)*‖cutoffError G e χ w x‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hs (by linarith)) le_rfl
  apply hq.trans
  have hval := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (norm_nonneg (transformed ψ χ τ w x))) (show 0≤c by positivity)
  have hg := mul_le_mul_of_nonneg_right hct (Finset.sum_nonneg (s := Finset.univ) (fun j _ => norm_nonneg (fderiv ℝ (transformed ψ χ τ w) x (e j))))
  have hv' := mul_le_mul_of_nonneg_right hct' (show 0≤(1+|τ|)*‖transformed ψ χ τ w x‖ by positivity)
  have he' := mul_le_mul_of_nonneg_right hct (show 0≤Real.exp (τ*ψ x)*(∑ j, ‖derivativeValue e χ w j x‖) by positivity)
  have he'' := mul_le_mul_of_nonneg_right hC (show 0≤Real.exp (τ*ψ x)*‖cutoffError G e χ w x‖ by positivity)
  nlinarith only [hval,hg,hv',he',he'']
end IndexTheory.Index.TransformedSystem
#lint- only unusedArguments simpNF synTaut
