import IndexTheory.Index.DirectionalCoulombEnergy4
import IndexTheory.Index.CoulombCoefficientPerturbation4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.DirectionalCoulombCoercivity4
open Set Filter MeasureTheory FlatCoulombEnergy4 CoulombPrincipalSymbol4 MetricComplexTwoForm4
  FirstOrderGraphMollification FiniteFirstOrderEnergy DirectionalCoulombEnergy4
open CoulombCoefficientPerturbation4 (frozen_principal_sq_bound)
open scoped ContDiff Topology BigOperators InnerProductSpace
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
variable (dirs : Fin 4 → EuclideanSpace ℝ (Fin d))

/-- A variable first-order operator near the exact flat Coulomb coefficients.
Its product target has the original max norm. -/
def operator (dirs : Fin 4 → X)
    (A : Fin 4 → X → R4 →L[ℝ] ℝ) (B : Fin 4 → X → R4 →L[ℝ] C6)
    (a₀ : X → R4 →L[ℝ] ℝ) (b₀ : X → R4 →L[ℝ] C6)
    (u : X → R4) (x : X) : ℝ × C6 :=
  (firstOrder A a₀ dirs u x,firstOrder B b₀ dirs u x)

/-- Pointwise perturbation control in the SAME max product norm. The small
coefficient term remains visible and will be absorbed only after integration. -/
theorem pointwise_frozen_energy_bound
    (A : Fin 4 → X → R4 →L[ℝ] ℝ) (B : Fin 4 → X → R4 →L[ℝ] C6)
    (a₀ : X → R4 →L[ℝ] ℝ) (b₀ : X → R4 →L[ℝ] C6)
    (u : X → R4) (x : X) (C : ℝ) (hC : 0≤C)
    (hA : ∀ i, ‖A i x-deltaCoefficient i‖≤(1/12:ℝ))
    (hB : ∀ i, ‖B i x-plusCoefficient i‖≤(1/12:ℝ))
    (ha₀ : ‖a₀ x‖≤C) (hb₀ : ‖b₀ x‖≤C) :
    |directionalDelta dirs u x|^2+2*‖directionalDPlus dirs u x‖^2 ≤
      9*‖operator dirs A B a₀ b₀ u x‖^2 +
        (1/4:ℝ)*(∑ i, ‖fderiv ℝ u x (dirs i)‖^2)+9*C^2*‖u x‖^2 := by
  have hδ := frozen_principal_sq_bound (fun i => A i x) deltaCoefficient (a₀ x)
    (fun i => fderiv ℝ u x (dirs i)) (u x) C hC hA ha₀
  have hplus := frozen_principal_sq_bound (fun i => B i x) plusCoefficient (b₀ x)
    (fun i => fderiv ℝ u x (dirs i)) (u x) C hC hB hb₀
  have hfst := (sq_le_sq₀ (norm_nonneg (operator dirs A B a₀ b₀ u x).1)
    (norm_nonneg (operator dirs A B a₀ b₀ u x))).mpr (norm_fst_le _)
  have hsnd := (sq_le_sq₀ (norm_nonneg (operator dirs A B a₀ b₀ u x).2)
    (norm_nonneg (operator dirs A B a₀ b₀ u x))).mpr (norm_snd_le _)
  change ‖firstOrder A a₀ dirs u x‖^2≤_ at hfst
  change ‖firstOrder B b₀ dirs u x‖^2≤_ at hsnd
  change ‖directionalDelta dirs u x‖^2≤3*‖firstOrder A a₀ dirs u x‖^2+_+_ at hδ
  change ‖directionalDPlus dirs u x‖^2≤3*‖firstOrder B b₀ dirs u x‖^2+_+_ at hplus
  rw [Real.norm_eq_abs] at hδ
  nlinarith only [hδ,hplus,hfst,hsnd]

/-- Actual finite first-order expressions are continuous on the coefficient
regularity region, for C1 input. -/
theorem firstOrder_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (A : Fin 4 → X → R4 →L[ℝ] F) (b : X → R4 →L[ℝ] F)
    (hA : ∀ i, ContinuousOn (A i) Ω) (hb : ContinuousOn b Ω)
    (u : X → R4) (hu : ContDiff ℝ 1 u) :
    ContinuousOn (firstOrder A b dirs u) Ω := by
  have hd := hu.continuous_fderiv (by norm_num)
  unfold firstOrder
  exact (continuousOn_finsetSum _ (fun i _ => (hA i).clm_apply
    (hd.clm_apply continuous_const).continuousOn)).add (hb.clm_apply hu.continuous.continuousOn)

/-- The actual differential expression vanishes outside the input support. -/
theorem firstOrder_eq_zero_off_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Fin 4 → X → R4 →L[ℝ] F) (b : X → R4 →L[ℝ] F)
    (u : X → R4) (x : X) (hx : x ∉ tsupport u) :
    firstOrder A b dirs u x = 0 := by
  simp [firstOrder,fderiv_of_notMem_tsupport ℝ hx,image_eq_zero_of_notMem_tsupport hx]

/-- Continuity on the genuine coefficient region and compact support produce
integrability in the original max product output norm. -/
theorem operator_sq_integrable
    {Ω : Set X} (A : Fin 4 → X → R4 →L[ℝ] ℝ)
    (B : Fin 4 → X → R4 →L[ℝ] C6)
    (a₀ : X → R4 →L[ℝ] ℝ) (b₀ : X → R4 →L[ℝ] C6)
    (hA : ∀ i, ContinuousOn (A i) Ω) (hB : ∀ i, ContinuousOn (B i) Ω)
    (ha₀ : ContinuousOn a₀ Ω) (hb₀ : ContinuousOn b₀ Ω)
    (u : X → R4) (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (huΩ : tsupport u ⊆ Ω) :
    Integrable (fun x => ‖operator dirs A B a₀ b₀ u x‖^2) volume := by
  have hc : ContinuousOn (operator dirs A B a₀ b₀ u) Ω :=
    (firstOrder_continuousOn dirs A a₀ hA ha₀ u hu).prodMk
      (firstOrder_continuousOn dirs B b₀ hB hb₀ u hu)
  have hc' : ContinuousOn (fun x => ‖operator dirs A B a₀ b₀ u x‖^2) (tsupport u) :=
    (hc.norm.pow 2).mono huΩ
  apply (hc'.integrableOn_compact huc).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [operator,firstOrder_eq_zero_off_support dirs A a₀ u x hx,
    firstOrder_eq_zero_off_support dirs B b₀ u x hx]

private theorem gradient_sq_integrable (u : X → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    Integrable (fun x => ∑ i, ‖fderiv ℝ u x (dirs i)‖^2) volume := by
  apply integrable_finsetSum
  intro i _
  simpa only [real_inner_self_eq_norm_sq] using
    integrable_inner_derivatives u u hu hu huc (dirs i) (dirs i)

private theorem flat_energy_integrable (u : X → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    Integrable (fun x => |directionalDelta dirs u x|^2+2*‖directionalDPlus dirs u x‖^2) volume := by
  have hc := continuous_directionalCoulomb dirs u (hu.of_le (by norm_num))
  have hs := hasCompactSupport_directionalCoulomb dirs u huc
  have hc' : Continuous (fun x => ‖(directionalCoulomb dirs u x).1‖^2+2*‖(directionalCoulomb dirs u x).2‖^2) :=
    (hc.fst.norm.pow 2).add (continuous_const.mul (hc.snd.norm.pow 2))
  exact hc'.integrable_of_hasCompactSupport
    (hs.comp_left (g := fun y : ℝ × C6 => ‖y.1‖^2+2*‖y.2‖^2) (by simp))

/-- A genuine integrated first-derivative lower estimate for continuous
coefficients within 1/12 of the actual flat Coulomb symbol. The coefficient
bounds precede every compactly supported C2 input, and no global Hodge or
elliptic estimate is assumed. -/
theorem small_perturbation_coercivity
    {Ω : Set X} (A : Fin 4 → X → R4 →L[ℝ] ℝ)
    (B : Fin 4 → X → R4 →L[ℝ] C6)
    (a₀ : X → R4 →L[ℝ] ℝ) (b₀ : X → R4 →L[ℝ] C6)
    (hA : ∀ i, ContinuousOn (A i) Ω) (hB : ∀ i, ContinuousOn (B i) Ω)
    (ha₀ : ContinuousOn a₀ Ω) (hb₀ : ContinuousOn b₀ Ω)
    (C : ℝ) (hC : 0≤C)
    (hAd : ∀ x ∈ Ω, ∀ i, ‖A i x-deltaCoefficient i‖≤(1/12:ℝ))
    (hBd : ∀ x ∈ Ω, ∀ i, ‖B i x-plusCoefficient i‖≤(1/12:ℝ))
    (hab : ∀ x ∈ Ω, ‖a₀ x‖≤C ∧ ‖b₀ x‖≤C)
    (u : X → R4) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (huΩ : tsupport u ⊆ Ω) :
    (∫ x, ∑ i, ‖fderiv ℝ u x (dirs i)‖^2) ≤
      12*(∫ x, ‖operator dirs A B a₀ b₀ u x‖^2)+12*C^2*(∫ x, ‖u x‖^2) := by
  have hop := operator_sq_integrable dirs A B a₀ b₀ hA hB ha₀ hb₀ u (hu.of_le (by norm_num)) huc huΩ
  have hg := gradient_sq_integrable dirs u hu huc
  have he := flat_energy_integrable dirs u hu huc
  have hm : Integrable (fun x => ‖u x‖^2) volume := by
    have hc : Continuous (fun x => ‖u x‖^2) := hu.continuous.norm.pow 2
    exact hc.integrable_of_hasCompactSupport (huc.comp_left (g := fun y : R4 => ‖y‖^2) (by simp))
  have hp (x : X) : |directionalDelta dirs u x|^2+2*‖directionalDPlus dirs u x‖^2 ≤
      9*‖operator dirs A B a₀ b₀ u x‖^2+
        (1/4:ℝ)*(∑ i, ‖fderiv ℝ u x (dirs i)‖^2)+9*C^2*‖u x‖^2 := by
    by_cases hx : x ∈ tsupport u
    · exact pointwise_frozen_energy_bound dirs A B a₀ b₀ u x C hC
        (hAd x (huΩ hx)) (hBd x (huΩ hx)) (hab x (huΩ hx)).1 (hab x (huΩ hx)).2
    · simp [directionalDelta,directionalDPlus,operator,
        firstOrder_eq_zero_off_support dirs A a₀ u x hx,firstOrder_eq_zero_off_support dirs B b₀ u x hx,
        fderiv_of_notMem_tsupport ℝ hx,image_eq_zero_of_notMem_tsupport hx]
  have hsum : Integrable (fun x => 9*‖operator dirs A B a₀ b₀ u x‖^2+
      (1/4:ℝ)*(∑ i, ‖fderiv ℝ u x (dirs i)‖^2)) volume :=
    (hop.const_mul 9).add (hg.const_mul (1/4))
  have hi := integral_mono he (hsum.add (hm.const_mul (9*C^2))) hp
  have ha1 := integral_add hsum (hm.const_mul (9*C^2))
  have ha2 := integral_add (hop.const_mul 9) (hg.const_mul (1/4))
  simp only [Pi.add_apply] at hi ha1 ha2
  rw [ha1,ha2,integral_const_mul,integral_const_mul,integral_const_mul,
    directional_coulomb_energy dirs u hu huc] at hi
  nlinarith only [hi]

end IndexTheory.Index.DirectionalCoulombCoercivity4
#print axioms IndexTheory.Index.DirectionalCoulombCoercivity4.small_perturbation_coercivity
#lint- only unusedArguments simpNF synTaut
