import IndexTheory.Index.FlatCoulombEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.DirectionalCoulombEnergy4
open Set MeasureTheory FlatCoulombEnergy4 CoulombPrincipalSymbol4 MetricComplexTwoForm4 FiniteFirstOrderEnergy
open scoped ContDiff BigOperators
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
variable (dirs : Fin 4 → EuclideanSpace ℝ (Fin d))

/-- The scalar Coulomb coefficient acts along the supplied fixed directions. -/
def directionalDelta (dirs : Fin 4 → X) (u : X → R4) (x : X) : ℝ :=
  ∑ i, deltaCoefficient i (fderiv ℝ u x (dirs i))

/-- The physical C6 coefficient acts along the same fixed directions. -/
def directionalDPlus (dirs : Fin 4 → X) (u : X → R4) (x : X) : C6 :=
  ∑ i, plusCoefficient i (fderiv ℝ u x (dirs i))

/-- The target carries its existing max product norm. -/
def directionalCoulomb (dirs : Fin 4 → X) (u : X → R4) (x : X) : ℝ × C6 := (directionalDelta dirs u x,directionalDPlus dirs u x)

/-- The exact integrated Coulomb energy identity for compactly supported C2
real covector fields. Integrability and derivative exchange are proved from C2
regularity and compact support, not supplied as analytic hypotheses. -/
theorem directional_coulomb_energy (u : X → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    (∫ x, |directionalDelta dirs u x|^2+2*‖directionalDPlus dirs u x‖^2) =
      ∫ x, ∑ i, ‖fderiv ℝ u x (dirs i)‖^2 := by
  simpa only [directionalDelta,directionalDPlus,Real.norm_eq_abs] using
    paired_operator_energy deltaCoefficient plusCoefficient dirs coefficient_pairing u hu huc

/-- C1 input suffices for continuity of the fixed-direction first-order output. -/
theorem continuous_directionalCoulomb (u : X → R4) (hu : ContDiff ℝ 1 u) :
    Continuous (directionalCoulomb dirs u) := by
  have hd := hu.continuous_fderiv (by norm_num)
  unfold directionalCoulomb directionalDelta directionalDPlus
  exact (continuous_finsetSum _ (fun i _ => (deltaCoefficient i).continuous.comp
    (hd.clm_apply continuous_const))).prodMk
    (continuous_finsetSum _ (fun i _ => (plusCoefficient i).continuous.comp
      (hd.clm_apply continuous_const)))

/-- The differential operator preserves compact support. -/
theorem hasCompactSupport_directionalCoulomb (u : X → R4) (huc : HasCompactSupport u) :
    HasCompactSupport (directionalCoulomb dirs u) := by
  apply (huc.fderiv ℝ).mono
  intro x hx hd
  apply hx
  simp [directionalCoulomb,directionalDelta,directionalDPlus,hd]

/-- The exact original max product norm gives an integrated lower bound for
all four directional derivatives; the factor three is explicit. -/
theorem directional_coulomb_max_coercivity (u : X → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    (∫ x, ∑ i, ‖fderiv ℝ u x (dirs i)‖^2) ≤
      3*(∫ x, ‖directionalCoulomb dirs u x‖^2) := by
  have hc := continuous_directionalCoulomb dirs u (hu.of_le (by norm_num))
  have hs := hasCompactSupport_directionalCoulomb dirs u huc
  have hn : Integrable (fun x => ‖directionalCoulomb dirs u x‖^2) volume := by
    have hc' : Continuous (fun x => ‖directionalCoulomb dirs u x‖^2) := hc.norm.pow 2
    exact hc'.integrable_of_hasCompactSupport (hs.comp_left (g := fun y : ℝ × C6 => ‖y‖^2) (by simp))
  have he : Integrable (fun x => |directionalDelta dirs u x|^2+2*‖directionalDPlus dirs u x‖^2) volume := by
    have hc' : Continuous (fun x => ‖(directionalCoulomb dirs u x).1‖^2+2*‖(directionalCoulomb dirs u x).2‖^2) :=
      (hc.fst.norm.pow 2).add (continuous_const.mul (hc.snd.norm.pow 2))
    exact hc'.integrable_of_hasCompactSupport (hs.comp_left (g := fun y : ℝ × C6 => ‖y.1‖^2+2*‖y.2‖^2) (by simp))
  rw [← directional_coulomb_energy dirs u hu huc,← integral_const_mul]
  apply integral_mono he (hn.const_mul 3)
  intro x
  have h1 := (sq_le_sq₀ (norm_nonneg (directionalCoulomb dirs u x).1) (norm_nonneg (directionalCoulomb dirs u x))).mpr
    (norm_fst_le (directionalCoulomb dirs u x))
  have h2 := (sq_le_sq₀ (norm_nonneg (directionalCoulomb dirs u x).2) (norm_nonneg (directionalCoulomb dirs u x))).mpr
    (norm_snd_le (directionalCoulomb dirs u x))
  change ‖directionalDelta dirs u x‖^2 ≤ ‖directionalCoulomb dirs u x‖^2 at h1
  change ‖directionalDPlus dirs u x‖^2 ≤ ‖directionalCoulomb dirs u x‖^2 at h2
  rw [Real.norm_eq_abs] at h1
  linarith

end IndexTheory.Index.DirectionalCoulombEnergy4
#print axioms IndexTheory.Index.DirectionalCoulombEnergy4.directional_coulomb_energy
#lint- only unusedArguments simpNF synTaut
