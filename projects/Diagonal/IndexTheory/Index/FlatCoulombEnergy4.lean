import IndexTheory.Index.FiniteFirstOrderEnergy
import IndexTheory.Index.CoulombPrincipalSymbol4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.FlatCoulombEnergy4
open MeasureTheory CoulombPrincipalSymbol4 MetricComplexTwoForm4 MetricTwoFormRange4
  MetricSelfDualProjection4 TwoFormRepresentation4 FiniteFirstOrderEnergy
open scoped ContDiff Topology BigOperators InnerProductSpace RealInnerProductSpace Matrix

/-- The actual Euclidean coordinate directions, with the original R4 norm. -/
def coordinateDirection (i : Fin 4) : R4 := EuclideanSpace.single i 1

/-- The negative divergence coefficient from the frozen actual Coulomb symbol. -/
def deltaCoefficient (i : Fin 4) : R4 →L[ℝ] ℝ := -innerSL ℝ (coordinateDirection i)

/-- The genuine positive imaginary exterior symbol, with physical i once. -/
def plusCoefficient (i : Fin 4) : R4 →L[ℝ] C6 := plusSymbolLinear (coordinateDirection i)

/-- The polarized finite symbol identity retains the factor two and the
original increasing-pair Hermitian C6 metric. -/
theorem coefficient_pairing (i j : Fin 4) (v w : R4) :
    ⟪deltaCoefficient i v,deltaCoefficient j w⟫_ℝ +
      ⟪deltaCoefficient j v,deltaCoefficient i w⟫_ℝ +
      2*(⟪plusCoefficient i v,plusCoefficient j w⟫_ℝ +
        ⟪plusCoefficient j v,plusCoefficient i w⟫_ℝ) =
      if i=j then 2*⟪v,w⟫_ℝ else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [deltaCoefficient,plusCoefficient,coordinateDirection,plusSymbolLinear_apply,
      plusSymbol_half_star,real_inner_eq_re_inner ℂ,PiLp.inner_apply,imaginaryWedge,
      starOperator_apply,wedgeCoordinates,pairFirst,pairSecond,Fin.sum_univ_succ,
      Complex.real_smul] <;> ring

/-- The flat codifferential is minus the coordinate divergence. -/
def flatDelta (u : R4 → R4) (x : R4) : ℝ :=
  ∑ i, deltaCoefficient i (fderiv ℝ u x (coordinateDirection i))

/-- The flat positive exterior derivative uses the original physical C6 symbol. -/
def flatDPlus (u : R4 → R4) (x : R4) : C6 :=
  ∑ i, plusCoefficient i (fderiv ℝ u x (coordinateDirection i))

/-- The target carries its existing max product norm. -/
def flatCoulomb (u : R4 → R4) (x : R4) : ℝ × C6 := (flatDelta u x,flatDPlus u x)

/-- The exact integrated Coulomb energy identity for compactly supported C2
real covector fields. Integrability and derivative exchange are proved from C2
regularity and compact support, not supplied as analytic hypotheses. -/
theorem flat_coulomb_energy (u : R4 → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    (∫ x, |flatDelta u x|^2+2*‖flatDPlus u x‖^2) =
      ∫ x, ∑ i, ‖fderiv ℝ u x (coordinateDirection i)‖^2 := by
  simpa only [flatDelta,flatDPlus,Real.norm_eq_abs] using
    paired_operator_energy deltaCoefficient plusCoefficient coordinateDirection coefficient_pairing u hu huc

/-- The flat operator is exactly the sum of the accepted physical Coulomb symbols. -/
theorem flatCoulomb_eq_symbol_sum (u : R4 → R4) (x : R4) :
    flatCoulomb u x = ∑ i, coulombSymbol (coordinateDirection i)
      (fderiv ℝ u x (coordinateDirection i)) := by
  unfold flatCoulomb flatDelta flatDPlus
  rw [prod_mk_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- C1 input suffices for continuity of the actual flat first-order output. -/
theorem continuous_flatCoulomb (u : R4 → R4) (hu : ContDiff ℝ 1 u) :
    Continuous (flatCoulomb u) := by
  have hd := hu.continuous_fderiv (by norm_num)
  unfold flatCoulomb flatDelta flatDPlus
  exact (continuous_finsetSum _ (fun i _ => (deltaCoefficient i).continuous.comp
    (hd.clm_apply continuous_const))).prodMk
    (continuous_finsetSum _ (fun i _ => (plusCoefficient i).continuous.comp
      (hd.clm_apply continuous_const)))

/-- The differential operator preserves compact support. -/
theorem hasCompactSupport_flatCoulomb (u : R4 → R4) (huc : HasCompactSupport u) :
    HasCompactSupport (flatCoulomb u) := by
  apply (huc.fderiv ℝ).mono
  intro x hx hd
  apply hx
  simp [flatCoulomb,flatDelta,flatDPlus,hd]

/-- The exact original max product norm gives an integrated lower bound for
all four directional derivatives; the factor three is explicit. -/
theorem flat_coulomb_max_coercivity (u : R4 → R4) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    (∫ x, ∑ i, ‖fderiv ℝ u x (coordinateDirection i)‖^2) ≤
      3*(∫ x, ‖flatCoulomb u x‖^2) := by
  have hc := continuous_flatCoulomb u (hu.of_le (by norm_num))
  have hs := hasCompactSupport_flatCoulomb u huc
  have hn : Integrable (fun x => ‖flatCoulomb u x‖^2) volume := by
    have hc' : Continuous (fun x => ‖flatCoulomb u x‖^2) := hc.norm.pow 2
    exact hc'.integrable_of_hasCompactSupport (hs.comp_left (g := fun y : ℝ × C6 => ‖y‖^2) (by simp))
  have he : Integrable (fun x => |flatDelta u x|^2+2*‖flatDPlus u x‖^2) volume := by
    have hc' : Continuous (fun x => ‖(flatCoulomb u x).1‖^2+2*‖(flatCoulomb u x).2‖^2) :=
      (hc.fst.norm.pow 2).add (continuous_const.mul (hc.snd.norm.pow 2))
    exact hc'.integrable_of_hasCompactSupport (hs.comp_left (g := fun y : ℝ × C6 => ‖y.1‖^2+2*‖y.2‖^2) (by simp))
  rw [← flat_coulomb_energy u hu huc,← integral_const_mul]
  apply integral_mono he (hn.const_mul 3)
  intro x
  have h1 := (sq_le_sq₀ (norm_nonneg (flatCoulomb u x).1) (norm_nonneg (flatCoulomb u x))).mpr
    (norm_fst_le (flatCoulomb u x))
  have h2 := (sq_le_sq₀ (norm_nonneg (flatCoulomb u x).2) (norm_nonneg (flatCoulomb u x))).mpr
    (norm_snd_le (flatCoulomb u x))
  change ‖flatDelta u x‖^2 ≤ ‖flatCoulomb u x‖^2 at h1
  change ‖flatDPlus u x‖^2 ≤ ‖flatCoulomb u x‖^2 at h2
  rw [Real.norm_eq_abs] at h1
  linarith

end IndexTheory.Index.FlatCoulombEnergy4
#lint- only unusedArguments simpNF synTaut
