/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import RicciFlow.Geometry.Hodge.FrameGaffney
import RicciFlow.Geometry.Hodge.MetricPairing
import RicciFlow.Geometry.Hodge.CodifferentialOneForm
import RicciFlow.Geometry.Hodge.L2Pairing

/-!
# Actual one-forms and the parallel-frame coefficient operators

Actual smooth one-forms give smooth scalar coefficients by evaluation on the
supplied smooth frame. The normalized geometric one-form metric, its integrated
L2 pairing, and the metric trace of the actual induced covariant derivative
agree exactly with the coefficient energies used in `FrameGaffney`.

The ordinary exterior derivative and Levi-Civita codifferential are identified
pointwise with their frame coefficient expressions. In a parallel orthonormal
frame, `d` differs from coefficient curl by the actual torsion action, and the
codifferential differs from negative coefficient divergence by the actual
torsion trace. No derivative of torsion occurs. The codifferential formula uses
its previously proved equality with minus divergence of metric sharp.

The existing operator norm on continuous alternating maps is unchanged. The
covariant derivative pairing explicitly takes the metric trace over the
derivative direction and the normalized metric over the form direction.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open Integral.Measure Integral.DivergenceTheorem Geometry.Connection DifferentialForm Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Actual evaluation of a one-form on a smooth tangent field, bundled smoothly. -/
def oneFormCoefficient (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M 1) (i : ι) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => g.inner x (sharpOneForm g α x) (X i x),
    Geometry.Operator.contMDiff_g_inner_of_smooth_sections g (sharpOneForm g α) (X i)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The bundled coefficient is the actual one-form evaluation. -/
@[simp] theorem oneFormCoefficient_apply (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M 1) (i : ι) (x : M) :
    oneFormCoefficient g X α i x = α x (fun _ : Fin 1 => X i x) :=
  inner_sharpOneForm g α x (X i x)

variable [T2Space M]

omit [Fintype ι] [DecidableEq ι] in
/-- A parallel frame identifies induced covariant derivatives with coefficient derivatives. -/
theorem alternating_one_apply_eq_derivative_coefficient
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 1) (i j : ι) (x : M) :
    D.alternating 1 α x (X i x) (fun _ : Fin 1 => X j x) =
      directionalDerivative (X i) (oneFormCoefficient g X α j) x := by
  rw [CovariantDerivative.alternating_apply_of_mdifferentiableAt D 1
    (fun _ y => X j y) α.mdifferentiableAt (fun _ => (X j).mdifferentiableAt)]
  rw [Fin.sum_univ_one, hD]
  have hz : Function.update (fun _ : Fin 1 => X j x) 0
      ((0 : TangentSpace I x →L[ℝ] TangentSpace I x) (X i x)) =
      (0 : Fin 1 → TangentSpace I x) := by
    ext l
    fin_cases l
    simp
  rw [hz]
  simp only [ContinuousAlternatingMap.map_zero, sub_zero]
  have hc : (fun y => α y (fun _ : Fin 1 => X j y)) =
      oneFormCoefficient g X α j := (funext fun y => oneFormCoefficient_apply g X α j y).symm
  rw [hc]
  rfl

omit [T2Space M] in
/-- The normalized geometric one-form norm is the sum of squared frame coefficients. -/
theorem normalizedMetric_one_self_eq_coefficients
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : DifferentialForm I M 1) (x : M) :
    (normalizedMetric g 1).inner x (α x) (α x) =
      ∑ i, (oneFormCoefficient g X α i x)^2 := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [normalizedMetric_inner_eq_sum g 1 x b hbo, sum_fin_one_fun]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hb,
    oneFormCoefficient_apply, pow_two]


/-- The actual covariant derivative metric trace is the coefficient derivative energy density. -/
theorem normalizedMetric_covariant_one_self_eq_coefficients
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 1) (x : M) :
    (∑ i, (normalizedMetric g 1).inner x
      (D.alternating 1 α x (X i x)) (D.alternating 1 α x (X i x))) =
      ∑ i, ∑ j, (directionalDerivative (X i) (oneFormCoefficient g X α j) x)^2 := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  apply Finset.sum_congr rfl
  intro i _
  rw [normalizedMetric_inner_eq_sum g 1 x b hbo, sum_fin_one_fun]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hb,
    alternating_one_apply_eq_derivative_coefficient g D X hD, pow_two]


omit [Fintype ι] [DecidableEq ι] in
/-- The induced one-form connection satisfies its actual frame evaluation Leibniz formula. -/
theorem alternating_one_apply_eq_derivative_coefficient_sub
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M 1) (i j : ι) (x : M) :
    D.alternating 1 α x (X i x) (fun _ : Fin 1 => X j x) =
      directionalDerivative (X i) (oneFormCoefficient g X α j) x -
        toCotangent α x (D (X j) x (X i x)) := by
  rw [CovariantDerivative.alternating_apply_of_mdifferentiableAt D 1
    (fun _ y => X j y) α.mdifferentiableAt (fun _ => (X j).mdifferentiableAt)]
  rw [Fin.sum_univ_one]
  have hv : Function.update (fun _ : Fin 1 => X j x) 0 (D (X j) x (X i x)) =
      fun _ : Fin 1 => D (X j) x (X i x) := by
    ext l
    fin_cases l
    simp
  rw [hv]
  have hc : (fun y => α y (fun _ : Fin 1 => X j y)) =
      oneFormCoefficient g X α j := (funext fun y => oneFormCoefficient_apply g X α j y).symm
  rw [hc]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Cartan formula for the actual exterior derivative in any smooth tangent fields. -/
theorem exteriorDerivative_one_apply_frame [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : DifferentialForm I M 1) (i j : ι) (x : M) :
    exteriorDerivative α x ![X i x, X j x] =
      directionalDerivative (X i) (oneFormCoefficient g X α j) x -
        directionalDerivative (X j) (oneFormCoefficient g X α i) x -
          toCotangent α x (VectorField.mlieBracket I (X i) (X j) x) := by
  have hext : exteriorDerivative α x ![X i x, X j x] =
      (leviCivitaConnectionOfMetric g).alternating 1 α x (X i x) (fun _ => X j x) -
      (leviCivitaConnectionOfMetric g).alternating 1 α x (X j x) (fun _ => X i x) := by
    have h0 : (0 : Fin 2).removeNth ![X i x, X j x] =
        fun _ : Fin 1 => X j x := by ext l; fin_cases l; rfl
    have h1 : (1 : Fin 2).removeNth ![X i x, X j x] =
        fun _ : Fin 1 => X i x := by ext l; fin_cases l; rfl
    rw [exteriorDerivative_eq_uncurryFin_leviCivita g α x,
      ContinuousAlternatingMap.uncurryFin_apply, Fin.sum_univ_two]
    simp only [h0, h1, Fin.val_zero, pow_zero, Fin.val_one, pow_one, one_smul,
      neg_one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_eq_add_neg]
  rw [hext, alternating_one_apply_eq_derivative_coefficient_sub g,
    alternating_one_apply_eq_derivative_coefficient_sub g]
  have ht := (leviCivitaConnectionOfMetric g).torsion_apply
    (X i).mdifferentiableAt (X j).mdifferentiableAt (x := x)
  have hz : (leviCivitaConnectionOfMetric g).torsion x (X i x) (X j x) = 0 := by
    change (LeviCivita g).torsion x (X i x) (X j x) = 0
    rw [LeviCivita_torsion_eq_zero]
    rfl
  have hc := sub_eq_zero.mp (ht.symm.trans hz)
  have hc' := congrArg (toCotangent α x) hc
  rw [map_sub] at hc'
  linarith


omit [T2Space M] in
/-- Recover actual one-form evaluation from its orthonormal frame coefficients. -/
theorem oneForm_apply_eq_sum_coefficients
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : DifferentialForm I M 1) (x : M) (v : TangentSpace I x) :
    toCotangent α x v = ∑ k, g.inner x v (X k x) * oneFormCoefficient g X α k x := by
  conv_lhs => rw [← sum_inner_smul_eq g X hframe horth x v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, oneFormCoefficient_apply, toCotangent_apply]

/-- Actual exterior derivative equals coefficient curl plus actual torsion action. -/
theorem exteriorDerivative_one_apply_parallel_frame [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 1) (i j : ι) (x : M) :
    exteriorDerivative α x ![X i x, X j x] =
      directionalDerivative (X i) (oneFormCoefficient g X α j) x -
        directionalDerivative (X j) (oneFormCoefficient g X α i) x +
          ∑ k, g.inner x (D.torsion x (X i x) (X j x)) (X k x) *
            oneFormCoefficient g X α k x := by
  rw [exteriorDerivative_one_apply_frame g X α,
    bracket_eq_neg_torsion_of_parallel D X hD, map_neg, sub_neg_eq_add,
    oneForm_apply_eq_sum_coefficients g X hframe horth]


omit [T2Space M] in
/-- Metric sharp is reconstructed as the actual smooth coefficient-weighted frame sum. -/
theorem sharpOneForm_eq_sum_frame
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : DifferentialForm I M 1) :
    sharpOneForm g α = ∑ i, smoothSmul (oneFormCoefficient g X α i)
      (oneFormCoefficient g X α i).contMDiff (X i) := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.finset_sum_apply]
  exact (sum_inner_smul_eq g X hframe horth x (sharpOneForm g α x)).symm

omit [T2Space M] [DecidableEq ι] in
private theorem divergence_sum [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceG g (∑ i, Y i) x = ∑ i, divergenceG g (Y i) x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact divergence_g_zero g x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divergence_g_add, ih]

/-- The actual one-form codifferential includes the geometric frame divergence correction. -/
theorem codifferential_one_apply_frame [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : DifferentialForm I M 1) (x : M) :
    toFunction (codifferential g α) x =
      -(∑ i, directionalDerivative (X i) (oneFormCoefficient g X α i) x) -
        ∑ i, oneFormCoefficient g X α i x * divergence g (X i) x := by
  rw [toFunction_codifferential_one, sharpOneForm_eq_sum_frame g X hframe horth,
    divergence_sum]
  simp_rw [divergence_g_smoothSmul]
  change -(∑ i, (oneFormCoefficient g X α i x * divergence g (X i) x +
    directionalDerivative (X i) (oneFormCoefficient g X α i) x)) = _
  rw [Finset.sum_add_distrib]
  ring

/-- Actual one-form codifferential equals negative coefficient divergence minus torsion trace. -/
theorem codifferential_one_apply_parallel_frame [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 1) (x : M) :
    toFunction (codifferential g α) x =
      -(∑ i, directionalDerivative (X i) (oneFormCoefficient g X α i) x) -
        ∑ i, oneFormCoefficient g X α i x *
          (∑ j, g.inner x (D.torsion x (X i x) (X j x)) (X j x)) := by
  rw [codifferential_one_apply_frame g X hframe horth]
  simp only [divergence_eq_sum_torsion_of_parallel g D X hframe horth hD]

variable [CompactSpace M]

/-- The actual geometric L2 norm agrees with the coefficient energy. -/
theorem l2Pairing_one_self_eq_coefficientEnergy
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : DifferentialForm I M 1) :
    l2Pairing g 1 α α = coefficientEnergy g (oneFormCoefficient g X α) := by
  rw [l2Pairing_apply]
  simp_rw [normalizedMetric_one_self_eq_coefficients g X hframe horth]
  unfold coefficientEnergy
  rw [integral_finsetSum]
  · rfl
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((oneFormCoefficient g X α i).contMDiff.continuous.pow 2)
      (HasCompactSupport.of_compactSpace _)


/-- The integrated actual covariant derivative pairing agrees with coefficient derivative energy. -/
theorem integral_normalizedMetric_covariant_one_eq_derivativeEnergy
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 1) :
    (∫ x, ∑ i, (normalizedMetric g 1).inner x
      (D.alternating 1 α x (X i x)) (D.alternating 1 α x (X i x))
      ∂(riemannianVolumeMeasure I M g)) =
      oneFormDerivativeEnergy g X (oneFormCoefficient g X α) := by
  simp_rw [normalizedMetric_covariant_one_self_eq_coefficients g D X hframe horth hD]
  have hi (i j : ι) : Integrable (fun x =>
      (directionalDerivative (X i) (oneFormCoefficient g X α j) x)^2)
        (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((directionalDerivative (X i) (oneFormCoefficient g X α j)).contMDiff.continuous.pow 2)
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  unfold oneFormDerivativeEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  rfl

end DifferentialGeometry.Geometry.Hodge.Frame
