/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameClifford
import RicciFlow.Geometry.Hodge.FrameCoefficient
import RicciFlow.Geometry.Hodge.FrameGaffney
import RicciFlow.Geometry.Hodge.L2Pairing

/-!
# Actual all-degree parallel-frame form energies

The prime density uses actual alternation of the induced covariant derivative
and actual metric contraction. Its coefficient identity retains the normalized
form factorial and keeps the derivative direction separate. On a compact manifold,
actual scalar integration by parts gives its mixed first-order remainder.

The coefficient derivative energy is identified with the integral of the actual
normalized covariant-derivative pairing. Slice identities relate ordered form
coefficients to finite-output one-form energies, with exactly the form factorial.
No derivative of torsion or curvature bound is used. Degree zero has a separate
exact identity. The metric on continuous alternating maps remains explicit.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [FiniteDimensional ℝ E] in
/-- Actual alternation is the sum of covector wedge against frame components. -/
theorem uncurryFin_eq_sum_covectorWedge_frame (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    uncurryFin A = ∑ i, covectorWedge (g.inner x (X i x)) (A (X i x)) := by
  have hA : A = ∑ i, (g.inner x (X i x)).smulRight (A (X i x)) := by
    ext v w
    have h := congrArg (fun z => A z w) (sum_inner_smul_eq g X hframe horth x v)
    simpa only [_root_.map_sum, _root_.map_smul, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.smulRight_apply, g.symm x v] using h.symm
  change uncurryFinCLM A = ∑ i, uncurryFinCLM ((g.inner x (X i x)).smulRight (A (X i x)))
  rw [← _root_.map_sum, ← hA]

variable [T2Space M]
/-- Actual squared alternation-plus-contraction density in positive degree. -/
def primeFormDensity (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) : ℝ :=
  (normalizedMetric g (k + 2)).inner x (uncurryFin (D.alternating (k + 1) α x))
    (uncurryFin (D.alternating (k + 1) α x)) +
  (normalizedMetric g k).inner x
    (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))
    (∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))

/-- Pointwise Clifford cancellation in actual frame coefficients, with normalized factorials. -/
theorem primeFormDensity_eq_coefficients (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    primeFormDensity g D X α x =
      ((k + 1).factorial : ℝ)⁻¹ * ∑ i, ∑ v,
        (directionalDerivative (X i) (formCoefficient X α v) x)^2 +
      (k.factorial : ℝ)⁻¹ * ∑ i, ∑ j, ∑ v : Fin k → ι,
        (directionalDerivative (X i) (formCoefficient X α (Fin.cons i v)) x *
          directionalDerivative (X j) (formCoefficient X α (Fin.cons j v)) x -
        directionalDerivative (X i) (formCoefficient X α (Fin.cons j v)) x *
          directionalDerivative (X j) (formCoefficient X α (Fin.cons i v)) x) := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  have h := normalizedMetric_frame_energy g k x b hbo
    (fun i => D.alternating (k + 1) α x (X i x))
  simp only [hb] at h
  unfold primeFormDensity
  rw [uncurryFin_eq_sum_covectorWedge_frame g X hframe horth, h]
  simp only [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD,
    normalizedMetric_insertion_covariant_inner_eq_coefficients g D X hframe horth hD,
    ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, pow_two]

variable [CompactSpace M]
open Integral.Measure Integral.DivergenceTheorem

/-- Normalized coefficient first-derivative energy; its intrinsic integral is proved below. -/
def formDerivativeEnergy (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M k) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ i, ∑ v,
    integralSmooth g ((directionalDerivative (X i) (formCoefficient X α v))^2)

/-- Integral of the actual prime form density against Riemannian volume. -/
def primeFormEnergy (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) : ℝ :=
  ∫ x, primeFormDensity g D X α x ∂(riemannianVolumeMeasure I M g)

omit [DecidableEq ι] in
private theorem integralSmooth_cross_sum [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (u : ι → C^∞⟮I, M; ℝ⟯) :
    (∑ i, ∑ j, integralSmooth g
      (directionalDerivative (X i) (u i) * directionalDerivative (X j) (u j) -
        directionalDerivative (X i) (u j) * directionalDerivative (X j) (u i))) =
      integralSmooth g (oneFormRemainder g X u) := by
  have h₁ := integralSmooth_curl_divergence_energy g
    (fun i j => directionalDerivative (X i) (u j))
  have h₂ := oneFormPrimeEnergy_eq_derivative_add_remainder g X u
  unfold oneFormPrimeEnergy oneFormDerivativeEnergy at h₂
  linarith

/-- Actual all-positive-degree integration-by-parts identity, with only a first-order remainder. -/
theorem primeFormEnergy_eq_derivative_add_remainder [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    primeFormEnergy g D X α = formDerivativeEnergy g X α +
      (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι,
        integralSmooth g (oneFormRemainder g X (fun i => formCoefficient X α (Fin.cons i v))) := by
  let u := formCoefficient X α
  let A := fun i v => directionalDerivative (X i) (u v)
  let f : C^∞⟮I, M; ℝ⟯ := ((k + 1).factorial : ℝ)⁻¹ • (∑ i, ∑ v, (A i v)^2) +
    (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι, ∑ i, ∑ j,
      (A i (Fin.cons i v) * A j (Fin.cons j v) - A i (Fin.cons j v) * A j (Fin.cons i v))
  have hf : primeFormDensity g D X α = f := by
    funext x
    rw [primeFormDensity_eq_coefficients g D X hframe horth hD]
    have hs (F : ι → C^∞⟮I, M; ℝ⟯) :
        (∑ j, F j) x = ∑ j, F j x := _root_.map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
    have hv {l : ℕ} (F : (Fin l → ι) → C^∞⟮I, M; ℝ⟯) :
        (∑ j, F j) x = ∑ j, F j x := _root_.map_sum (ContMDiffMap.evalRingHom x) F Finset.univ
    simp only [f, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs, hv, ContMDiffMap.coe_pow, Pi.pow_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply, ContMDiffMap.coe_sub, Pi.sub_apply]
    have hr (F : ι → ι → (Fin k → ι) → ℝ) :
        (∑ i, ∑ j, ∑ v, F i j v) = ∑ v, ∑ i, ∑ j, F i j v := by
      calc
        _ = ∑ i, ∑ v, ∑ j, F i j v :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    congr 2
    exact hr _
  change (∫ x, primeFormDensity g D X α x ∂(riemannianVolumeMeasure I M g)) = _
  rw [hf]
  change integralSmooth g f = _
  simp only [f, _root_.map_add, _root_.map_smul, _root_.map_sum, smul_eq_mul]
  change formDerivativeEnergy g X α + _ = _
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  exact integralSmooth_cross_sum g X (fun i => u (Fin.cons i v))

/-- Coefficient derivative energy is the actual normalized covariant derivative integral. -/
theorem formDerivativeEnergy_eq_integral (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k) :
    formDerivativeEnergy g X α = ∫ x, ∑ i, (normalizedMetric g k).inner x
      (D.alternating k α x (X i x)) (D.alternating k α x (X i x))
      ∂(riemannianVolumeMeasure I M g) := by
  simp_rw [normalizedMetric_covariant_inner_eq_coefficients g D X hframe horth hD,
    ← pow_two, ← Finset.mul_sum]
  rw [integral_const_mul]
  have hi (i : ι) (v : Fin k → ι) : Integrable (fun x =>
      (directionalDerivative (X i) (formCoefficient X α v) x)^2)
      (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((directionalDerivative (X i) (formCoefficient X α v)).contMDiff.continuous.pow 2)
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun v _ => hi i v)]
  unfold formDerivativeEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun v _ => hi i v)]
  rfl

/-- The geometric L2 pairing is the normalized sum of coefficient energies. -/
theorem l2Pairing_self_eq_coefficients (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    l2Pairing g k α α = (k.factorial : ℝ)⁻¹ *
      ∑ v, integralSmooth g ((formCoefficient X α v)^2) := by
  rw [l2Pairing_apply]
  simp_rw [normalizedMetric_inner_eq_coefficients g X hframe horth, ← pow_two]
  rw [integral_const_mul, integral_finsetSum]
  · rfl
  · intro v _
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((formCoefficient X α v).contMDiff.continuous.pow 2) (HasCompactSupport.of_compactSpace _)

omit [DecidableEq ι] in
private theorem sum_cons {k : ℕ} (F : (Fin (k + 1) → ι) → ℝ) :
    (∑ v, F v) = ∑ i, ∑ v, F (Fin.cons i v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => ι)), Fintype.sum_prod_type]
  rfl

omit [DecidableEq ι] in
/-- The actual coefficient derivative energy is nonnegative. -/
theorem formDerivativeEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M k) : 0 ≤ formDerivativeEnergy g X α := by
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro v _
  exact integral_nonneg fun x => sq_nonneg (directionalDerivative (X i) (formCoefficient X α v) x)

omit [DecidableEq ι] in
/-- Positivity of the actual prime metric density gives nonnegative integral energy. -/
theorem primeFormEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) : 0 ≤ primeFormEnergy g D X α := by
  apply integral_nonneg
  intro x
  have hn (l : ℕ) (a : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
      0 ≤ (normalizedMetric g l).inner x a a := by
    by_cases ha : a = 0
    · simp [ha]
    · exact ((normalizedMetric g l).pos x a ha).le
  exact add_nonneg (hn _ _) (hn _ _)

/-- First-slot slices count every ordered coefficient once, with the form factorial. -/
theorem sum_coefficientEnergy_formCoefficient (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    (∑ v : Fin k → ι, coefficientEnergy g (fun i => formCoefficient X α (Fin.cons i v))) =
      ((k + 1).factorial : ℝ) * l2Pairing g (k + 1) α α := by
  rw [l2Pairing_self_eq_coefficients g X hframe horth]
  have hp : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul, sum_cons]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- The same exact slice normalization holds for first derivatives. -/
theorem sum_derivativeEnergy_formCoefficient (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    (∑ v : Fin k → ι, oneFormDerivativeEnergy g X
      (fun i => formCoefficient X α (Fin.cons i v))) =
      ((k + 1).factorial : ℝ) * formDerivativeEnergy g X α := by
  classical
  unfold formDerivativeEnergy oneFormDerivativeEnergy
  have hp : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  simp_rw [sum_cons]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Parallelness makes the actual prime density integrable on the compact manifold. -/
theorem integrable_primeFormDensity (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    Integrable (primeFormDensity g D X α) (riemannianVolumeMeasure I M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g _
    (HasCompactSupport.of_compactSpace _)
  have h : primeFormDensity g D X α = fun x =>
      ((k + 1).factorial : ℝ)⁻¹ * ∑ i, ∑ v,
        (directionalDerivative (X i) (formCoefficient X α v) x)^2 +
      (k.factorial : ℝ)⁻¹ * ∑ i, ∑ j, ∑ v : Fin k → ι,
        (directionalDerivative (X i) (formCoefficient X α (Fin.cons i v)) x *
          directionalDerivative (X j) (formCoefficient X α (Fin.cons j v)) x -
        directionalDerivative (X i) (formCoefficient X α (Fin.cons j v)) x *
          directionalDerivative (X j) (formCoefficient X α (Fin.cons i v)) x) :=
    funext (primeFormDensity_eq_coefficients g D X hframe horth hD α)
  rw [h]
  fun_prop


/-- Degree-zero derivative energy equals alternation energy exactly. -/
theorem formDerivativeEnergy_zero_eq_integral_uncurry (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : DifferentialForm I M 0) :
    formDerivativeEnergy g X α = ∫ x, (normalizedMetric g 1).inner x
      (uncurryFin (D.alternating 0 α x)) (uncurryFin (D.alternating 0 α x))
      ∂(riemannianVolumeMeasure I M g) := by
  rw [formDerivativeEnergy_eq_integral g D X hframe horth hD]
  apply integral_congr_ae
  filter_upwards [] with x
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  have h := normalizedMetric_frame_energy_zero g x b hbo
    (fun i => D.alternating 0 α x (X i x))
  rw [uncurryFin_eq_sum_covectorWedge_frame g X hframe horth]
  simpa only [hb] using h.symm

end DifferentialGeometry.Geometry.Hodge.Frame
