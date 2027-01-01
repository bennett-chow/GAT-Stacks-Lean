/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets

/-! # Quantitative transfer of spatial curvature jets to time derivatives of Ricci flow -/

noncomputable section

namespace RicciFlow.MixedJetRates

open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

/-- A polynomial of uniformly bounded inputs is uniformly Lipschitz in their errors.
Each variable is allowed a separate bound and error constant. -/
theorem polynomial_error_bound {σ : Type*} (P : MvPolynomial σ ℝ) (B D : σ → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (v w : σ → ℝ) (e : ℝ), 0 ≤ e →
      (∀ i, |v i| ≤ B i) → (∀ i, |w i| ≤ B i) → (∀ i, |v i - w i| ≤ D i * e) →
      |MvPolynomial.eval v P| ≤ A ∧
        |MvPolynomial.eval v P - MvPolynomial.eval w P| ≤ C * e := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨|c|, 0, abs_nonneg c, le_rfl, ?_⟩
    simp
  | add P Q hP hQ =>
    obtain ⟨A, C, hA, hC, hP⟩ := hP
    obtain ⟨A', C', hA', hC', hQ⟩ := hQ
    refine ⟨A + A', C + C', add_nonneg hA hA', add_nonneg hC hC', ?_⟩
    intro v w e he hv hw hd
    obtain ⟨hp, hp'⟩ := hP v w e he hv hw hd
    obtain ⟨hq, hq'⟩ := hQ v w e he hv hw hd
    simp only [map_add]
    refine ⟨(abs_add_le ..).trans (add_le_add hp hq), ?_⟩
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le ..).trans (add_le_add hp' hq')
  | mul_X P i hP =>
    obtain ⟨A, C, hA, hC, hP⟩ := hP
    refine ⟨A * B i, A * D i + C * B i, mul_nonneg hA (hB i),
      add_nonneg (mul_nonneg hA (hD i)) (mul_nonneg hC (hB i)), ?_⟩
    intro v w e he hv hw hd
    obtain ⟨hp, hp'⟩ := hP v w e he hv hw hd
    simp only [map_mul, MvPolynomial.eval_X]
    refine ⟨by rw [abs_mul]; gcongr; exact hv i, ?_⟩
    calc
      _ = |MvPolynomial.eval v P * (v i - w i) +
          (MvPolynomial.eval v P - MvPolynomial.eval w P) * w i| := by congr 1; ring
      _ ≤ |MvPolynomial.eval v P| * |v i - w i| +
          |MvPolynomial.eval v P - MvPolynomial.eval w P| * |w i| := by
        simpa only [abs_mul] using abs_add_le (MvPolynomial.eval v P * (v i - w i))
          ((MvPolynomial.eval v P - MvPolynomial.eval w P) * w i)
      _ ≤ A * (D i * e) + (C * e) * B i :=
        add_le_add (mul_le_mul hp (hd i) (abs_nonneg _) hA)
          (mul_le_mul hp' (hw i) (abs_nonneg _) (mul_nonneg hC he))
      _ = _ := by ring
-- End of polynomial_error_bound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- On two actual solutions, compare one component of an intrinsic mixed curvature
derivative in the same, possibly nonorthonormal, basis. The input array comprises the
inverse metric and spatial covariant curvature derivatives only through order p+2q. -/
theorem mixed_curvature_error_bound {n : ℕ} (p q : ℕ) (slots : Fin (4 + p) → Fin n)
    (B D : CurvatureJetPolynomialVariable n (p + 2 * q) → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : RealTimeInterval}
      (S : SolutionOn (I := I) (M := M) J) (T : SolutionOn (I := I) (M := M) J'),
      IsSolutionOn S → IsSolutionOn T → ∀ {a b t : ℝ},
      J.carrier = Icc a b → Ioo a b ⊆ J.regular →
      J'.carrier = Icc a b → Ioo a b ⊆ J'.regular → t ∈ Ioc a b →
      ∀ (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (e : ℝ), 0 ≤ e →
      let v := curvatureJetPolynomialValues S (p + 2 * q) t basis
      let w := curvatureJetPolynomialValues T (p + 2 * q) t basis
      (∀ i, |v i| ≤ B i) → (∀ i, |w i| ≤ B i) → (∀ i, |v i - w i| ≤ D i * e) →
        |component0S (I := I) basis (mixedCurvatureTensor S p q t x) slots -
          component0S (I := I) basis (mixedCurvatureTensor T p q t x) slots| ≤ C * e := by
  obtain ⟨_, C, _, hC, hp⟩ := polynomial_error_bound (mixedJetPolynomial n p q slots) B D hB hD
  refine ⟨C, hC, ?_⟩
  intro J J' S T hS hT a b t hJ hr hJ' hr' ht x basis e he
  dsimp only
  intro hv hw hd
  rw [(mixed_curvature_polynomial_on_Ioc S hS hJ hr ht p q x basis).2 slots,
    (mixed_curvature_polynomial_on_Ioc T hT hJ' hr' ht p q x basis).2 slots]
  exact (hp _ _ e he hv hw hd).2
-- End of mixed_curvature_error_bound


private local instance ratesC1 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance ratesC2 : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- Curvature derivative order used by the (q+1)-st ordinary time derivative of the metric. -/
def timeCurvatureOrder : ℕ → ℕ
  | 0 => 0
  | q + 1 => timeCurvatureOrder q + 2

@[simp] theorem timeCurvatureOrder_eq (q : ℕ) : timeCurvatureOrder q = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [timeCurvatureOrder, ih, Nat.mul_succ]

private def timeProlong {n N : ℕ} (P : MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ) :
    MvPolynomial (CurvatureJetPolynomialVariable n (N + 2)) ℝ :=
  ∑ i : CurvatureJetPolynomialVariable n N,
    curvatureJetVariableDerivative n N (N + 2) le_rfl i *
      MvPolynomial.rename (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2))
        (MvPolynomial.pderiv i P)

private def timePolynomial (n : ℕ) : (q : ℕ) → (Fin 2 → Fin n) →
    MvPolynomial (CurvatureJetPolynomialVariable n (timeCurvatureOrder q)) ℝ
  | 0, slots => by
    change MvPolynomial (CurvatureJetPolynomialVariable n 0) ℝ
    exact -2 * curvatureJetRicciPoly 0 (slots 0) (slots 1)
  | q + 1, slots => timeProlong (timePolynomial n q slots)

omit [SigmaCompactSpace M] in
private theorem timeProlong_derivative {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {n N : ℕ} {t : ℝ} (ht : t ∈ J.regular) {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (P : MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (curvatureJetPolynomialValues S N s basis) P)
      (MvPolynomial.eval (curvatureJetPolynomialValues S (N + 2) t basis) (timeProlong P)) t := by
  let ι := curvatureJetVariableCastLe (n := n) N (N + 2) (Nat.le_add_right N 2)
  have hd := hasDerivWithinAt_eval_rename_pderiv ι (curvatureJetVariableDerivative n N (N + 2)
    le_rfl) P (hasDerivWithinAt_curvatureJetPolynomialValues_variableDerivative S hS ⟨t, ht⟩ basis)
  have he (s : ℝ) : curvatureJetPolynomialValues S (N + 2) s basis ∘ ι =
      curvatureJetPolynomialValues S N s basis := by
    funext i
    exact curvatureJetPolynomialValues_castLe S (Nat.le_add_right N 2) s basis i
  simpa only [MvPolynomial.eval_rename, he, timeProlong, ι] using
    hd.hasDerivAt (J.regular_mem_nhds ht)

omit [SigmaCompactSpace M] in
private theorem metric_time_polynomial {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (q : ℕ) :
    ∀ t ∈ J.regular, ∀ slots : Fin 2 → Fin n,
      component0S (I := I) basis
        (iteratedDeriv (q + 1) (fun s => metricTensorField (S.base.metric s) x) t) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues S (timeCurvatureOrder q) t basis)
        (timePolynomial n q slots) := by
  induction q with
  | zero =>
    intro t ht slots
    let U := tensorOfPolynomialComponents (I := I) basis (timePolynomial n 0)
      (curvatureJetPolynomialValues S 0 t basis)
    have hd : HasDerivWithinAt (fun s => metricTensorField (S.base.metric s) x) U univ t := by
      apply tensor0S_hasDerivWithinAt_of_components basis
      intro j
      rw [show component0S (I := I) basis U j = _ from
        component0S_tensorOfPolynomialComponents basis _ _ j]
      change HasDerivWithinAt (fun s => (S.base.metric s).inner x (basis (j 0)) (basis (j 1)))
        (MvPolynomial.eval (curvatureJetPolynomialValues S 0 t basis)
          (-2 * curvatureJetRicciPoly 0 (j 0) (j 1))) univ t
      rw [map_mul, map_neg, map_ofNat, eval_curvatureJetRicciPolyAtLevel]
      exact (metricDerivAt S hS ⟨t, ht⟩ x (basis (j 0)) (basis (j 1))).hasDerivWithinAt
    rw [iteratedDeriv_one, (hd.hasDerivAt Filter.univ_mem).deriv]
    exact component0S_tensorOfPolynomialComponents basis _ _ slots
  | succ q ih =>
    intro t ht slots
    let U := tensorOfPolynomialComponents (I := I) basis (timePolynomial n (q + 1))
      (curvatureJetPolynomialValues S (timeCurvatureOrder (q + 1)) t basis)
    have hd : HasDerivWithinAt (iteratedDeriv (q + 1)
        (fun s => metricTensorField (S.base.metric s) x)) U univ t := by
      apply tensor0S_hasDerivWithinAt_of_components basis
      intro j
      rw [show component0S (I := I) basis U j = _ from
        component0S_tensorOfPolynomialComponents basis _ _ j]
      apply HasDerivAt.hasDerivWithinAt
      apply (timeProlong_derivative S hS ht basis (timePolynomial n q j)).congr_of_eventuallyEq
      filter_upwards [J.regular_isOpen.mem_nhds ht] with s hs
      exact ih s hs j
    rw [iteratedDeriv_succ, (hd.hasDerivAt Filter.univ_mem).deriv]
    exact component0S_tensorOfPolynomialComponents basis _ _ slots
-- End of metric_time_polynomial


open DifferentialGeometry.CheegerGromovCompactness

omit [SigmaCompactSpace M] in
private theorem exists_metric_time_field {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S) (q : ℕ)
    (t : ℝ) (ht : t ∈ J.regular) :
    ∃ A : Tensor0SField (I := I) (M := M) (n := ∞) 2, ∀ x : M,
      A x = iteratedDeriv (q + 1) (fun s => metricTensorField (S.base.metric s) x) t := by
  apply exists_curvature_polynomial_field S (timeCurvatureOrder q) 2 t
    (timePolynomial (Module.finrank ℝ E) q)
  exact fun _ basis slots => metric_time_polynomial S hS basis q t ht slots

/-- The actual ordinary (q+1)-st time derivative, as a smooth spatial two-tensor. -/
def metricTimeField {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hS : IsSolutionOn S) (q : ℕ) (t : ℝ) (ht : t ∈ J.regular) :
    Tensor0SField (I := I) (M := M) (n := ∞) 2 :=
  (exists_metric_time_field S hS q t ht).choose

omit [SigmaCompactSpace M] in
theorem metricTimeField_apply {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hS : IsSolutionOn S) (q : ℕ) (t : ℝ) (ht : t ∈ J.regular) (x : M) :
    metricTimeField S hS q t ht x =
      iteratedDeriv (q + 1) (fun s => metricTensorField (S.base.metric s) x) t := by
  exact (exists_metric_time_field S hS q t ht).choose_spec x
-- End of metricTimeField_apply

private def mixedMetricPolynomial (n q : ℕ) : (r : ℕ) → (Fin (2 + r) → Fin n) →
    MvPolynomial (CurvatureJetPolynomialVariable n (timeCurvatureOrder q + r)) ℝ
  | 0 => timePolynomial n q
  | r + 1 => covariantDerivativePolynomial (mixedMetricPolynomial n q r)

omit [SigmaCompactSpace M] in
private theorem metric_mixed_polynomial {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    (q : ℕ) (t : ℝ) (ht : t ∈ J.regular) (r : ℕ) {n : ℕ} :
    ∀ (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin (2 + r) → Fin n),
      component0S (I := I) basis
        (iterCov (S.base.metric t) 2 (metricTimeField S hS q t ht) r x) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues S (timeCurvatureOrder q + r) t basis)
        (mixedMetricPolynomial n q r slots) := by
  induction r with
  | zero =>
    intro x basis slots
    change component0S (I := I) basis (metricTimeField S hS q t ht x) slots = _
    rw [metricTimeField_apply]
    exact metric_time_polynomial S hS basis q t ht slots
  | succ r ih =>
    intro x basis slots
    apply component0S_totalNabla_curvatureJetPolynomial S ht (mixedMetricPolynomial n q r)
      (iterCov (S.base.metric t) 2 (metricTimeField S hS q t ht) r)
      (iterCov (S.base.metric t) 2 (metricTimeField S hS q t ht) (r + 1)) _ ih
    rw [iterCov_succ]
    apply totalNabla0S_realizes

omit [SigmaCompactSpace M] in
/-- A uniform finite-order estimate for genuine mixed metric derivatives of two
Ricci flows. Each spatial covariant derivative uses its own time-slice metric.
The shared basis need not be orthonormal for either metric. For q+1 time and r
spatial derivatives, only the inverse metrics and the spatial curvature tensors
through order 2q+r enter. -/
theorem mixed_metric_error_bound {n : ℕ} (r q : ℕ) (slots : Fin (2 + r) → Fin n)
    (B D : CurvatureJetPolynomialVariable n (timeCurvatureOrder q + r) → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : RealTimeInterval}
      (S : SolutionOn (I := I) (M := M) J) (T : SolutionOn (I := I) (M := M) J')
      (hS : IsSolutionOn S) (hT : IsSolutionOn T) (t : ℝ) (ht : t ∈ J.regular)
      (ht' : t ∈ J'.regular) (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
      (e : ℝ), 0 ≤ e →
      let v := curvatureJetPolynomialValues S (timeCurvatureOrder q + r) t basis
      let w := curvatureJetPolynomialValues T (timeCurvatureOrder q + r) t basis
      (∀ i, |v i| ≤ B i) → (∀ i, |w i| ≤ B i) → (∀ i, |v i - w i| ≤ D i * e) →
        |component0S (I := I) basis
            (iterCov (S.base.metric t) 2 (metricTimeField S hS q t ht) r x) slots -
          component0S (I := I) basis
            (iterCov (T.base.metric t) 2 (metricTimeField T hT q t ht') r x) slots| ≤ C * e := by
  obtain ⟨_, C, _, hC, hpoly⟩ :=
    polynomial_error_bound (mixedMetricPolynomial n q r slots) B D hB hD
  refine ⟨C, hC, ?_⟩
  intro J J' S T hS hT t ht ht' x basis e he
  dsimp only
  intro hv hw hd
  rw [metric_mixed_polynomial S hS q t ht r, metric_mixed_polynomial T hT q t ht' r]
  exact (hpoly _ _ e he hv hw hd).2
-- End of mixed_metric_error_bound

end RicciFlow.MixedJetRates
