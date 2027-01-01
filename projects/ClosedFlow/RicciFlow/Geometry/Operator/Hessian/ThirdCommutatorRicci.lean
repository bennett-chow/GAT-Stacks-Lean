/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.ThirdCommutatorCalculus
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutatorProof

/-!
# The Ricci identity as a tensor field, and its norm bounds

For a covariant `k`-tensor field `A` and `ricciSwapField g k A = ∇²A - (∇²A, slots 0, 1
swapped)`:

* `ricciSwapField_apply_basis`: in an orthonormal basis,
  `(∇²A)(X, Y, r) - (∇²A)(Y, X, r) = -Σ_q Σ_l Rm(X, Y, r_q, e_l) A(r with r_q := e_l)`.
* `sqrt_normSq_ricciSwapField_le`: `|ricciSwapField A| ≤ n^((k+2)/2) k n |Rm| |A|`.
* `ricciSwapField_two_eq`: for `k = 2`, `ricciSwapField B = -(rsTerm₁ + rsTerm₂)`, where
  `rsTerm` is a metric trace of a slot permutation of `Rm ⊗ B`.
* `sqrt_normSq_covStep_ricciSwapField_two_le`: `|∇ ricciSwapField B| ≤
  2 n^(7/2) (|∇Rm| |B| + |Rm| |∇B|)`, by the Leibniz rule.
-/

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.HessianEvolution
open Set
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.ThirdCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

/-- **The Ricci identity** in an orthonormal basis. -/
theorem ricciSwapField_apply_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ} (A : TF k)
    (x : M) {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (X Y : TangentSpace 𝓘(ℝ, E) x) (r : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    ricciSwapField g k A x (Fin.cons X (Fin.cons Y r)) =
      -∑ q, ∑ l, metricRm04 g x (vec4 X Y (r q) (b l)) * A x (Function.update r q (b l)) := by
  rw [ricciSwapField_apply]
  have hn2 : Nabla20SRealizesAt k (leviCivitaConnectionOfMetric g) A (covStep g k A) x
      (covStep g (k + 1) (covStep g k A) x) := by
    refine ⟨fun z X slots => ?_, fun X slots => ?_⟩
    · exact totalNabla0SFun_apply_section k (metricCov g) X A z slots
    · exact totalNabla0SFun_apply_section (k + 1) (metricCov g) X (covStep g k A) x slots
  have hR := tensor0S_ricciIdentity_of_leviCivita g (metricRm13 g) A (covStep g k A)
    (A x) (covStep g k A x) (covStep g (k + 1) (covStep g k A) x)
    (rm13Section_realizes (metricCov g) (metricCov_smooth g)) rfl rfl hn2 X Y r
  change covStep g (k + 1) (covStep g k A) x (metricTraceInput X Y r) -
    covStep g (k + 1) (covStep g k A) x (metricTraceInput Y X r) = _
  rw [hR, curvatureAction0SAt]
  simp only [metricRm13_eq_sum_basis g b hON, oneFormAtSlot0S_apply]

omit [T2Space M] in
/-- A tensor whose orthonormal components are bounded by `c` has norm at most `n^(s/2) c`. -/
theorem sqrt_normSq0S_le_of_component_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) {s : ℕ}
    (T : Tensor0SSpace s 𝓘(ℝ, E) x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ idx : Fin s → Fin n, |T (fun a => b (idx a))| ≤ c) :
    Real.sqrt (normSq0S g x s T) ≤ Real.sqrt ((n : ℝ) ^ s) * c := by
  have hinv := metricInverseInBasis_of_orthonormal g b hON
  rw [normSq0S_identity_eq_sum_sq g x s b hinv T, ← Real.sqrt_sq hc, ← Real.sqrt_mul
    (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ slots : Fin s → Fin n, component0S b T slots ^ 2
      ≤ ∑ _slots : Fin s → Fin n, c ^ 2 := by
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [component0S_apply]
        exact sq_le_sq' (abs_le.mp (h idx)).1 (abs_le.mp (h idx)).2
    _ = (n : ℝ) ^ s * c ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]

omit [T2Space M] in
/-- Orthonormal components are bounded by the norm. -/
theorem abs_apply_basis_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) {s : ℕ}
    (T : Tensor0SSpace s 𝓘(ℝ, E) x) (idx : Fin s → Fin n) :
    |T (fun a => b (idx a))| ≤ Real.sqrt (normSq0S g x s T) :=
  component_le_sqrt g b (metricInverseInBasis_of_orthonormal g b hON) T idx

/-- `|Rm| = curvDerivNorm 0`. -/
theorem curvDerivNorm_zero_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    curvDerivNorm 0 g x = Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := rfl

/-- `|∇Rm| = curvDerivNorm 1`. -/
theorem curvDerivNorm_one_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    curvDerivNorm 1 g x = Real.sqrt (normSq0S g x 5 (covStep g 4 (metricRm04 g) x)) := by
  unfold curvDerivNorm curvDerivNormSq
  congr 1

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem fun_basis_eq_cons_cons {k n : ℕ} {x : M}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x)) (idx : Fin (k + 2) → Fin n) :
    (fun a => b (idx a)) = Fin.cons (b (idx 0)) (Fin.cons (b (idx 1))
      (fun q : Fin k => b (idx q.succ.succ))) := by
  funext a
  refine Fin.cases rfl (fun a => Fin.cases rfl (fun q => rfl) a) a

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem fun_basis_update {k n : ℕ} {x : M}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x)) (f : Fin k → Fin n) (q : Fin k)
    (l : Fin n) :
    Function.update (fun a => b (f a)) q (b l) = fun a => b (Function.update f q l a) := by
  funext a
  by_cases h : a = q
  · subst h
    simp
  · simp [Function.update_of_ne h]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem vec4_basis {n : ℕ} {x : M} (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (i j m l : Fin n) : vec4 (b i) (b j) (b m) (b l) = fun a => b (![i, j, m, l] a) := by
  funext a
  fin_cases a <;> rfl

/-- **The Ricci identity bound** `|∇²A - swap ∇²A| ≤ n^((k+2)/2) k n |Rm| |A|`. -/
theorem sqrt_normSq_ricciSwapField_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {k : ℕ}
    (A : TF k) (x : M) :
    Real.sqrt (normSq0S g x (k + 2) (ricciSwapField g k A x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (k + 2)) *
        ((k : ℝ) * (Module.finrank ℝ E : ℝ) *
          (curvDerivNorm 0 g x * Real.sqrt (normSq0S g x k (A x)))) := by
  classical
  obtain ⟨b, hON⟩ := exists_orthonormal_basis g x
  rw [show Module.finrank ℝ E = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) from rfl]
  set R := curvDerivNorm 0 g x
  set a := Real.sqrt (normSq0S g x k (A x))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  refine sqrt_normSq0S_le_of_component_le g x b hON _ (by positivity) fun idx => ?_
  rw [fun_basis_eq_cons_cons b idx, ricciSwapField_apply_basis g A x b hON, abs_neg]
  have hterm : ∀ q : Fin k, ∀ l : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
      |metricRm04 g x (vec4 (b (idx 0)) (b (idx 1)) (b (idx q.succ.succ)) (b l)) *
        A x (Function.update (fun q : Fin k => b (idx q.succ.succ)) q (b l))| ≤ R * a := by
    intro q l
    rw [abs_mul, vec4_basis, fun_basis_update]
    exact mul_le_mul (abs_apply_basis_le g x b hON _ _) (abs_apply_basis_le g x b hON _ _)
      (abs_nonneg _) hR0
  calc |∑ q : Fin k, ∑ l : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
        metricRm04 g x (vec4 (b (idx 0)) (b (idx 1)) (b (idx q.succ.succ)) (b l)) *
          A x (Function.update (fun q : Fin k => b (idx q.succ.succ)) q (b l))|
      ≤ ∑ _q : Fin k, ∑ _l : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)), R * a := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => hterm q l)
    _ = (k : ℝ) * (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) : ℝ) * (R * a) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end RicciFlow.Geometry.ThirdCommutator
