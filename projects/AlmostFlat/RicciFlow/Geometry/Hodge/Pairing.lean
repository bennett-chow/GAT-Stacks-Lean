/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.NormalizedAlternating
import DifferentialGeometry.Tensor.Alternating.Curry
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Alternating

/-!
# Normalized pairings for the exterior derivative and codifferential

The unnormalized slot sum `uncurryFin` is adjoint, in the ordinary exterior-power
metric, to contraction in an orthonormal frame. The coefficient proof counts the
`k + 1` insertion slots and cancels that factor against `(k + 1)!`. In particular,
no extra factorial is attached to the covariant-derivative direction.

We also prove the Leibniz rule for the actual normalized bundle metric and an
arbitrary metric-compatible induced alternating connection. These are pointwise
identities; integration by parts and Hilbert-space completion are separate steps.
The operator norm on continuous alternating maps is unchanged.
-/

noncomputable section

open scoped BigOperators

open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sum_uncurry_slot {ι : Type*} [Fintype ι] {k : ℕ}
    (e : ι → E) (A : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)
    (b : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) (p : Fin (k + 1)) :
    ∑ v : Fin (k + 1) → ι,
      ((-1 : ℤ) ^ p.val • A (e (v p)) (fun j => e (v (p.succAbove j)))) *
        b (fun j => e (v j)) =
      ∑ i, ∑ v : Fin k → ι, A (e i) (fun j => e (v j)) * b (Fin.cons (e i) (fun j => e (v j))) := by
  classical
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (k + 1) => ι) p)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hargs : (fun j => e ((p.insertNth i v : Fin (k + 1) → ι) j)) =
      p.insertNth (e i) (fun j => e (v j)) := by
    ext j
    cases j using Fin.succAboveCases p <;> simp
  rw [hargs]
  have h := b.neg_one_pow_smul_map_insertNth p (e i) (fun j => e (v j))
  rw [zsmul_eq_mul] at h ⊢
  rw [mul_assoc, mul_left_comm]
  exact congrArg (A (e i) (fun j => e (v j)) * ·) h

/-- Ordered coefficients of unnormalized alternation against an alternating map.
No orthonormality or nonempty-index assumption is needed for this finite identity. -/
theorem ContinuousAlternatingMap.sum_uncurryFin_mul {ι : Type*} [Fintype ι] {k : ℕ}
    (e : ι → E) (A : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)
    (b : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    ∑ v : Fin (k + 1) → ι, uncurryFin A (fun j => e (v j)) * b (fun j => e (v j)) =
      (k + 1 : ℝ) * ∑ i, ∑ v : Fin k → ι,
        A (e i) (fun j => e (v j)) * b (Fin.cons (e i) (fun j => e (v j))) := by
  simp only [uncurryFin_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _p : Fin (k + 1), ∑ i, ∑ v : Fin k → ι,
        A (e i) (fun j => e (v j)) * b (Fin.cons (e i) (fun j => e (v j))) := by
      apply Finset.sum_congr rfl
      intro p _
      exact sum_uncurry_slot e A b p
    _ = _ := by simp

open Bundle
open scoped Manifold ContDiff

namespace Bundle

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Alternation and insertion are adjoint for the normalized exterior metric. -/
theorem normalizedAlternatingRiemannianMetric_inner_uncurryFin {ι : Type*} [Fintype ι]
    (k : ℕ) (x : B) (e : OrthonormalBasis ι ℝ (V x))
    (A : V x →L[ℝ] V x [⋀^Fin k]→L[ℝ] ℝ)
    (b : V x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (normalizedAlternatingRiemannianMetric (F := F) V (k + 1)).inner x (uncurryFin A) b =
      ∑ i, (normalizedAlternatingRiemannianMetric (F := F) V k).inner x
        (A (e i)) (b.curryLeft (e i)) := by
  rw [normalizedAlternatingRiemannianMetric_inner_eq_sum V (k + 1) x e,
    ContinuousAlternatingMap.sum_uncurryFin_mul]
  simp_rw [normalizedAlternatingRiemannianMetric_inner_eq_sum V k x e,
    curryLeft_apply_apply]
  rw [← Finset.mul_sum]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  rfl

end Bundle


namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- Metric compatibility for the normalized pairing, without changing the
operator-norm instances on the alternating-map bundle. -/
theorem IsMetricCompatible.normalizedAlternating_mvfderiv_inner
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (k : ℕ)
    {a b : ∀ x, V x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x)
    (hb : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, b y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x)
    (X : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ)
        (fun y => (normalizedAlternatingRiemannianMetric (F := F) V k).inner y (a y) (b y)) x X =
      (normalizedAlternatingRiemannianMetric (F := F) V k).inner x
          (CovariantDerivative.alternating cov k a x X) (b x) +
        (normalizedAlternatingRiemannianMetric (F := F) V k).inner x
          (a x) (CovariantDerivative.alternating cov k b x X) := by
  -- The nonzero-scalar derivative argument also covers the totalized derivative
  -- at a nondifferentiable function; compare LeviCivita/Scaling.lean.
  have hd : mfderiv I 𝓘(ℝ, ℝ)
      ((k.factorial : ℝ)⁻¹ • fun y =>
        (alternatingRiemannianMetric (F := F) V k).inner y (a y) (b y)) x =
      (k.factorial : ℝ)⁻¹ • mfderiv I 𝓘(ℝ, ℝ)
        (fun y => (alternatingRiemannianMetric (F := F) V k).inner y (a y) (b y)) x := by
    let f := fun y => (alternatingRiemannianMetric (F := F) V k).inner y (a y) (b y)
    let c : ℝ := (k.factorial : ℝ)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    change mfderiv I 𝓘(ℝ, ℝ) (c • f) x = c • mfderiv I 𝓘(ℝ, ℝ) f x
    by_cases hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
    · exact const_smul_mfderiv hf c
    · have hcf : ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) (c • f) x := by
        intro h
        have hi := h.const_smul c⁻¹
        have heq : (c⁻¹ • (c • f) : M → ℝ) = f := by
          funext y
          simp [Pi.smul_apply, smul_eq_mul, hc]
        exact hf (heq ▸ hi)
      rw [mfderiv_zero_of_not_mdifferentiableAt hf,
        mfderiv_zero_of_not_mdifferentiableAt hcf, smul_zero]
      rfl
  have hfun : (fun y =>
      (normalizedAlternatingRiemannianMetric (F := F) V k).inner y (a y) (b y)) =
      ((k.factorial : ℝ)⁻¹ • fun y =>
        (alternatingRiemannianMetric (F := F) V k).inner y (a y) (b y)) := by
    funext y
    exact normalizedAlternatingRiemannianMetric_inner V k y (a y) (b y)
  rw [hfun, hd]
  have hs := congrArg (fun r : ℝ => (k.factorial : ℝ)⁻¹ * r)
    (hcov.alternating_mvfderiv_inner k ha hb X)
  have hr : (k.factorial : ℝ)⁻¹ *
      ((alternatingRiemannianMetric (F := F) V k).inner x
          (CovariantDerivative.alternating cov k a x X) (b x) +
        (alternatingRiemannianMetric (F := F) V k).inner x
          (a x) (CovariantDerivative.alternating cov k b x X)) =
      (normalizedAlternatingRiemannianMetric (F := F) V k).inner x
          (CovariantDerivative.alternating cov k a x X) (b x) +
        (normalizedAlternatingRiemannianMetric (F := F) V k).inner x
          (a x) (CovariantDerivative.alternating cov k b x X) := by
    rw [normalizedAlternatingRiemannianMetric_inner, normalizedAlternatingRiemannianMetric_inner,
      mul_add]
  exact hs.trans hr

end CovariantDerivative
