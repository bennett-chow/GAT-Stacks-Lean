/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Chart
import Mathlib.Algebra.Order.Chebyshev

/-!
# Entrywise harmonic-coordinate control and uniform ellipticity

The spectral error of a matrix with each entry bounded by ε is at most nε.
We retain this dimension factor in extracting ellipticity from (2.10).
The quantitative chart-distance results use the intrinsic quadratic bounds.
-/

noncomputable section
open Set Manifold
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

/-- Two-sided bounds on lengths of all tangent vectors under the chart differential. -/
structure IsUniformlyEllipticOn (g : SmoothRiemannianMetric (𝓡 n) M)
    (φ : Coordinates n → M) (U : Set (Coordinates n)) (m L : ℝ) : Prop where
  lower_pos : 0 < m
  upper_nonneg : 0 ≤ L
  lower : ∀ z ∈ U, ∀ v : Coordinates n, m ^ 2 * ‖v‖ ^ 2 ≤
    g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v)
  upper : ∀ z ∈ U, ∀ v : Coordinates n,
    g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v) ≤
      L ^ 2 * ‖v‖ ^ 2

theorem inner_mfderiv_eq_coefficient_sum (g : SmoothRiemannianMetric (𝓡 n) M)
    (φ : Coordinates n → M) (z v : Coordinates n) :
    g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v) =
      ∑ i : Fin n, ∑ j : Fin n, v i * (v j * coefficient g φ i j z) := by
  let D := mfderiv (𝓡 n) (𝓡 n) φ z
  let e (i : Fin n) : TangentSpace (𝓡 n) z := EuclideanSpace.single i 1
  have hv : (v : TangentSpace (𝓡 n) z) = ∑ i, v i • e i := by
    change v = ∑ i, v i • EuclideanSpace.single i 1
    ext j
    simp [Pi.single_apply, mul_ite]
  have hd := congrArg D hv
  change g.inner (φ z) (D v) (D v) = _
  rw [hd]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [g.symm (φ z) (D (e j)) (D (e i))]
  rfl

theorem quadratic_error_le_of_entrywise {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : Coordinates n → M} {z : Coordinates n} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, |coefficient g φ i j z - if i = j then 1 else 0| ≤ ε)
    (v : Coordinates n) :
    |g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v) - ‖v‖ ^ 2| ≤
      ε * n * ‖v‖ ^ 2 := by
  classical
  let δ (i j : Fin n) : ℝ := if i = j then 1 else 0
  let e (i j : Fin n) := coefficient g φ i j z - δ i j
  have hid : ∑ i : Fin n, ∑ j : Fin n, v i * (v j * δ i j) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [δ, mul_ite, sq]
  have heq : g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v) -
      ‖v‖ ^ 2 = ∑ i, ∑ j, v i * (v j * e i j) := by
    rw [inner_mfderiv_eq_coefficient_sum, ← hid]
    simp only [e, mul_sub, Finset.sum_sub_distrib]
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => |v i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs, ← EuclideanSpace.real_norm_sq_eq] at hsq
  rw [heq]
  calc
    _ ≤ ∑ i, |∑ j, v i * (v j * e i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * (v j * e i j)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i| * (|v j| * ε) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _))
        (abs_nonneg _)
    _ = ε * (∑ i, |v i|) ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, sq]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsq hε]

theorem IsChart.entrywise_error {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {r : ℝ} {x : M}
    (h : IsChart g x r φ) {z : Coordinates n} (hz : z ∈ Metric.ball 0 r) (i j : Fin n) :
    |coefficient g φ i j z - if i = j then 1 else 0| ≤ 1 / 1000 := by
  let f (w : Coordinates n) := coefficient g φ i j w - if i = j then 1 else 0
  have hp : ENNReal.ofReal |f z| ≤ uniformNormOn (Metric.ball 0 r) f :=
    le_iSup_of_le ⟨z, hz⟩ le_rfl
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (1 / 1000 : ℝ))).mp
  exact hp.trans ((le_add_right le_rfl).trans (h.metric_bound i j i))

/-- The printed coordinate bound gives a uniform lower eigenvalue for n < 1000. -/
theorem IsChart.elliptic_of_dim_lt {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {r : ℝ} {x : M}
    (h : IsChart g x r φ) (hn : n < 1000) :
    IsUniformlyEllipticOn g φ (Metric.ball 0 r) (Real.sqrt (1 - (n : ℝ) / 1000))
      (Real.sqrt (1 + (n : ℝ) / 1000)) := by
  have hn' : (n : ℝ) < 1000 := by exact_mod_cast hn
  have hm : 0 < 1 - (n : ℝ) / 1000 := by linarith
  have hL : 0 < 1 + (n : ℝ) / 1000 := by positivity
  have hb (z : Coordinates n) (hz : z ∈ Metric.ball 0 r) (v : Coordinates n) :=
    quadratic_error_le_of_entrywise (g := g) (φ := φ) (z := z) (ε := 1 / 1000)
      (by norm_num) (h.entrywise_error hz) v
  constructor
  · exact Real.sqrt_pos.mpr hm
  · exact Real.sqrt_nonneg _
  · intro z hz v
    rw [Real.sq_sqrt hm.le]
    linarith [(abs_le.mp (hb z hz v)).1]
  · intro z hz v
    rw [Real.sq_sqrt hL.le]
    linarith [(abs_le.mp (hb z hz v)).2]

end DifferentialGeometry.HarmonicRadius
