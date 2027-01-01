/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.MetricDerivative
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration of the connection variation on a fixed angular manifold

For a smooth metric family `g` with metric speed `h`, Qin's differentiated
Koszul formula controls the time derivative of the Levi-Civita connection by
the Hilbert–Schmidt norm of the intrinsic derivative of `h`. Uniform metric
equivalence makes it possible to integrate after testing in one fixed metric.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.SphericalEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

local notation "Field" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Fiber" => TangentSpace I

/-- Length of a tangent vector in a specified metric on the fixed manifold. -/
def metricLength (g : Metric) (x : M) (v : Fiber x) : ℝ := √(g.inner x v v)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem metricLength_nonneg (g : Metric) (x : M) (v : Fiber x) : 0 ≤ metricLength g x v :=
  Real.sqrt_nonneg _

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
@[simp] theorem metricLength_sq (g : Metric) (x : M) (v : Fiber x) :
    metricLength g x v ^ 2 = g.inner x v v := Real.sq_sqrt (metric_inner_self_nonneg g x v)

/-- The intrinsic norm of the spatial covariant derivative of the metric speed. -/
def metricSpeedGradientNorm (g : Metric) (h : Field 2) (x : M) : ℝ :=
  √(normSq0S g x 3 (totalNabla0SFun 2 (LeviCivita g) h x))

omit [T2Space M] [BoundarylessManifold I M] in
private theorem abs_speedGradient_apply_le (g : Metric) (h : Field 2) (x : M) (u v w : Fiber x) :
    |totalNabla0SFun 2 (LeviCivita g) h x (Fin.cons u (vec2 v w))| ≤
      metricSpeedGradientNorm g h x * metricLength g x u *
        metricLength g x v * metricLength g x w := by
  have hcs := abs_apply_le_norm0S g x 3 (totalNabla0SFun 2 (LeviCivita g) h x)
    (Fin.cons u (vec2 v w))
  simpa [metricSpeedGradientNorm, metricLength, Fin.prod_univ_succ, vec2, mul_assoc] using hcs

/-- Operator estimate for the variation tensor, in the instantaneous metric. -/
theorem leviCivitaVariation_length_le (g : ℝ → Metric) (h : Field 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (Fiber)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (x : M) (v w : Fiber x) :
    metricLength (g t) x (leviCivitaVariation g t x w v) ≤
      3 / 2 * metricSpeedGradientNorm (g t) h x *
        metricLength (g t) x w * metricLength (g t) x v := by
  let z := leviCivitaVariation g t x w v
  let N := metricLength (g t) x
  let B := metricSpeedGradientNorm (g t) h x
  have hz : 0 ≤ N z := metricLength_nonneg ..
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hw : 0 ≤ N w := metricLength_nonneg ..
  have hv : 0 ≤ N v := metricLength_nonneg ..
  change N z ≤ 3 / 2 * B * N w * N v
  rcases hz.eq_or_lt with heq | hpos
  · rw [← heq]
    positivity
  have hsq : N z ^ 2 = (g t).inner x z z := metricLength_sq ..
  have hK := leviCivita_variation_koszul g h t hderiv hsmooth x v w z
  change 2 * (g t).inner x z z = _ at hK
  have h₁ := (le_abs_self _).trans (abs_speedGradient_apply_le (g t) h x v w z)
  have h₂ := (le_abs_self _).trans (abs_speedGradient_apply_le (g t) h x w v z)
  have h₃ := (neg_le_abs _).trans (abs_speedGradient_apply_le (g t) h x z v w)
  change _ ≤ B * N v * N w * N z at h₁
  change _ ≤ B * N w * N v * N z at h₂
  change _ ≤ B * N z * N v * N w at h₃
  apply (mul_le_mul_iff_left₀ hpos).mp
  nlinarith only [hK, hsq, h₁, h₂, h₃]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- Pointwise vector-length comparisons in both directions. -/
theorem metricLength_comparison {g₀ g : Metric} {K : Set M} {C : ℝ}
    (he : MetricUniformEquivalentOn K g₀ g C) {x : M} (hx : x ∈ K) (v : Fiber x) :
    metricLength g x v ≤ √C * metricLength g₀ x v ∧
      metricLength g₀ x v ≤ √C * metricLength g x v := by
  have hC := zero_lt_one.trans_le he.1
  obtain ⟨hl, hu⟩ := he.2 x hx v
  have hl' := mul_le_mul_of_nonneg_left hl hC.le
  rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hl'
  exact ⟨(Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_mul hC.le _),
    (Real.sqrt_le_sqrt hl').trans_eq (Real.sqrt_mul hC.le _)⟩

/-- The difference of the endpoint connections is controlled in a fixed metric
by the integral of the first intrinsic derivative of the metric speed. The
spatial set and the testing metric are independent of time. -/
theorem connectionDifference_length_le_integral (g : ℝ → Metric) (h : ℝ → Field 2)
    (R : Metric) {a b C : ℝ} (hab : a ≤ b) {K : Set M} {e : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, ∀ x v w,
      HasDerivAt (fun s => (g s).inner x v w) (h t x (vec2 v w)) t)
    (hsmooth : ∀ t ∈ Icc a b, ∀ (Y Z : ContMDiffSection I E ∞ (Fiber)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (hequiv : ∀ t ∈ Icc a b, MetricUniformEquivalentOn K R (g t) C)
    (hgrad : ∀ t ∈ Icc a b, ∀ x ∈ K, metricSpeedGradientNorm (g t) (h t) x ≤ e t)
    (hint : IntegrableOn e (Icc a b)) {x : M} (hx : x ∈ K) (w v : Fiber x) :
    metricLength R x (CovariantDerivative.difference (LeviCivita (g b)) (LeviCivita (g a)) x w v)
      ≤ 3 / 2 * √C ^ 3 * (∫ t in a..b, e t) * metricLength R x w * metricLength R x v := by
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  let A := CovariantDerivative.difference (LeviCivita (g b)) (LeviCivita (g a)) x w v
  let N := metricLength R x
  let L := (R.inner x).flip A
  let F := fun t : ℝ => L ((LeviCivita (g t)) Y x v)
  let dF := fun t : ℝ => L (leviCivitaVariation g t x w v)
  let B := 3 / 2 * √C ^ 3 * N w * N v * N A
  have hDF (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F (dF t) t := by
    apply L.hasFDerivAt.comp_hasDerivAt
    rw [← hY]
    exact leviCivita_hasDerivAt_of_metric_deriv g (h t) t (hderiv t ht) (hsmooth t ht)
      Y.mdifferentiableAt v
  have hgrad' (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ e t :=
    (Real.sqrt_nonneg _).trans (hgrad t ht x hx)
  have he' : 0 ≤ ∫ t in a..b, e t := intervalIntegral.integral_nonneg hab hgrad'
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : dF t ≤ B * e t := by
    let Z := leviCivitaVariation g t x w v
    have hZ := leviCivitaVariation_length_le g (h t) t (hderiv t ht) (hsmooth t ht) x v w
    have hlen := metricLength_comparison (hequiv t ht) hx
    calc
      dF t ≤ |R.inner x Z A| := le_abs_self _
      _ ≤ N Z * N A := Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt R x Z A
      _ ≤ (√C * (3 / 2 * e t * (√C * N w) * (√C * N v))) * N A := by
        apply mul_le_mul_of_nonneg_right _ (metricLength_nonneg ..)
        apply (hlen Z).2.trans
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply hZ.trans
        have he0 := hgrad' t ht
        gcongr <;> first
          | exact hgrad t ht x hx
          | exact (hlen w).1
          | exact (hlen v).1
          | (dsimp [N, metricLength]; positivity)
      _ = B * e t := by dsimp only [B]; ring
  have hFTC := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun t ht => (hDF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hDF t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (hint.const_mul B) (fun t ht => hbound t (Ioo_subset_Icc_self ht))
  have hA : A = (LeviCivita (g b)) Y x v - (LeviCivita (g a)) Y x v := by
    dsimp only [A]
    rw [← hY]
    change (IsCovariantDerivativeOn.difference _ _ x) (Y x) v = _
    rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) Y.mdifferentiableAt]
    rfl
  have hFs : F b - F a = N A ^ 2 := by
    dsimp only [F]
    rw [← map_sub, ← hA]
    exact (metricLength_sq R x A).symm
  rw [hFs, intervalIntegral.integral_const_mul] at hFTC
  change N A ≤ 3 / 2 * √C ^ 3 * (∫ t in a..b, e t) * N w * N v
  have hNA : 0 ≤ N A := metricLength_nonneg ..
  have hNw : 0 ≤ N w := metricLength_nonneg ..
  have hNv : 0 ≤ N v := metricLength_nonneg ..
  rcases hNA.eq_or_lt with heq | hpos
  · rw [← heq]
    positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  dsimp only [B] at hFTC
  linarith only [hFTC]

end BryantBlueprint.SphericalEnd
