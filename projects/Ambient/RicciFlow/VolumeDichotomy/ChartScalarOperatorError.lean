/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates

/-! # Scalar operator errors from the actual first metric jets

These finite coordinate estimates combine native inverse-Gram and Christoffel
convergence with bounds for the two scalar derivatives. They do not assume
convergence of the Laplacian or the gradient defect.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

private theorem scalar_trace_difference_bound {n : ℕ}
    (a a' : Fin n → Fin n → ℝ) (b b' : Fin n → Fin n → Fin n → ℝ)
    (d : Fin n → ℝ) (e : Fin n → Fin n → ℝ) {A D δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i j, |a' i j| ≤ A) (hb : ∀ i j k, |b i j k| ≤ A)
    (had : ∀ i j, |a' i j - a i j| ≤ δ)
    (hbd : ∀ i j k, |b' i j k - b i j k| ≤ δ)
    (hd : ∀ k, |d k| ≤ D) (he : ∀ i j, |e i j| ≤ D) :
    |(∑ i, ∑ j, a' i j * (e i j - ∑ k, b' i j k * d k)) -
      (∑ i, ∑ j, a i j * (e i j - ∑ k, b i j k * d k))| ≤
        (n : ℝ) ^ 2 * δ * (D + 2 * n * (A * D)) := by
  have hs (i j : Fin n) : |∑ k, b i j k * d k| ≤ (n : ℝ) * (A * D) := by
    calc
      _ ≤ ∑ k, |b i j k * d k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, A * D := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hb i j k) (hd k) (abs_nonneg _) hA
      _ = _ := by simp
  have hds (i j : Fin n) : |∑ k, (b i j k - b' i j k) * d k| ≤
      (n : ℝ) * (δ * D) := by
    calc
      _ ≤ ∑ k, |(b i j k - b' i j k) * d k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, δ * D := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul (hbd i j k) (hd k) (abs_nonneg _) hδ
      _ = _ := by simp
  have ht (i j : Fin n) :
      |a' i j * (e i j - ∑ k, b' i j k * d k) -
        a i j * (e i j - ∑ k, b i j k * d k)| ≤ δ * (D + 2 * n * (A * D)) := by
    have hid : a' i j * (e i j - ∑ k, b' i j k * d k) -
        a i j * (e i j - ∑ k, b i j k * d k) =
      (a' i j - a i j) * (e i j - ∑ k, b i j k * d k) +
        a' i j * (∑ k, (b i j k - b' i j k) * d k) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hid]
    calc
      _ ≤ |(a' i j - a i j) * (e i j - ∑ k, b i j k * d k)| +
          |a' i j * (∑ k, (b i j k - b' i j k) * d k)| := abs_add_le _ _
      _ ≤ δ * (D + n * (A * D)) + A * (n * (δ * D)) := by
        apply add_le_add
        · rw [abs_mul]
          exact mul_le_mul (had i j)
            ((abs_sub _ _).trans (add_le_add (he i j) (hs i j))) (abs_nonneg _) hδ
        · rw [abs_mul]
          exact mul_le_mul (ha i j) (hds i j) (abs_nonneg _) hA
      _ = _ := by ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |∑ j, (a' i j * (e i j - ∑ k, b' i j k * d k) -
        a i j * (e i j - ∑ k, b i j k * d k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a' i j * (e i j - ∑ k, b' i j k * d k) -
        a i j * (e i j - ∑ k, b i j k * d k)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ * (D + 2 * n * (A * D)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = _ := by simp; ring

private theorem scalar_gram_difference_bound {n : ℕ}
    (a a' : Fin n → Fin n → ℝ) (d : Fin n → ℝ) {D δ : ℝ}
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (had : ∀ i j, |a' i j - a i j| ≤ δ)
    (hd : ∀ i, |d i| ≤ D) :
    |(∑ i, ∑ j, a' i j * d j * d i) - (∑ i, ∑ j, a i j * d j * d i)| ≤
      (n : ℝ) ^ 2 * δ * D ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hb (i j : Fin n) : |a' i j * d j * d i - a i j * d j * d i| ≤ δ * D ^ 2 := by
    rw [show a' i j * d j * d i - a i j * d j * d i =
      (a' i j - a i j) * d j * d i by ring, abs_mul, abs_mul]
    have hmul := mul_le_mul (had i j) (hd j) (abs_nonneg _) hδ
    simpa only [pow_two, mul_assoc] using mul_le_mul hmul (hd i) (abs_nonneg _)
      (mul_nonneg hδ hD)
  calc
    _ ≤ ∑ i, |∑ j, (a' i j * d j * d i - a i j * d j * d i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a' i j * d j * d i - a i j * d j * d i| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ * D ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = _ := by simp; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual scalar Gram error is Lipschitz in inverse metric coefficients. -/
theorem normGradSq_difference_le_chart_bounds
    (g h : SmoothRiemannianMetric I M) (p : M) (f : E → ℝ) {x : M}
    (hx : x ∈ (chartAt H p).source) {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hdiff : ∀ i j, |chartInvGramOnE (I := I) h p i j (extChartAt I p x) -
      chartInvGramOnE (I := I) g p i j (extChartAt I p x)| ≤ δ)
    (hd : ∀ i, |fderiv ℝ f (extChartAt I p x) (chartModelBasis E i)| ≤ D) :
    |normGradSqFun h (f ∘ extChartAt I p) x - normGradSqFun g (f ∘ extChartAt I p) x| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * δ * D ^ 2 := by
  have hxt : extChartAt I p x ∈ interior (extChartAt I p).target := by
    rw [(isOpen_extChartAt_target (I := I) p).interior_eq]
    exact (extChartAt I p).map_source (by simpa only [extChartAt_source] using hx)
  rw [normGradSqFun_comp_extChartAt h p hx hxt, normGradSqFun_comp_extChartAt g p hx hxt]
  exact scalar_gram_difference_bound _ _ _ hD hδ hdiff hd

/-- The actual Laplacian error is controlled by inverse metric and connection
coefficient errors together with the two ordinary scalar derivatives. -/
theorem laplacian_difference_le_chart_bounds [T2Space M]
    (g h : SmoothRiemannianMetric I M) (p : M) (f : E → ℝ) {x : M}
    (hx : x ∈ (chartAt H p).source) (hf : ContDiffAt ℝ 2 f (extChartAt I p x))
    {A D δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i j, |chartInvGramOnE (I := I) h p i j (extChartAt I p x)| ≤ A)
    (hb : ∀ i j k, |chartChristoffel (I := I) g p i j k (extChartAt I p x)| ≤ A)
    (had : ∀ i j, |chartInvGramOnE (I := I) h p i j (extChartAt I p x) -
      chartInvGramOnE (I := I) g p i j (extChartAt I p x)| ≤ δ)
    (hbd : ∀ i j k, |chartChristoffel (I := I) h p i j k (extChartAt I p x) -
      chartChristoffel (I := I) g p i j k (extChartAt I p x)| ≤ δ)
    (hd : ∀ i, |fderiv ℝ f (extChartAt I p x) (chartModelBasis E i)| ≤ D)
    (he : ∀ i j, |fderiv ℝ (fderiv ℝ f) (extChartAt I p x)
      (chartModelBasis E i) (chartModelBasis E j)| ≤ D) :
    |laplacian (LeviCivita h) h (f ∘ extChartAt I p) x -
      laplacian (LeviCivita g) g (f ∘ extChartAt I p) x| ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * δ * (D + 2 * Module.finrank ℝ E * (A * D)) := by
  rw [laplacian_comp_extChartAt h p hx hf, laplacian_comp_extChartAt g p hx hf]
  exact scalar_trace_difference_bound _ _ _ _ _ _ hA hδ ha hb had hbd hd he

end RicciFlow.VolumeDichotomy
