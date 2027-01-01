/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Uniform central-cutoff Laplacian bounds in actual smooth charts

Only inverse metric and Christoffel coefficient bounds and the two ordinary
cutoff derivatives are needed. These are the finite jets retained by classical
smooth chart convergence. Outside the cutoff support the Laplacian is zero.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

private theorem chart_trace_bound {n : ℕ}
    (a : Fin n → Fin n → ℝ) (b : Fin n → Fin n → Fin n → ℝ)
    (d : Fin n → ℝ) (e : Fin n → Fin n → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i j, |a i j| ≤ A) (hb : ∀ i j k, |b i j k| ≤ A)
    (hd : ∀ k, |d k| ≤ B) (he : ∀ i j, |e i j| ≤ B) :
    |∑ i, ∑ j, a i j * (e i j - ∑ k, b i j k * d k)| ≤
      (n : ℝ) ^ 2 * A * (B + n * (A * B)) := by
  have hs (i j : Fin n) : |∑ k, b i j k * d k| ≤ (n : ℝ) * (A * B) := by
    calc
      _ ≤ ∑ k, |b i j k * d k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, A * B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hb i j k) (hd k) (abs_nonneg _) hA
      _ = _ := by simp
  have ht (i j : Fin n) : |a i j * (e i j - ∑ k, b i j k * d k)| ≤
      A * (B + n * (A * B)) := by
    rw [abs_mul]
    exact mul_le_mul (ha i j) ((abs_sub _ _).trans (add_le_add (he i j) (hs i j)))
      (abs_nonneg _) hA
  calc
    _ ≤ ∑ i, |∑ j, a i j * (e i j - ∑ k, b i j k * d k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i j * (e i j - ∑ k, b i j k * d k)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, A * (B + n * (A * B)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = _ := by simp; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Actual metric Laplacians of a central chart cutoff are uniformly bounded
by the displayed finite coordinate-jet bounds. This can be applied to every
late inner approximation after retaining its local first metric jet. -/
theorem cutoff_laplacian_abs_le_of_chart_bounds
    (g : SmoothRiemannianMetric I M) (a : M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hchart : ∀ x ∈ (chartAt H a).source, χ x = f (extChartAt I a x))
    (hsupport : tsupport χ ⊆ (chartAt H a).source)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x ∈ tsupport χ, ∀ i j,
      |chartInvGramOnE (I := I) g a i j (extChartAt I a x)| ≤ A)
    (hb : ∀ x ∈ tsupport χ, ∀ i j k,
      |chartChristoffel (I := I) g a i j k (extChartAt I a x)| ≤ A)
    (hd : ∀ x ∈ tsupport χ, ∀ k,
      |fderiv ℝ f (extChartAt I a x) (chartModelBasis E k)| ≤ B)
    (he : ∀ x ∈ tsupport χ, ∀ i j,
      |fderiv ℝ (fderiv ℝ f) (extChartAt I a x)
        (chartModelBasis E i) (chartModelBasis E j)| ≤ B) (x : M) :
    |laplacian (LeviCivita g) g χ x| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * A * (B + Module.finrank ℝ E * (A * B)) := by
  by_cases hx : x ∈ tsupport χ
  · have hxchart := hsupport hx
    have heq : χ =ᶠ[𝓝 x] f ∘ extChartAt I a := by
      filter_upwards [(chartAt H a).open_source.mem_nhds hxchart] with y hy
      exact hchart y hy
    have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ extChartAt I a) x :=
      hf.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hxchart)
    rw [laplacian_congr_of_eventuallyEq _ _ (hχ x) hcomp heq,
      laplacian_comp_extChartAt g a hxchart (hf.contDiffAt.of_le (by decide))]
    exact chart_trace_bound _ _ _ _ hA (ha x hx) (hb x hx) (hd x hx) (he x hx)
  · have hz := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hx)).1
    rw [hz, abs_zero]
    positivity

end RicciFlow.VolumeDichotomy
