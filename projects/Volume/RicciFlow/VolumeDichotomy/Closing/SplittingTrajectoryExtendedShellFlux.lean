/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryShellFlux

/-! # Finite-shell flux for the actual extended regular-radius profile

Infinite radius is retained literally. The auxiliary clipping phase is only
an order classifier; it requires no differentiability or measurability.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original extended-radius shell alone pays the actual gradient flux,
including at infinite-radius points. No outer finite-volume premise is used. -/
theorem splittingTrajectory_extended_radius_flux_of_finite_shell
    (g : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞) (η : M → ℝ)
    (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hrange : ∀ x, η x ∈ Icc 0 1)
    (r : ℝ≥0) (hzero : ∀ x, R x ≤ r → η x = 0)
    (hone : ∀ x, (2 * r : ℝ≥0) ≤ R x → η x = 1)
    {A : ℝ} (hgrad : ∀ x, Real.sqrt (normGradSqFun g η x) ≤ A)
    (ν : Measure M) {K : Set M} (hK : MeasurableSet K)
    (hfin : ν (K ∩ {x | (r : ℝ≥0∞) < R x ∧ R x < (2 * r : ℝ≥0)}) < ⊤) :
    IntegrableOn (fun x => Real.sqrt (normGradSqFun g η x)) K ν ∧
      (∫ x in K, Real.sqrt (normGradSqFun g η x) ∂ν) ≤
        A * ν.real (K ∩ {x | (r : ℝ≥0∞) < R x ∧ R x < (2 * r : ℝ≥0)}) := by
  classical
  let f : M → ℝ := fun x => if R x ≤ r then 0 else
    if (2 * r : ℝ≥0) ≤ R x then 1 else 1 / 2
  have hz (x : M) (hx : f x ≤ 0) : η x = 0 := by
    by_cases hl : R x ≤ r
    · exact hzero x hl
    · by_cases hh : (2 * r : ℝ≥0) ≤ R x
      · have hfx : f x = 1 := by simp only [f, ite_eq_right hl, ite_eq_left hh]
        rw [hfx] at hx
        norm_num at hx
      · have hfx : f x = 1 / 2 := by simp only [f, ite_eq_right hl, ite_eq_right hh]
        rw [hfx] at hx
        norm_num at hx
  have ho (x : M) (hx : 1 ≤ f x) : η x = 1 := by
    by_cases hl : R x ≤ r
    · have hfx : f x = 0 := by simp only [f, ite_eq_left hl]
      rw [hfx] at hx
      norm_num at hx
    · by_cases hh : (2 * r : ℝ≥0) ≤ R x
      · exact hone x hh
      · have hfx : f x = 1 / 2 := by simp only [f, ite_eq_right hl, ite_eq_right hh]
        rw [hfx] at hx
        norm_num at hx
  have hs : {x | 0 < f x ∧ f x < 1} =
      {x | (r : ℝ≥0∞) < R x ∧ R x < (2 * r : ℝ≥0)} := by
    ext x
    change (0 < f x ∧ f x < 1) ↔
      (r : ℝ≥0∞) < R x ∧ R x < (2 * r : ℝ≥0)
    by_cases hl : R x ≤ r
    · have hfx : f x = 0 := by simp only [f, ite_eq_left hl]
      rw [hfx]
      constructor
      · intro hx
        exact False.elim ((lt_irrefl 0) hx.1)
      · intro hx
        exact False.elim ((not_lt_of_ge hl) hx.1)
    · by_cases hh : (2 * r : ℝ≥0) ≤ R x
      · have hfx : f x = 1 := by simp only [f, ite_eq_right hl, ite_eq_left hh]
        rw [hfx]
        constructor
        · intro hx
          exact False.elim ((lt_irrefl 1) hx.2)
        · intro hx
          exact False.elim ((not_lt_of_ge hh) hx.2)
      · have hfx : f x = 1 / 2 := by simp only [f, ite_eq_right hl, ite_eq_right hh]
        rw [hfx]
        constructor
        · intro _
          exact ⟨lt_of_not_ge hl, lt_of_not_ge hh⟩
        · intro _
          norm_num
  have hf : ν (K ∩ {x | 0 < f x ∧ f x < 1}) < ⊤ := by
    simpa only [hs] using hfin
  simpa only [hs] using splittingTrajectory_capacity_flux_of_finite_shell
    g f η hη hrange hz ho ν hK hf hgrad

end RicciFlow.VolumeDichotomy.Closing
