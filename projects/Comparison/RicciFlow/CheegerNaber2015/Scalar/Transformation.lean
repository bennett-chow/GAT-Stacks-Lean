/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ScalarTransformationTolerance
import RicciFlow.CheegerNaber2015.Scalar.DimensionOne
import RicciFlow.CheegerNaber2015.Splitting.SingularScale
import RicciFlow.CheegerNaber2015.Laplacian.AllPrefixScale

/-!
# The rank-one transformation theorem

On each admissible radius the change of coordinates is a positive scalar.
The Laplacian measures entering Definition 1.30 are constructed from the map.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Integral.Measure

universe u

/-- Cheeger–Naber, Theorem 1.32, for a scalar-valued splitting map in every
positive dimension. The tolerance is chosen before the manifold, metric, map, center and
radius. At rank one a positive multiplier is a lower triangular matrix with
positive diagonal. -/
theorem exists_scalar_transformation (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin n)
    let I := 𝓘(ℝ, E)
    letI : NeZero (Module.finrank ℝ E) := ⟨by
      simpa [E] using (show n ≠ 0 by omega)⟩
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
        [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
        RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
        ∀ (p : M) (u : Fin 1 → M → ℝ) (hu : IsComponentSplittingOnBall g u p 2 δ)
          (x : M) (hx : x ∈ riemannianBallOf g p 1) (r : ℝ),
          0 < r → r ≤ 1 / 2 → hu.singularScale hg hx ≤ r →
          ∃ a : ℝ, 0 < a ∧ IsComponentSplittingOnBall g (fun (_ : Fin 1) y => a * u 0 y) x r ε := by
  intro E I
  let : NeZero (Module.finrank ℝ E) := ⟨by simpa [E] using (show n ≠ 0 by omega)⟩
  by_cases h1 : n = 1
  · refine ⟨min ε 1, lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _, ?_⟩
    intro M _ _ _ _ _ _ _ g hg _ p u hu x hx r hr hrhalf _
    have hdim : Module.finrank ℝ E = 1 := by simpa [E] using h1
    obtain ⟨a, ha, hsplit⟩ := exists_scalar_normalization_of_harmonic_dim_one hdim g hg p
      (by norm_num : (0 : ℝ) < 2) (hu.smooth 0) (hu.harmonic 0)
      (hu.exists_grad_ne_zero (min_le_right _ _) 0)
    refine ⟨a, ha, hsplit x r ε hr hε ?_⟩
    intro y hy
    change riemannianEDistOf g p x < ENNReal.ofReal 1 at hx
    change riemannianEDistOf g x y < ENNReal.ofReal r at hy
    change riemannianEDistOf g p y < ENNReal.ofReal 2
    calc
      _ ≤ _ := riemannianEDistOf_triangle g p x y
      _ < ENNReal.ofReal 1 + ENNReal.ofReal r := ENNReal.add_lt_add hx hy
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add zero_le_one hr.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnE : 2 ≤ Module.finrank ℝ E := by simpa [E] using (show 2 ≤ n by omega)
  obtain ⟨δ, hδ, hδε, hδ₁, hall⟩ :=
    exists_pos_scalar_componentSplitting_transformation_tolerance (I := I) hnE hε
  refine ⟨δ, hδ, hδε, hδ₁, ?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic p u hu x hx r hr hrhalf hs
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hlocal : ricciBoundedBelowOn g (riemannianBallOf g p 3)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro y _ v
    apply le_trans _ (hRic y v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g y v)
    have hd : Module.finrank ℝ E = n := by simp [E]
    rw [hd]
    have h := mul_le_mul_of_nonneg_left hδ₁ (Nat.cast_nonneg (α := ℝ) (n - 1))
    linarith
  have H := hu.harmonic_near_halfBall hx
  have hc := hg.isCompact_closure_ball x (1 / 2)
  have ho : IsOpen (riemannianBallOf g x (1 / 2)) :=
    isOpen_lt (continuous_riemannianEDist g x) continuous_const
  choose σ hσ using fun j : Fin 2 => H.exists_prefixLaplacian ho hc j
  have he := harmonicMapSingularScale_eq_of_all_prefix_tests g u x δ (1 / 2) hc H
    σ (fun j => (hσ j).test)
  apply hall M g hg p hlocal u hu x hx σ (fun j => (hσ j).test) r hr hrhalf
  exact he.ge.trans hs

end DifferentialGeometry
