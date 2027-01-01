/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ExpandingSquareCutoffs
import RicciFlow.Geometry.Operator.Hessian.Euclidean
import RicciFlow.Geometry.Operator.Laplacian.Product
import RicciFlow.Geometry.Operator.ProductSlices
import RicciFlow.Geometry.Operator.Gradient.EuclideanNorm

/-! # Intrinsic cutoffs on a Euclidean–compact product -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- One smooth compact exhaustion controls the intrinsic gradient square and
Laplacian uniformly for every metric on the compact factor. Thus the same
cutoffs and constants apply to any time-dependent metric on that factor. -/
theorem exists_euclidean_compact_product_cutoffs :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ χ : ℕ → V × N → ℝ,
      (∀ n, ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n)) ∧
      (∀ n x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ (h : SmoothRiemannianMetric J N) n x,
        normGradSqFun ((euclideanMetric (E := V)).prod h) (χ n) x ≤
          C / ((n : ℝ) + 1) ^ 2 * χ n x) ∧
      (∀ (h : SmoothRiemannianMetric J N) n x,
        |laplacian (LeviCivita ((euclideanMetric (E := V)).prod h))
          ((euclideanMetric (E := V)).prod h) (χ n) x| ≤ D / ((n : ℝ) + 1) ^ 2) ∧
      (∀ S : Set (V × N), IsCompact S → ∀ᶠ n in atTop,
        ∀ x ∈ S, χ n =ᶠ[𝓝 x] (fun _ => 1)) := by
  obtain ⟨C, D, hC, hD, η, hs, hr, hd, hdd, he⟩ :=
    RicciFlow.Analysis.Calculus.exists_expanding_square_cutoffs (E := V)
  let χ (n : ℕ) (x : V × N) := η n x.1
  have hχ (n : ℕ) : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (χ n) :=
    (hs n).1.contMDiff.comp contMDiff_fst
  refine ⟨C, (Module.finrank ℝ V : ℝ) * D, hC, by positivity, χ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hχ n, HasCompactSupport.intro ((hs n).2.isCompact.prod isCompact_univ) ?_⟩
    intro x hx
    change η n x.1 = 0
    exact image_eq_zero_of_notMem_tsupport (fun hy => hx ⟨hy, mem_univ x.2⟩)
  · exact fun n x => hr n x.1
  · intro h n x
    rw [normGradSqFun_product_slices _ _ ((hχ n).mdifferentiable (by simp) x)]
    change normGradSqFun (euclideanMetric (E := V)) (η n) x.1 +
      normGradSqFun h (fun _ => η n x.1) x.2 ≤ _
    rw [normGradSqFun_euclidean_eq_fderiv_sq, normGradSqFun_def,
      DifferentialGeometry.Geometry.Operator.gradFun_const]
    simpa only [map_zero, add_zero] using hd n x.1
  · intro h n x
    rw [laplacian_product_slices _ _ (hχ n) x]
    change |laplacian (LeviCivita (euclideanMetric (E := V)))
      (euclideanMetric (E := V)) (η n) x.1 +
      laplacian (LeviCivita h) h (fun _ => η n x.1) x.2| ≤ _
    rw [laplacian_const, add_zero]
    calc
      _ ≤ (Module.finrank ℝ V : ℝ) * ‖iteratedFDeriv ℝ 2 (η n) x.1‖ :=
        abs_laplacian_euclidean_le_dim_mul_iteratedFDeriv_two (hs n).1 x.1
      _ ≤ (Module.finrank ℝ V : ℝ) * (D / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (hdd n x.1) (Nat.cast_nonneg _)
      _ = _ := by ring
  · intro S hS
    filter_upwards [he (Prod.fst '' S) (hS.image continuous_fst)] with n hn
    intro x hx
    exact (hn x.1 ⟨x, hx, rfl⟩).comp_tendsto continuous_fst.continuousAt
end RicciFlow.Geometry.Operator
