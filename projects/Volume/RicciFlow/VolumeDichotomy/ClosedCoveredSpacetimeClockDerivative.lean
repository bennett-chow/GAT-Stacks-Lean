/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeClock
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # The physical clock differential and canonical product-metric time field -/
noncomputable section
open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

/-- Fixed Euclidean chart coordinates retain physical time as their first
coordinate, including the harmless spatial dimension cast. -/
theorem coveredSpacetimeChart_fst_apply_toCovered
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p q : φ.interiorTimeDomain × φ.Carrier) :
    (φ.coveredSpacetimeChart hφ hn p (φ.toCoveredSpacetime hφ hn q)).1 = (q.1 : ℝ) := by
  rw [coveredSpacetimeChart_apply_toCovered, coveredSpacetimeCast_fst]
  rfl

/-- The differential of the literal clock on an actual product chart is
exactly its physical-time component. -/
theorem clock_derivative_toCoveredSpacetime
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.interiorTimeDomain × φ.Carrier)
    (v : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p) :
    mvfderiv (coveredSpacetimeModel n) CoveredSpacetime.clock (φ.toCoveredSpacetime hφ hn p)
      (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p v) = v.1 := by
  have := CoveredSpacetime.isManifold_of_compatible (n := n) hc
  have hcomp := mfderiv_comp p
    ((CoveredSpacetime.contMDiff_clock hc).mdifferentiableAt (by simp))
    ((φ.contMDiff_toCoveredSpacetime hc hφ hn).mdifferentiableAt (by simp))
  have heq : (CoveredSpacetime.clock ∘ φ.toCoveredSpacetime hφ hn) =
      (Subtype.val ∘ Prod.fst : φ.interiorTimeDomain × φ.Carrier → ℝ) := by
    funext q
    exact φ.clock_toCoveredSpacetime hφ hn q
  rw [heq, mfderiv_comp p
    (hasMFDerivAt_subtype_val φ.interiorTimeDomain p.1).mdifferentiableAt
    mdifferentiableAt_fst, mfderiv_subtype_val, mfderiv_fst] at hcomp
  exact (congrArg (fun L => L v) hcomp).symm

variable [IsManifold (coveredSpacetimeModel n) ∞ (CoveredSpacetime A n)]

/-- The gradient of physical time for the actual orthogonal time-product
metric is the pushforward of (1,0), derived from the metric formula. -/
theorem gradientFun_clock_eq_time_pushforward_of_product_metric
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    (p : φ.interiorTimeDomain × φ.Carrier)
    (hmetric : ∀ v w : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p,
      G.inner (φ.toCoveredSpacetime hφ hn p)
        (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
          (φ.toCoveredSpacetime hφ hn) p v)
        (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
          (φ.toCoveredSpacetime hφ hn) p w) =
      v.1 * w.1 + (φ.metric (p.1 : ℝ)).inner p.2 v.2 w.2) :
    gradientFun G CoveredSpacetime.clock (φ.toCoveredSpacetime hφ hn p) =
      mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p (1, 0) := by
  have := CoveredSpacetime.isManifold_of_compatible (n := n) hc
  have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  have hl := (φ.coveredPartialDiffeomorph hc hφ hn).isLocalDiffeomorphAt
    ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) ∞
    (show p ∈ (φ.coveredPartialDiffeomorph hc hφ hn).source from mem_univ p)
  change IsLocalDiffeomorphAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) ∞
    (φ.toCoveredSpacetime hφ hn) p at hl
  let L := hl.mfderivToContinuousLinearEquiv (by simp)
  apply gradientFun_eq_of_flat
  ext V
  obtain ⟨v, rfl⟩ := L.surjective V
  change mvfderiv (coveredSpacetimeModel n) CoveredSpacetime.clock
    (φ.toCoveredSpacetime hφ hn p)
    (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
      (φ.toCoveredSpacetime hφ hn) p v) =
    G.inner (φ.toCoveredSpacetime hφ hn p)
      (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p (1, 0))
      (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p v)
  rw [clock_derivative_toCoveredSpacetime hc φ hφ hn p v]
  have hz : (φ.metric (p.1 : ℝ)).inner p.2 (0 : TangentSpace (𝓡 φ.dim) p.2) = 0 :=
    map_zero _
  have hm := (hmetric (1, 0) v).symm
  change (1 : ℝ) * v.1 + (φ.metric (p.1 : ℝ)).inner p.2
    (0 : TangentSpace (𝓡 φ.dim) p.2) v.2 = _ at hm
  rw [hz] at hm
  change (1 : ℝ) * v.1 + 0 = _ at hm
  simpa only [one_mul, add_zero] using hm

/-- The same canonical product formula gives a unit clock gradient. -/
theorem normGradSqFun_clock_eq_one_of_product_metric
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    (p : φ.interiorTimeDomain × φ.Carrier)
    (hmetric : ∀ v w : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p,
      G.inner (φ.toCoveredSpacetime hφ hn p)
        (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
          (φ.toCoveredSpacetime hφ hn) p v)
        (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
          (φ.toCoveredSpacetime hφ hn) p w) =
      v.1 * w.1 + (φ.metric (p.1 : ℝ)).inner p.2 v.2 w.2) :
    normGradSqFun G CoveredSpacetime.clock (φ.toCoveredSpacetime hφ hn p) = 1 := by
  have hgrad : gradFun G CoveredSpacetime.clock (φ.toCoveredSpacetime hφ hn p) =
      gradientFun G CoveredSpacetime.clock (φ.toCoveredSpacetime hφ hn p) := by
    unfold gradFun gradientFun mvfderiv
    rfl
  rw [normGradSqFun_def, hgrad, gradientFun_clock_eq_time_pushforward_of_product_metric
    hc φ hφ hn G p hmetric]
  have hz : (φ.metric (p.1 : ℝ)).inner p.2 (0 : TangentSpace (𝓡 φ.dim) p.2) = 0 :=
    map_zero _
  have hm := hmetric (1, 0) (1, 0)
  change _ = (1 : ℝ) * 1 + (φ.metric (p.1 : ℝ)).inner p.2
    (0 : TangentSpace (𝓡 φ.dim) p.2) (0 : TangentSpace (𝓡 φ.dim) p.2) at hm
  rw [hz] at hm
  change _ = (1 : ℝ) * 1 + 0 at hm
  simpa only [one_mul, add_zero] using hm
end RicciFlow.Geometry.SpacetimeChart
