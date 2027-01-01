/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeClockDerivative
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeSuspension

/-! # Smooth physical-time characteristics for the canonical covered metric -/
noncomputable section
open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.CoveredSpacetime
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}
  [IsManifold (coveredSpacetimeModel n) ∞ (CoveredSpacetime A n)]

/-- The actual orthogonal q=1 time-product form in every specified chart.
The spatial metric is the original time-dependent metric of that chart. -/
def HasTimeProductMetric
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n)) : Prop :=
  ∀ (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    (p : φ.interiorTimeDomain × φ.Carrier)
    (v w : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p),
    G.inner (φ.toCoveredSpacetime hφ hn p)
      (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p v)
      (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p w) =
    v.1 * w.1 + (φ.metric (p.1 : ℝ)).inner p.2 v.2 w.2

/-- The canonical time-product metric has a unit physical clock gradient. -/
theorem normGradSqFun_clock_eq_one
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    (hG : HasTimeProductMetric G) (z : CoveredSpacetime A n) :
    normGradSqFun G clock z = 1 := by
  obtain ⟨φ, hφ, hn, p, rfl⟩ := z.exists_eq_toCoveredSpacetime
  exact φ.normGradSqFun_clock_eq_one_of_product_metric hc hφ hn G p (hG φ hφ hn p)

/-- The smooth characteristic subtracts only the spatial part of the gradient. -/
def characteristic
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    (F : CoveredSpacetime A n → ℝ) (z : CoveredSpacetime A n) :
    TangentSpace (coveredSpacetimeModel n) z :=
  clockGradientSuspension G clock F z

/-- A smooth potential gives a genuine global smooth section on this covered
open locus, regardless of whether that locus is complete. -/
theorem contMDiff_characteristic
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    {F : CoveredSpacetime A n → ℝ} (hF : ContMDiff (coveredSpacetimeModel n) (𝓘(ℝ)) ∞ F) :
    ContMDiff (coveredSpacetimeModel n)
      ((coveredSpacetimeModel n).prod 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))) ∞
      (fun z => (⟨z, characteristic G F z⟩ : TangentBundle (coveredSpacetimeModel n)
        (CoveredSpacetime A n))) :=
  contMDiff_clockGradientSuspension G (contMDiff_clock hc) hF

/-- Physical time advances with velocity one along the actual smooth
characteristic; no time independence of the potential is required. -/
theorem characteristic_clock_derivative
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    (hG : HasTimeProductMetric G) (F : CoveredSpacetime A n → ℝ)
    (z : CoveredSpacetime A n) :
    mvfderiv (coveredSpacetimeModel n) clock z (characteristic G F z) = 1 :=
  clockGradientSuspension_clock_derivative G clock F z (normGradSqFun_clock_eq_one hc G hG z)
end RicciFlow.Geometry.CoveredSpacetime
