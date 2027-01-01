/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundAny
import RicciFlow.VolumeDichotomy.SignedTopFieldCoercivity
import RicciFlow.VolumeDichotomy.SignedRotationRadial

/-! # A fixed spectral gap bounds the actual top-field derivative -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- First covariant derivatives depend only on the genuine principal germ.
Thus the bound applies to the same arbitrary smooth representative used inside
a compact integral, rather than requiring a new field choice. -/
theorem principal_representative_derivative_and_projection_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3) {δ C N : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → δ ≤ μ k - μ j)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (hcoeff : ∀ V : TangentSpace I x, g.inner x V V = 1 → ∀ i j : Fin 3,
      |mvfderiv I (fun y => horizontalHodgeSectionalMatrix g G.horizontal y i j) x V| ≤ C)
    (hnormal : ∀ V : TangentSpace I x, g.inner x V V = 1 →
      tangentMetricNorm g x (metricCov g (fun y => G.normal y) x V) ≤ N)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (hu0 : ∀ j, u j x = if j = k then 1 else 0)
    (hue : ∀ᶠ y in 𝓝 x,
      g.inner y (topCoefficientsField G.horizontal u y)
        (topCoefficientsField G.horizontal u y) = 1 ∧
      g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
      horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
        Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
          topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
            (fun j => u j y))
    (ν n : SmoothTangentField (I := I) (M := M))
    (hνrep : (fun y => ν y) =ᶠ[𝓝 x] fun y => G.normal y)
    (hnrep : (fun y => n y) =ᶠ[𝓝 x] fun y => topCoefficientsField G.horizontal u y) :
    (∀ V : TangentSpace I x, g.inner x V V = 1 →
      tangentMetricNorm g x (metricCov g (fun y => n y) x V) ≤ 2*C/δ+N) ∧
    Real.sqrt (normSq0S g x 3 (metricNabla0S g
      (bianchiLowerPlaneTensor g ν n) x)) ≤ 16*(2*C/δ+2*N) := by
  have hbase := horizontal_unit_top_field_derivative_bound g f hdim x b G μ k hδ hC hN
    hdiag hgap hdom hcoeff hnormal u hu0 hue
  have hdν := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ν.mdifferentiableAt G.normal.mdifferentiableAt univ_mem hνrep
  have hdn := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    n.mdifferentiableAt (topCoefficientsField G.horizontal u).mdifferentiableAt univ_mem hnrep
  have hD (V : TangentSpace I x) (hV : g.inner x V V = 1) :
      tangentMetricNorm g x (metricCov g (fun y => n y) x V) ≤ 2*C/δ+N := by
    rw [congrArg (fun L => L V) hdn]
    exact hbase.1 V hV
  refine ⟨hD,?_⟩
  have hνunit : g.inner x (ν x) (ν x) = 1 := by
    have he : ν x = G.normal x := hνrep.self_of_nhds
    rw [he]
    exact G.orthonormal_germ.self_of_nhds.1
  have hnunit : g.inner x (n x) (n x) = 1 := by
    have he : n x = topCoefficientsField G.horizontal u x := hnrep.self_of_nhds
    rw [he]
    exact hue.self_of_nhds.1
  have hνD (V : TangentSpace I x) (hV : g.inner x V V = 1) :
      tangentMetricNorm g x (metricCov g (fun y => ν y) x V) ≤ N := by
    rw [congrArg (fun L => L V) hdν]
    exact hnormal V hV
  have hP := lower_plane_covariant_norm_bound g hdim ν n x hνunit hnunit
    hN (by positivity) hνD hD
  nlinarith only [hP]

end RicciFlow.VolumeDichotomy
