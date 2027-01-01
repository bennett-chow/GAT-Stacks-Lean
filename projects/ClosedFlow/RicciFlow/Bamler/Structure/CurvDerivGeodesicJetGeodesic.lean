/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CurvDerivGeodesicJetChildren
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

/-! # Child J1: the complete unit speed geodesic on a closed manifold

Proof of `CurvDerivGeodesicJetGeodesicStatement`. The metric `g` makes `M` an emetric space
(`EMetricSpace.ofRiemannianMetric`), complete since `M` is compact, and `riemannianEDistOf g`
is its distance by definition. Then `γ = intrinsicGeodesic g hc x v` has all the listed
properties (`intrinsicGeodesic_zero`, `_mfderiv_zero`, `_contMDiff`, `_isGeodesic`,
`_speedSq_eq` and `_riemannianEDist_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child J1** (`CurvDerivGeodesicJetGeodesicStatement`), via `intrinsicGeodesic`. -/
theorem curvDerivGeodesicJetGeodesic : CurvDerivGeodesicJetGeodesicStatement.{u} E := by
  intro M _ _ _ _ _ _ g x v hv
  let : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, E) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M => TangentSpace 𝓘(ℝ, E) p) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M).toPseudoEMetricSpace
  let : CompleteSpace M := inferInstance
  have hc : IsMetricNorm (I := 𝓘(ℝ, E)) (M := M) g :=
    fun p w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g p w
  refine ⟨intrinsicGeodesic (I := 𝓘(ℝ, E)) g hc x v,
    intrinsicGeodesic_zero (I := 𝓘(ℝ, E)) g hc x v,
    intrinsicGeodesic_mfderiv_zero (I := 𝓘(ℝ, E)) g hc x v,
    intrinsicGeodesic_contMDiff (I := 𝓘(ℝ, E)) g hc x v,
    intrinsicGeodesic_isGeodesic (I := 𝓘(ℝ, E)) g hc x v,
    fun t => (intrinsicGeodesic_speedSq_eq (I := 𝓘(ℝ, E)) g hc x v t).trans hv,
    fun t ht => ?_⟩
  have h := intrinsicGeodesic_riemannianEDist_le (I := 𝓘(ℝ, E)) g hc x v (s := 0) (t := t) ht
  rw [intrinsicGeodesic_zero, hv, Real.sqrt_one, one_mul, sub_zero] at h
  exact h

/-- **`CurvDerivGeodesicJetStatement` over the parallel-field child J2 alone** (J1 is
`curvDerivGeodesicJetGeodesic`). -/
theorem curvDerivGeodesicJet_of_parallel (hP : CurvDerivGeodesicJetParallelStatement.{u} E) :
    CurvDerivGeodesicJetStatement.{u} E :=
  curvDerivGeodesicJet_of_children curvDerivGeodesicJetGeodesic hP

end RicciFlow.Bamler.Structure
