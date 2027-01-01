/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Metric.Distance.Topology
/-!
# Unit interval minimizing curves

Compactness supplies completeness. Dimension zero and coincident endpoints
are included; the speed squared is the actual Riemannian distance squared.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped ENNReal Manifold NNReal Topology ContDiff
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A compact connected manifold admits a unit-interval path with constant speed
exactly its Riemannian distance. The zero-dimensional case is included. -/
theorem exists_unit_interval_minimizing_curve (g : SmoothRiemannianMetric I M) (x y : M) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ r : ℝ, g.inner (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) = (riemannianEDistOf g x y).toReal ^ 2 := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    refine ⟨fun _ => x,contMDiff_const,rfl,Subsingleton.elim _ _,?_⟩
    intro r
    rw [Subsingleton.elim y x]
    rw [riemannianEDistOf_self]
    simp only [mfderiv_const,ENNReal.toReal_zero,zero_pow (by norm_num : 2 ≠ 0)]
    change g.inner x (0 : TangentSpace I x) 0 = 0
    simp only [map_zero]
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    let : CompleteSpace M := (RiemannianMetricComplete.of_compact g).complete
    have hEnorm : IsMetricNorm (I := I) (M := M) g := by
      intro z v
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g z v
    have hfin : riemannianEDist I x y ≠ (∞ : ENNReal) := riemannianEDist_ne_top (I := I) x y
    obtain ⟨v,hvend,hvnorm⟩ := minExp_of_ne_top (I := I) g hEnorm x y hfin
    refine ⟨intrinsicGeodesic g hEnorm x v,
      contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn g hEnorm x v),
      intrinsicGeodesic_zero g hEnorm x v,hvend,?_⟩
    intro r
    calc
      _ = g.inner x v v := intrinsicGeodesic_speedSq_eq g hEnorm x v r
      _ = _ := by
        have hh := Real.sq_sqrt (metric_inner_self_nonneg g x v)
        rw [hvnorm] at hh
        exact hh.symm
end DifferentialGeometry.Geometry.Riemannian
