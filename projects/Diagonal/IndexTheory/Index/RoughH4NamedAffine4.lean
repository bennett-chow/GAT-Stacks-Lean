import IndexTheory.Index.RoughH4CoreParameter4
import IndexTheory.Index.RoughH4PositiveFacade4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4CoreParameterConsumer
private theorem trans_from_right {X : Type*} {x y z : X}
    (hyz : y = z) (hxy : x = y) : x = z := hxy.trans hyz
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real Spin4
open scoped Manifold ContDiff Topology
/-- Arbitrary original real-H4 coefficients act in the exact affine formula and
satisfy the global operator-norm Lipschitz estimate for the actual core Dirac. -/
abbrev positive_named_affine_estimate
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
    (β : realH4Subspace Q ρ a b ha hb) :=
  let h := RoughH4CoreParameter4.positive_affine_parameter Q ρ a b ha hb q hm hq η c d hc hd
  let hf := h.choose_spec.1 β
  let he := RoughH4CompletedOperator4.positiveH4Dirac_eq_chosen_core
    Q ρ a b ha hb q hm hq η c d hc hd β
  And.intro (trans_from_right hf he) h.choose_spec.2
end IndexTheory.Index.RoughH4CoreParameterConsumer
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.RoughH4CoreParameterConsumer.positive_named_affine_estimate
#print axioms IndexTheory.Index.RoughH4CoreParameterConsumer.positive_named_affine_estimate
#lint- only unusedArguments simpNF synTaut
