import IndexTheory.Index.SmoothImaginarySelfDualSurjection4
import IndexTheory.Index.SuppliedNegativeHodge4
import Mathlib.Tactic.Linter

/-! Actual consumer for the original target data. For the SAME supplied fundamental
class `u` of a negative definite form, the checked supplied-u orientation provides the
de Rham calibration; then, for every metric and every spin-c datum whose selected spin
frames are positive for that orientation, every smooth imaginary self-dual coefficient
section is the original physical d-plus of a smooth original Coulomb covector. The
positive-frame premise stays explicit; no completed-space statement is made. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualSuppliedImaginarySelfDualConsumer4
open Bundle DifferentialGeometry DifferentialGeometry.Topology
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexCotangent MetricComplexTwoForm4 MetricTwoFormRange4
open SmoothDPlus4 SmoothRealCodifferential4 SmoothImaginarySelfDualSurjection4
open IndexTheory.Donaldson IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold I₄ ∞ M]
  [CompactSpace M] [T2Space M] [SimplyConnectedSpace M]

theorem actual_supplied_u_imaginarySelfDual_surjective
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hneg : PositiveDefinite (-intersectionForm u)) :
    ∃ o : ManifoldOrientation I₄ M 4, IntegralTangentChartCalibration4 o u ∧
      ∀ (g : SmoothRiemannianMetric I₄ M) {ι : Type*} (C : SpinCCocycle4 I₄ M ι)
        (q : ι → ∀ x : M, MetricTangentCoframe g x)
        (hm : MatchesMetricCoframes (C := C) g q)
        (hq : ∀ i, ∀ v : R4, ContMDiffOn I₄ (I₄).tangent ∞
          (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
          (C.baseSet i))
        {κ : Type*} (Q : MetricCoframeCover g κ),
        (∀ x, (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          g (q (C.indexAt x) x)).orientation = o.orientation x) →
        ∀ s : ContMDiffSection I₄ C6 ∞ (complexCore C).Fiber,
          (∀ x, (s x : C6) ∈ imaginarySelfDual) →
          ∃ β : SmoothRealOneForm (I := I₄) (M := M),
            And (dPlus C g q hm hq β = s) (delta0 Q β = 0) := by
  obtain ⟨o, hc, hg, -, -⟩ := SuppliedNegativeHodge4.exists_negative_analytic_orientation u hu hneg
  exact ⟨o, hc, fun g _ C q hm hq _ Q hp s hs =>
    smooth_imaginarySelfDual_surjective C g q hm hq Q o hp u hu hneg (hg g) s hs⟩

end IndexTheory.Index.ActualSuppliedImaginarySelfDualConsumer4
#lint- only unusedArguments simpNF checkType synTaut
