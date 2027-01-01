import IndexTheory.Index.SelfDualH3Density4
import IndexTheory.Index.ActualSuppliedImaginarySelfDualConsumer4
import Mathlib.Tactic.Linter

/-! Actual consumer for the original target data, combining items E and F of T3.

Take the SAME supplied fundamental class `u` of a negative definite form, the checked
supplied-u orientation, and any metric and spin-c datum whose selected spin frames are
positive for that orientation. Then every element of the literal completed H3 target
(`SelfDualH3Density4.literalTarget`, i.e. `allChartRange … imaginarySelfDual`) is a limit, in the original H3 completion, of embedded
images of the original physical d-plus of smooth original Coulomb covectors (`delta0 β = 0`).

Item E (`SelfDualH3Density4`) supplies the density of smooth imaginary self-dual sections.
Item F (`ActualSuppliedImaginarySelfDualConsumer4`) writes each of them as such a d-plus.
No bounded inverse, closed range or completed-operator identity is claimed. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.ActualSuppliedTargetDensityConsumer4
open Bundle Set DifferentialGeometry DifferentialGeometry.Topology
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexCotangent MetricComplexTwoForm4 MetricTwoFormRange4
open SmoothDPlus4 SmoothRealCodifferential4 HermitianSectionH3ClosedRange
open IndexTheory.Donaldson IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold I₄ ∞ M]
  [CompactSpace M] [T2Space M] [SimplyConnectedSpace M]
theorem actual_supplied_u_target_density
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
        ∀ {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
          (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt R4 (a j)).source)
          (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))),
          SelfDualH3Density4.literalTarget C g ρ a b ha hb ⊆
            closure ((SelfDualH3Density4.embC C g ρ a b ha hb) ''
              {s | ∃ β : SmoothRealOneForm (I := I₄) (M := M),
                And (dPlus C g q hm hq β = s) (delta0 Q β = 0)}) := by
  -- `obtain` splitting the conjunction here is pathologically slow; use projections instead.
  have hF :=
    ActualSuppliedImaginarySelfDualConsumer4.actual_supplied_u_imaginarySelfDual_surjective u hu hneg
  refine ⟨hF.choose, hF.choose_spec.1, fun g _ C q hm hq _ Q hp _ _ ρ a b ha hb => ?_⟩
  refine (SelfDualH3Density4.literalTarget_subset_closure C g ρ a b ha hb).trans
    (closure_mono (image_mono fun s hs => ?_))
  exact hF.choose_spec.2 g C q hm hq Q hp s hs

end IndexTheory.Index.ActualSuppliedTargetDensityConsumer4
#lint- only unusedArguments simpNF checkType synTaut
