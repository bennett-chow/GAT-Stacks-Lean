import IndexTheory.SpinCIndex.Applications.IntegralParamOrientation
import IndexTheory.SpinCIndex.Applications.IntegralPointSimplexCalibration4
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass

/-!
# Existence of the original integrally calibrated four-dimensional class

The class is assembled from the coherent original integral local classes
represented by positive model simplices. Compact relative-homology assembly
constructs a unique absolute class satisfying every ball calibration.
There is no integration-defined replacement, real lifting choice, global
connectedness or simple-connectivity assumption. This result does not yet
prove integral primitivity of the model simplex, the earlier tangent-chart
normalization, or the separate local-generator IsFundamentalClass4 predicate.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralOrientedClassExistence4
open IntegralParamOrientation IntegralPointSimplexCalibration4 IntegralLocalOrientationCalibration4
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]

theorem integralOrientedBallCalibration4_iff_localClass
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M) :
    IntegralOrientedBallCalibration4 o u ↔
      ∀ x : M, integralAbsoluteToRelative 4 ({x}ᶜ : Set M) u = orientedModelLocalClass o x := by
  constructor
  · intro hcal x
    obtain ⟨ψ, hψ⟩ := exists_orientedBallParam o x
    have hx : x ∈ ψ.ballImage (1 / 8) :=
      ⟨0, Metric.mem_closedBall_self (by norm_num), hψ⟩
    exact (integralOrientedPointSimplexCalibration4_of_ball o u hcal ψ (1 / 8)
      (by norm_num) (by norm_num) x hx).trans
        (orientedModelLocalClass_eq_of_mem_ball o ψ (by norm_num) hx).symm
  · intro hlocal
    apply integralOrientedBallCalibration4_of_pointSimplex o u
    intro ψ r hr0 hr x hx
    exact (hlocal x).trans (orientedModelLocalClass_eq_of_mem_ball o ψ hr hx)

theorem exists_unique_integralOrientedBallCalibration4 [CompactSpace M]
    (o : ManifoldOrientation I₄ M 4) :
    ∃! u : integralSingularHomology 4 M, IntegralOrientedBallCalibration4 o u := by
  obtain ⟨u, hu, huniq⟩ := exists_unique_absolute_class_of_locally_realized_family
    (E := EuclideanSpace ℝ (Fin 4)) 4 (by simp) (orientedModelLocalClass o)
      (orientedModelLocalClass_locally_realized o)
  refine ⟨u, (integralOrientedBallCalibration4_iff_localClass o u).mpr hu, ?_⟩
  intro v hv
  exact huniq v ((integralOrientedBallCalibration4_iff_localClass o v).mp hv)

end IndexTheory.SpinCIndex.IntegralOrientedClassExistence4
