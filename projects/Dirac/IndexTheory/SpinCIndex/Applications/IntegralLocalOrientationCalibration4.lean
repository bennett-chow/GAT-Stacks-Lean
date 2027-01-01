import IndexTheory.SpinCIndex.Applications.IntegralSmoothRelativeSimplex
import IndexTheory.SpinCIndex.Applications.IntegralRealDeRhamPairing4
import IndexTheory.DeRham.SmoothFundamentalClassUniqueness

/-!
# Integral oriented-ball calibration implies the actual integration normalization

The calibration is an equality in ORIGINAL integral relative homology:
the restriction of the same supplied class equals the coefficient-one class
of each positively oriented chart simplex, relative to the smaller ball's
complement. This contains no real pairing, integral of forms, Chern class or
index equation. The actual relative coefficient and smooth comparisons carry
it to Ayush's local smooth fundamental class, and his theorem then gives the
periods of all closed top forms. Disconnected and empty manifolds are included.

This proves the implication from the displayed ball-simplex condition. It
does not construct a calibrated integral class or identify this condition
with the earlier point-local chart/translation normalization. Those remain
explicit tasks in O01; the definition is not a replacement for that proof.
-/

noncomputable section
open CategoryTheory TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralLocalOrientationCalibration4
open IntegralRealSmoothHomology IntegralRealRelativeHomology
open SmoothRealRelativeHomology IntegralSmoothRelativeSimplex
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

variable {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]
    [T2Space M] [CompactSpace M]

/-- The supplied integral class has coefficient +1 on every positively oriented chart-ball simplex. -/
def IntegralOrientedBallCalibration4 (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) : Prop :=
  ∀ (ψ : OrientedBallParam 3 o) (r : ℝ) (_ : 0 < r)
      (hr : r < 1 / ((3 : ℝ) + 1)),
    integralAbsoluteToRelative 4 (ψ.ballImage r)ᶜ u =
      integralSmoothRelativeClass (I := I₄) (M := M) 3 (ψ.ballImage r)ᶜ ψ.simplex
        (ψ.simplex_face_not_mem hr)

theorem isSmoothFundamentalClass_of_integralOrientedBallCalibration4
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M)
    (hcal : IntegralOrientedBallCalibration4 o u) :
    IsSmoothFundamentalClass o (integralRealSmoothHomology I₄ 4 u) := by
  obtain ⟨z, hz⟩ := smoothCycleClass_surjective 4 (integralRealSmoothHomology I₄ 4 u)
  refine ⟨z, hz, ?_⟩
  intro ψ r hr0 hr
  have hr1 : r ≤ 1 := by norm_num at hr; linarith
  let U : Opens M := ⟨(ψ.ballImage r)ᶜ, (ψ.isCompact_ballImage hr1).isClosed.isOpen_compl⟩
  apply (localSmoothToRealHomology_bijective I₄ U 4).injective
  erw [localSmoothToRealHomology_absolute I₄ U 4 z]
  rw [hz, integralRealSmoothHomology_recovery I₄ 4 u,
    ← coefficientRelativeHomology_absolute 4 (U : Set M) u]
  erw [hcal ψ r hr0 hr]
  exact coefficientRelativeHomology_integralSmoothRelativeClass
    (I := I₄) (M := M) 3 U ψ.simplex (ψ.simplex_face_not_mem hr)

theorem isDeRhamFundamentalClass_of_integralOrientedBallCalibration4
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) (hcal : IntegralOrientedBallCalibration4 o u) :
    IsDeRhamFundamentalClass g o (integralRealSmoothHomology I₄ 4 u) :=
  (isSmoothFundamentalClass_iff_isDeRhamFundamentalClass g o _).mp
    (isSmoothFundamentalClass_of_integralOrientedBallCalibration4 o u hcal)

end IndexTheory.SpinCIndex.IntegralLocalOrientationCalibration4
