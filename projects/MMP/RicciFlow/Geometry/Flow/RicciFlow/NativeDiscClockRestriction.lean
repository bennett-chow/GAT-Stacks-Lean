/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenReference
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockAmbient

/-! # Restriction of the affine potential comparison -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩

/-- Restrict the reference, physical metric and the very same
bounded potential to an arbitrary open of the flow carrier. -/
def nativeDiscClockRestrictionContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h → IsFiniteMeasure (riemannianVolumeMeasure II M h) →
    ∀ W : TopologicalSpace.Opens M,
      let G := h.restrictOpen W
      letI : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
      CanonicalKahlerPotential.IsKahler G ∧ IsFiniteMeasure (riemannianVolumeMeasure II W G) ∧
      ∀ (g : SmoothRiemannianMetric II M) (u : C^∞⟮II, M; ℝ⟯) (H : ℝ) (A : Form E M 2),
        IsSemipositive11 (H • canonicalFundamentalForm h - A) →
        canonicalFundamentalForm g = A + manifoldDdc J u u.contMDiff →
        let v : C^∞⟮II, W; ℝ⟯ := ⟨u ∘ (Subtype.val : W → M), u.contMDiff.comp contMDiff_subtype_val⟩
        IsSemipositive11 (H • canonicalFundamentalForm G + manifoldDdc J v v.contMDiff -
          canonicalFundamentalForm (g.restrictOpen W))

open DifferentialGeometry.DifferentialForm
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
open private open_reference_pull from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenReference

private lemma finite_reference_restriction (h : SmoothRiemannianMetric II M)
    (hv : IsFiniteMeasure (riemannianVolumeMeasure II M h))
    (W : TopologicalSpace.Opens M) [SigmaCompactSpace W] :
    IsFiniteMeasure (riemannianVolumeMeasure II W (h.restrictOpen W)) := by
  have hm : Measurable (Subtype.val : W → M) := continuous_subtype_val.measurable
  let μ := riemannianVolumeMeasure II W (h.restrictOpen W)
  have hf : IsFiniteMeasure (Measure.map (Subtype.val : W → M) μ) := by
    dsimp only [μ]
    rw [map_riemannianVolumeMeasure_restrictOpen h W]
    infer_instance
  constructor
  change μ univ < ⊤
  have hu := hf.measure_univ_lt_top
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at hu
  exact hu

/-- The pullback formula for the complex Hessian uses the
actual inclusion. The two occurrences cancel on the smaller open. -/
theorem native_disc_clock_restriction (h : SmoothRiemannianMetric II M) :
    nativeDiscClockRestrictionContract h := by
  intro hh hv W G
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  refine ⟨kahler_open h hh W, finite_reference_restriction h hv W, ?_⟩
  intro g u H A hb he v
  have hp := open_reference_pull (j := (Subtype.val : W → M)) contMDiff_subtype_val
    (canonicalFundamentalForm h) A H hb
  have hu : canonicalFundamentalForm (g.restrictOpen W) =
      pullback (Subtype.val : W → M) contMDiff_subtype_val A + manifoldDdc J v v.contMDiff := by
    rw [← HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen, he, pullback_add,
      LocalPotentialEnergyConvergence.manifoldDdc_pullback_subtypeVal]
    rfl
  dsimp only [G]
  rw [hu, add_sub_add_right_eq_sub, ← HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen]
  exact hp

end DifferentialGeometry.PDE.RicciFlow
end
