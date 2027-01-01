/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitCurrent

/-! # Metric identification of localized potential currents -/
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

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Restrict a global potential current to a smooth metric
on a comparison open inside the isomorphism open. -/
def nativeDiscCurrentMetricContract (h : SmoothRiemannianMetric II M) : Prop :=
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  ∀ (V : TopologicalSpace.Opens M) (W : TopologicalSpace.Opens V)
    (B : Form E M 2) (P : M → ℝ), IsPhysicalL1Loc h P →
    let i := (Subtype.val : V → M)
    let j := (Subtype.val : W → V)
    let B' := DifferentialForm.pullback i contMDiff_subtype_val B
    ∀ (g : SmoothRiemannianMetric II W) (ψ : W → ℝ) (hs : ContMDiff II 𝓘(ℝ) ∞ ψ),
      (∀ x : W, P (i (j x)) = ψ x) →
      canonicalFundamentalForm g =
        DifferentialForm.pullback j contMDiff_subtype_val B' + manifoldDdc J ψ hs →
      ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)
        (η : Form E M m) (K : Set M), IsCompact K → K ⊆ V → i ⁻¹' K ⊆ W →
        VanishesOff η K →
        let η' := DifferentialForm.pullback i contMDiff_subtype_val η
        currentValue jPullbackSmooth b hm B P η =
          topIntegral b (castForm (show 2 + m = n * 2 by omega)
            (DifferentialForm.wedge (canonicalFundamentalForm g)
              (DifferentialForm.pullback j contMDiff_subtype_val η')))

/-- Restrict first to the isomorphism locus, transporting local
integrability with its induced measure. Only the second
restriction uses smoothness of the potential. -/
theorem native_disc_current_metric (h : SmoothRiemannianMetric II M) :
    nativeDiscCurrentMetricContract h := by
  unfold nativeDiscCurrentMetricContract
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  intro V W B P hp i j B' g ψ hs he hid n m b hm η K hK hV hW hη η'
  have hK' : IsCompact (i ⁻¹' K) :=
    (_root_.Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (fun x hx => ⟨⟨x, hV hx⟩, rfl⟩)).2 hK
  let f : C^∞⟮II, W; ℝ⟯ := ⟨ψ, hs⟩
  rw [currentValue_restrictOpen h V jPullbackSmooth b hm B hp jPullbackSmooth η hK hV hη]
  rw [currentValue_eq_smooth_restrictOpen (h.restrictOpen V) W jPullbackSmooth b hm B'
    (isPhysicalL1Loc_restrictOpen h V hp) f (Eventually.of_forall he) η'
    hK' hW (vanishesOff_pullback_subtypeVal V hη), hid]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
