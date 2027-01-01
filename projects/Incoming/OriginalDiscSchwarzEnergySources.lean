/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchwarzEnergy
import OriginalDiscTraceGrowthSources

/-! # Absorption on the actual Ricci flow with the exceptional exhaustion -/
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

/-- Use the original scalar lower bound to control the rate of
the physical volume. Only the finite action of the exceptional
logarithm is needed at the noncompact end. -/
def nativeDiscAbsorptionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (J₀ : Set ℝ) (a b B A C lam M₃ : ℝ),
    IsOpen J₀ → J₀ ⊆ D.regular → a < b → Icc a b ⊆ J₀ → 0 ≤ A → 0 ≤ C → 0 < lam →
    (∀ t ∈ Icc a b, ∀ x, -B ≤ S.scalar t x) →
    ∀ (L : C^∞⟮II, M; ℝ⟯), exceptionalSlabBounds S a (b - a) L →
      let g := S.family.metric
      let μ := fun t => riemannianVolumeMeasure II M (g t)
      ∀ Y : ℝ → C^∞⟮II, M; ℝ⟯,
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
          (fun p : ℝ × M => Y p.1 p.2) (J₀ ×ˢ univ) →
        (∀ t ∈ Icc a b, ∀ x, 1 ≤ Y t x ∧ Y t x ≤ A * L x) →
        (∀ t ∈ Icc a b, ∀ x, deriv (fun u => Y u x) t - ΔG (g t) (Y t) x ≤
          C - lam * Real.exp (Y t x)) →
        (∀ t ∈ Icc a b, Integrable (fun x => Y t x ^ 3) (μ t) ∧
          (∫ x, Y t x ^ 3 ∂μ t) ≤ M₃) →
        let K := max (Real.exp 1 * (b - a)) ((1 + C * (b - a)) / lam)
        ∀ t ∈ Ioc a b, ∀ x, Y t x ≤ Real.log (K / (t - a))

/-- The factor one half in the rate of volume cancels the two
in Ricci flow. The exhaustion belongs to the same moving metrics. -/
theorem native_disc_absorption {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscAbsorptionContract S := by
  intro hS J₀ a b B A C lam M₃ hJ hr hab hj hA hC hlam hsc L hL g μ Y hy hb hp hm K
  have he := native_disc_schwarz_energy S a b L hL.2.2.1
  have rate (t) (ht : t ∈ Icc a b) (x : M) :
      (1 / 2 : ℝ) * traceTimeDerivMetric (I := II) g t x ≤ B := by
    have hpde (y : M) (v w : TangentSpace II y) :
        HasDerivAt (fun s => (g s).inner y v w) (-2 * ricciTensor (g t) y v w) t := by
      simpa only [g, SolutionOn.ricciAt, SolutionFamily.ricciAt,
        metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
        metricDerivAt S hS ⟨t, hr (hj ht)⟩ y v w
    rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
    have h : -B ≤ metricScalarAt (g t) x := hsc t ht x
    linarith only [h]
  exact Analysis.Parabolic.removableEnd_exponential_absorption g J₀ hJ
    (fun p i j => hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) hr p i j)
    a b B A C lam M₃ K hab hj hA hC hlam rate L L.contMDiff hL.1 hL.2.1
    (he.trans_lt ENNReal.ofReal_lt_top) Y hy hb hp hm le_rfl

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_absorption))

end DifferentialGeometry.PDE.RicciFlow
end
