/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseSquare
import OriginalPrefixPairingSources

/-! # Common energy control in the two time directions -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same lower bound controls both heat evolutions on the actual domain. -/
def nativeBothSquaresContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  nativeReverseSquareContract S ∧
  (IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (B : ℝ), 0 ≤ B →
      (∀ t ∈ Icc (c - T) c, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
      ∀ V u, nativeForwardHeatPath S hT F V u →
        nativeMovingSquare (S.family.metric c) (fun t => S.family.metric (c - T + t)) hT
          (fun r hr => F.metricBound (c - T + r)
            ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩) V u B)

open private moving_square from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReverseSquare in
/-- Apply the common square law in the forward clock as well. -/
theorem native_both_squares {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) :
    nativeBothSquaresContract S := by
  refine ⟨native_reverse_square S, ?_⟩
  intro hS c T hT hreg F B hB hl V u hu
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  have ht : MapsTo (fun t => c - T + t) (Icc (0 : ℝ) T) (Icc (c - T) c) :=
    fun _ h => ⟨le_add_of_nonneg_right h.1, by linarith [h.2]⟩
  let hb := fun t (h : t ∈ Icc (0 : ℝ) T) => F.metricBound _ (ht h)
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
  let e := scalarMetricFamilyEnergy q g hb
  let G := fun t => e (pt t) (V t) (V t)
  let R := fun t => ∫ x, metricScalarAt (g (pt t)) x * u (pt t) x ^ 2 ∂μ t
  let Q := fun t => -(2 * G t + R t)
  obtain ⟨_, hy, hr, hg, _, hf⟩ := native_forward_dissipation S hS c T hT hreg F V u hu
  have hi : Integrable R (timeMeasure T) := hr.integrableOn_Icc
  have hq : Integrable Q (timeMeasure T) := ((hg.const_mul 2).add hi).neg
  refine moving_square S hS hT hreg F hB hl (fun t => c - T + t) ht V u Q hu.2.1
    hy.continuousOn hg hq (ae_of_all _ fun t => ?_) ?_
  · change -(2 * G t + R t) = -2 * G t - R t
    ring
  intro a ha b hb'
  unfold Q
  rw [intervalIntegral.integral_neg, ← neg_sub]
  exact congrArg Neg.neg (hf a ha b hb')

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_both_squares))

end DifferentialGeometry.PDE.RicciFlow
end
