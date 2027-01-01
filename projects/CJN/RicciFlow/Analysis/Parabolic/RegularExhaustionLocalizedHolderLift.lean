/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.LocalizedSmoothHolderLift
import RicciFlow.Analysis.Parabolic.RegularExhaustionHolderLift

/-!
# Localized finite-order Holder bounds for actual heat values

On every relatively compact chart ball, a smooth compact cutoff of the actual
positive-time heat operator defines a bounded linear map into each finite-order
Holder space, with exact pointwise evaluation.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Schauder
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (MorseModel (m + 1))))

theorem regularExhaustionHeat_localizedHolderLift (k : ℕ) (a : M) {W : Set V}
    (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWv : Convex ℝ W)
    (hWT : closure W ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
    (η : V → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
    (t : ℝ) (ht : 0 < t) :
    ∃ T : L2 →L[ℝ] ContDiffHolderSpace («V» := V) (F := ℝ) k 1,
      ∀ F : L2, ∀ z : V, T F z = η z * regularExhaustionSmoothHeat I g t ht F
        ((extChartAt I a).symm ((toEuclidean (E := MorseModel (m + 1))).symm z)) := by
  let ψ : V → M := fun z => (extChartAt I a).symm
    ((toEuclidean (E := MorseModel (m + 1))).symm z)
  obtain ⟨R, hR⟩ := regularExhaustionHeat_holderLift I g a
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen a)
    hWT Subset.rfl hW hWc hWv t ht
  let L : L2 →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun F z => regularExhaustionSmoothHeat I g t ht F (ψ z)
      map_add' := fun F G => by
        funext z
        exact congrArg (fun v : C^∞⟮I, M; ℝ⟯ => v (ψ z))
          ((regularExhaustionSmoothHeatLinear I g t ht).map_add F G)
      map_smul' := fun c F => by
        funext z
        exact congrArg (fun v : C^∞⟮I, M; ℝ⟯ => v (ψ z))
          ((regularExhaustionSmoothHeatLinear I g t ht).map_smul c F) }
  apply localized_smooth_holder_lift k L hW
  · intro F
    exact ((regularExhaustionSmoothHeat I g t ht F).contMDiff.comp_contMDiffOn
      ((Laplacian.MetricExtension.contMDiffOn_chart_symm a).mono
        (subset_closure.trans hWT))).contDiffOn
  · exact norm_nonneg R
  · intro F z hz
    change ‖regularExhaustionSmoothHeat I g t ht F (ψ z)‖ ≤ ‖R‖ * ‖F‖
    rw [← hR F ⟨z, hz⟩]
    exact (norm_boundedHolderSpace_apply_le (R F) ⟨z, hz⟩).trans (R.le_opNorm F)
  · exact hη
  · exact hηc
  · exact hηW

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
