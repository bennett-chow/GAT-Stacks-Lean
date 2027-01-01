/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactChartAe
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Integrability
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence

/-! Actual weak-gradient components of locally smooth representatives. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual intrinsic weak-gradient covector components equal the classical
coordinate derivatives of a locally smooth representative. The given function
and representative are identified almost everywhere, rather than by a new PDE
solution assumption. -/
theorem HasWeakRiemannianGradLp.chart_gradient_ae_eq_classical
    {g : SmoothRiemannianMetric I M} {u f : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (huf : u =ᵐ[riemannianVolumeMeasure I M g] f)
    (a : M) {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    (hf : ContDiffOn ℝ 1 (Chart.chartPushedRaw I a f) Ω)
    (i : Fin (Module.finrank ℝ E)) :
    (Chart.chartPushedRaw I a (fun x => g.inner x (G x) (chartBasisVecFiber a i x)))
      =ᵐ[volume.restrict Ω]
        (fun y => fderiv ℝ (Chart.chartPushedRaw I a f) y (EuclideanSpace.single i 1)) := by
  have ha := ae_chartInverse_of_ae g a hΩ.measurableSet hΩc hΩT huf
  have hraw : Chart.chartPushedRaw I a u =ᵐ[volume.restrict Ω] Chart.chartPushedRaw I a f := by
    filter_upwards [ha, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
    rw [Chart.chartPushedRaw_apply_of_mem a u (hΩT (subset_closure hyΩ)),
      Chart.chartPushedRaw_apply_of_mem a f (hΩT (subset_closure hyΩ))]
    exact hy
  let w := (hG.chartPushedRawWitness hu hGn a hΩ hΩc hΩT).congr hraw
  have he := w.weakGrad_ae_eq_smoothGradField (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hf
  filter_upwards [he] with y hy
  exact congrArg (fun z : V => z i) hy
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
