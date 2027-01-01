/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactWeakPoissonChart
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalWeakEllipticRegularity
import DifferentialGeometry.Analysis.Integration.Lp.Compact

/-! Interior smooth representatives for the same intrinsic weak Poisson solution. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DeGiorgi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The given global finite-energy weak Poisson solution has a smooth
representative on every relatively compact coordinate domain. -/
theorem HasWeakRiemannianGradLp.exists_smooth_chart_poisson
    [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {u F : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    {D : Set M} (hFs : ContMDiffOn I 𝓘(ℝ) ∞ F D)
    (hweak : ∀ f : compactlySupportedSmoothFunctions I M,
      tsupport (f.val : M → ℝ) ⊆ D →
      (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g)
    (a : M) {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    (hΩD : ∀ y ∈ Ω, (extChartAt I a).symm ((toEuclidean (E := E)).symm y) ∈ D) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v Ω ∧ Chart.chartPushedRaw I a u =ᵐ[volume.restrict Ω] v ∧
      HasWeakDiv (fun y => -(densityOnEuclid g a y * Chart.chartPushedRaw I a F y))
        (fun y => matMulE (fun i j => weightedInvGramOnEuclid g a i j y)
          (smoothGradField v y)) Ω ∧
      ∀ y ∈ Ω, (∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
        (fun z => (matMulE (fun j k => weightedInvGramOnEuclid g a j k z)
          (smoothGradField v z)) i) y (EuclideanSpace.single i 1)) =
            -(densityOnEuclid g a y * Chart.chartPushedRaw I a F y) := by
  have hΩs := subset_closure.trans hΩT
  let huΩ := hG.chartPushedRawWitness hu hGn a hΩ hΩc hΩT
  have hdiv := hG.hasWeakDiv_chart_poisson hGn hF hweak a hΩs hΩD
  let f : V → ℝ := fun y => densityOnEuclid g a y * Chart.chartPushedRaw I a F y
  have hρ : MemLp (densityOnEuclid g a) ∞ (volume.restrict Ω) :=
    (((densityOnEuclid_contDiffOn g a).continuousOn.mono hΩT).memLp_restrict_compact
      hΩc ∞).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hf : MemLp f 2 (volume.restrict Ω) := hρ.fun_mul
    (memLp_chartPushedRaw_of_local_compact g a hΩ.measurableSet hΩc hΩT hF)
  have hFc : ContDiffOn ℝ ∞ (Chart.chartPushedRaw I a F) Ω := by
    have hh : ContDiffOn ℝ ∞
        (fun y : V => F ((extChartAt I a).symm ((toEuclidean (E := E)).symm y))) Ω :=
      (hFs.comp ((Laplacian.MetricExtension.contMDiffOn_chart_symm a).mono hΩs) hΩD).contDiffOn
    apply hh.congr
    intro y hy
    exact Chart.chartPushedRaw_apply_of_mem a F (hΩs hy)
  have hfs : ContDiffOn ℝ ∞ f Ω := ((densityOnEuclid_contDiffOn g a).mono hΩs).mul hFc
  exact exists_smooth_representative_local_coeff hΩ hΩc
    (Chart.chartTargetEuclid_isOpen a) hΩT (fun y i j => weightedInvGramOnEuclid g a i j y)
    (fun i j => weightedInvGramOnEuclid_contDiffOn g a i j)
    (fun y hy => weightedInvGramOnEuclid_posDef g a hy) huΩ hf hfs hdiv
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
