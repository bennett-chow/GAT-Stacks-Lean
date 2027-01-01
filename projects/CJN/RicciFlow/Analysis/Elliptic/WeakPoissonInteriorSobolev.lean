/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactWeakPoissonChart
import DifferentialGeometry.Analysis.Elliptic.Coefficients.Extension
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.HigherOrder
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local

/-!
# Interior Sobolev gain for the actual weak Riemannian Poisson equation

An actual finite-energy weak gradient and Poisson pairing give two additional
local Sobolev derivatives whenever the forcing has the stated chart regularity.
The coordinate coefficients come from the given metric.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem HasWeakRiemannianGradLp.memWkp_chart_poisson
    [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {u F : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    (hweak : ∀ f : compactlySupportedSmoothFunctions I M,
      (∫ x, g.inner x (G x) (gradFun g f.val x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g)
    (a : M) {Ω W : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    (hW : IsOpen W) (hWΩ : closure W ⊆ Ω) (k : ℕ)
    (hFk : MemWkp k 2 (Chart.chartPushedRaw I a F) Ω) :
    MemWkp (k + 2) 2 (Chart.chartPushedRaw I a u) W := by
  let huΩ := hG.chartPushedRawWitness hu hGn a hΩ hΩc hΩT
  have hdiv := hG.hasWeakDiv_chart_poisson hGn hF (D := univ)
    (fun φ _ => hweak φ) a (subset_closure.trans hΩT) (fun _ _ => mem_univ _)
  let ρF : V → ℝ := fun y => densityOnEuclid g a y * Chart.chartPushedRaw I a F y
  have hf : MemWkp k 2 ρF Ω :=
    MemWkp.mul_contDiffOn (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ
      (Chart.chartTargetEuclid_isOpen a) hΩc hΩT (densityOnEuclid_contDiffOn g a) hFk
  let A₀ : V → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y i j => weightedInvGramOnEuclid g a i j y
  obtain ⟨B, hB, hBp, _⟩ := exists_smoothEllipticBilinearForm_extension
    (Chart.chartTargetEuclid_isOpen a) hΩc hΩT A₀
    (fun i j => weightedInvGramOnEuclid_contDiffOn g a i j)
    (fun y hy => weightedInvGramOnEuclid_posDef g a hy)
  obtain ⟨A, hA⟩ := ellipticCoeff_of_continuous_posDef_on_compact
    hΩ.measurableSet subset_closure hΩc B.a
    (fun i j => (B.smooth_a i j).continuous.measurable)
    (fun i j => (B.smooth_a i j).continuous.continuousOn) (fun y _ => hBp y)
  have hdivA : HasWeakDiv (fun y => -ρF y)
      (fun y => matMulE (A.a y) (huΩ.weakGrad y)) Ω := by
    apply hdiv.congr_ae EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    rw [congrFun hA y, hB y (subset_closure hy)]
    rfl
  have hweakA := (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hΩ huΩ hf.memLp).mpr hdivA
  have hWc := hΩc.of_isClosed_subset isClosed_closure (hWΩ.trans subset_closure)
  exact memWkp_add_two_of_bilinFormOfCoeff_eq_integral k hΩ hW hWc hWΩ huΩ hf hweakA B
    one_ne_zero (fun y _ i j => by rw [congrFun hA y, one_mul])
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
