/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalPstarCoordinateBox
import RicciFlow.MeasureTheory.Measure.TriangularImageBound
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Own-scale coordinate control from the actual original row

The transformed test is used only on its genuine backward band. Both
faces of the larger P-star ball are controlled by heat reproduction of
the original coordinates on their original band. The original entropy,
staticity and potential cutoff supply the microscopic entropy and scalar
bounds; no pointwise image or kernel domination is a supplier premise.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The actual own-scale transformed strong test produces the local
outer projected-volume bound in the exact parameter measure of slicing.
Neither the P-star image nor the selected parameter set is assumed measurable. -/
theorem ClosedUnitRicciSource.volume_projected_pstar_ball_le_of_centered_strong_coordinates
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ η : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4))
    {R : ℝ≥0} (hR : 0 < R) (hage : pstarBoxLag * (R : ℝ) ^ 2 ≤ 1 / 10)
    (hη : 0 < η) (hηsmall : η ≤ 25 / (2 * pstarBoxLag))
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsLowerTriangular)
    (hB0 : 0 < B 0 0) (hB1 : 0 < B 1 1)
    (hadmit : X.kernelStart ≤ splittingStart t η (5 * (R : ℝ)))
    (hv : IsStrongSplittingMap X.data.S.base.metric X.kernel t η (5 * (R : ℝ)) q
      (fun i r z => ∑ j, B i j * (y j r z - y j t q)))
    : (volume.prod (volume.prod volume))
      ((fun z : X.data.M × ℝ => (z.2, y 0 z.2 z.1, y 1 z.2 z.1)) ''
        kernelParabolicBall X.isKernel (q, t) (5 * R)) ≤
      ENNReal.ofReal (200 * (pstarCoordinateBoxConstant A F) ^ 2 * (R : ℝ) ^ 4 / B.det) := by
  let C := pstarCoordinateBoxConstant A F
  let U := kernelParabolicBall X.isKernel (q, t) (5 * R)
  have hcoord (z : X.data.M × ℝ) (hz : z ∈ U) (i : Fin 2) :
      |∑ j, B i j * (y j z.2 z.1 - y j t q)| ≤ C * R :=
    X.centered_strong_coordinates_le_on_pstar_ball hdim A F htime hδ ha hJ hN hstatic
      y hy ht q hq hR hage hη hηsmall B hadmit hv hz i
  have hC : 0 ≤ C := by
    have hh := weightedKernelComparisonConstant_pos 4 (1 / 4) 0 (-1)
      (potentialSublevelEntropyBudget A F) 1
      (25 / (pstarBoxLag - 25)).toNNReal (50 / (pstarBoxLag - 25)).toNNReal
    dsimp only [C, pstarCoordinateBoxConstant, pstarBoxL2TransferConstant]
    positivity
  have hB01 : B 0 1 = 0 := hB (by decide : (0 : Fin 2) < 1)
  have htime' (z : X.data.M × ℝ) (hz : z ∈ U) :
      z.2 ∈ Icc (t - 25 * (R : ℝ) ^ 2) (t + 25 * (R : ℝ) ^ 2) := by
    have hh := kernelParabolicNeighborhood_time_bounds X.isKernel hz
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow] at hh
    constructor <;> nlinarith only [hh.2.2.1, hh.2.2.2.2]
  have hfirst (z : X.data.M × ℝ) (hz : z ∈ U) :
      |B 0 0 * (y 0 z.2 z.1 - y 0 t q)| ≤ C * R := by
    simpa only [Fin.sum_univ_two, hB01, zero_mul, add_zero] using hcoord z hz 0
  have hsecond (z : X.data.M × ℝ) (hz : z ∈ U) :
      |B 1 0 * (y 0 z.2 z.1 - y 0 t q) + B 1 1 * (y 1 z.2 z.1 - y 1 t q)| ≤ C * R := by
    simpa only [Fin.sum_univ_two] using hcoord z hz 1
  have hh := RicciFlow.MeasureTheory.volume_image_le_of_triangular_coordinate_bounds U
    Prod.snd (fun z => y 0 z.2 z.1) (fun z => y 1 z.2 z.1)
    (B 0 0) (B 1 0) (B 1 1) (y 0 t q) (y 1 t q) t (R : ℝ) C
    hB0 hB1 R.coe_nonneg hC htime' hfirst hsecond
  have hdet : B.det = B 0 0 * B 1 1 := by
    rw [Matrix.det_of_isLowerTriangular B hB, Fin.prod_univ_two]
  simpa only [hdet, U, C] using hh
end RicciFlow.Bamler.Structure
