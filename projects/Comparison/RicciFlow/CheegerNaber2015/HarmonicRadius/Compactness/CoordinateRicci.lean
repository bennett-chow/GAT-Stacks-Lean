/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.Flux
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter

/-! # Native coordinate Ricci curvature on the common parameter domain -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} {r : ℝ}

abbrev MatrixField (n : ℕ) := ModelIndex n → ModelIndex n → Coordinates n → ℝ
abbrev ConnectionField (n : ℕ) := ModelIndex n → ModelIndex n → ModelIndex n → Coordinates n → ℝ

/-- Christoffel symbols in the fixed linear model basis, also defined a.e. for Lipschitz metrics. -/
def parameterChristoffel (Q A : MatrixField n) : ConnectionField n := fun i j k x =>
  (1 / 2 : ℝ) * ∑ l, A k l x * (partialDeriv i (Q l j) x + partialDeriv j (Q l i) x -
    partialDeriv l (Q i j) x)

/-- Smooth coordinate Ricci formula, with the index ordering in the curvature API. -/
def parameterRicci (Γ : ConnectionField n) : MatrixField n := fun i k x =>
  ∑ j, (partialDeriv j (Γ i k j) x - partialDeriv k (Γ i j j) x +
    ∑ l, (Γ j l j x * Γ i k l x - Γ k l j x * Γ i j l x))

theorem contDiffOn_parameterChristoffel {Q A : MatrixField n} {U : Set (Coordinates n)}
    (hU : IsOpen U) (hQ : ∀ i j, ContDiffOn ℝ ∞ (Q i j) U)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U) (i j k : ModelIndex n) :
    ContDiffOn ℝ ∞ (parameterChristoffel Q A i j k) U :=
  contDiffOn_const.mul (ContDiffOn.sum fun l _ => (hA k l).mul
    (((contDiffOn_partialDeriv hU (hQ l j) i).add (contDiffOn_partialDeriv hU (hQ l i) j)).sub
      (contDiffOn_partialDeriv hU (hQ i j) l)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

def IsChart.parameterConnection (h : IsChart g o r φ) : ConnectionField n :=
  parameterChristoffel (fun i j => parameterScalar (h.metricEntry i j))
    (fun i j => parameterScalar (h.inverseEntry i j))

theorem IsChart.chartChristoffel_eqOn (h : IsChart g o r φ) (a : coordinateBall n r)
    (i j k : ModelIndex n) :
    EqOn (chartChristoffel h.coordinateMetric a i j k) (h.parameterConnection i j k)
      (ball 0 r) := by
  intro x hx
  let z : coordinateBall n r := ⟨x, hx⟩
  have hsym := extChartAt_opens_symm_apply (coordinateBall n r) a z
  change (extChartAt (𝓡 n) a).symm x = z at hsym
  have hmat : chartGramMatrix h.coordinateMetric a z = chartGramMatrix h.coordinateMetric z z := by
    ext u v
    simp only [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall]
  have hQ (s t) := h.chartGramOnE_eq_scalarOnE_metricEntry a s t ▸
    scalarOnE_eq_parameterScalar a (h.metricEntry s t)
  rw [chartChristoffel_def, hsym]
  unfold IsChart.parameterConnection parameterChristoffel
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  have ha : chartInvGramMatrix h.coordinateMetric a z k l =
      parameterScalar (h.inverseEntry k l) x := by
    change _ = parameterScalar _ (z : Coordinates n)
    rw [parameterScalar_apply, ← h.chartInvGramMatrix_eq_inverseEntry z k l]
    simp only [chartInvGramMatrix, hmat]
  rw [ha, partialDeriv_eqOn (hQ l j) i hx, partialDeriv_eqOn (hQ l i) j hx,
    partialDeriv_eqOn (hQ i j) l hx]

theorem IsChart.parameterRicci_eq (h : IsChart g o r φ) (z : coordinateBall n r)
    (i k : ModelIndex n) :
    parameterRicci h.parameterConnection i k (z : Coordinates n) =
      ricciTensor h.coordinateMetric z (modelBasis n i) (modelBasis n k) := by
  have hh := ricciTensor_chartBasisVec_alpha_eq h.coordinateMetric z i k
    (self_mem_chartLeviCivitaGoodSet (I := 𝓡 n) (α := z))
  rw [chartBasisVecFiber_coordinateBall, chartBasisVecFiber_coordinateBall] at hh
  rw [hh]
  change _ = chartRicciTensor h.coordinateMetric z i k (z : Coordinates n)
  rw [chartRicciTensor_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartRiemannTensor_def]
  simp only [fun a b c d => partialDeriv_eqOn (h.chartChristoffel_eqOn z a b c) d z.property,
    fun a b c => h.chartChristoffel_eqOn z a b c z.property]

end DifferentialGeometry.HarmonicRadius
