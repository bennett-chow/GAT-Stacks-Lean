/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.ParameterBounds

/-! # The bounded-divergence equation on the fixed Euclidean parameter ball -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ}

def coordinateFlux (a : ModelIndex n → ModelIndex n → Coordinates n → ℝ)
    (f : Coordinates n → ℝ) (i : ModelIndex n) (x : Coordinates n) :=
  ∑ j, a i j x * partialDeriv j f x

def coordinateDiv (Y : ModelIndex n → Coordinates n → ℝ) (x : Coordinates n) :=
  ∑ i, partialDeriv i (Y i) x

theorem contDiffOn_partialDeriv {U : Set (Coordinates n)} (hU : IsOpen U)
    {f : Coordinates n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : ModelIndex n) :
    ContDiffOn ℝ ∞ (partialDeriv i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_coordinateFlux {U : Set (Coordinates n)} (hU : IsOpen U)
    {a : ModelIndex n → ModelIndex n → Coordinates n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U) {f : Coordinates n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : ModelIndex n) :
    ContDiffOn ℝ ∞ (coordinateFlux a f i) U :=
  ContDiffOn.sum fun j _ => (ha i j).mul (contDiffOn_partialDeriv hU hf j)

theorem partialDeriv_mul {f h : Coordinates n → ℝ} {x : Coordinates n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (i : ModelIndex n) :
    partialDeriv i (fun z => f z * h z) x = partialDeriv i f x * h x +
      f x * partialDeriv i h x := by
  simp only [partialDeriv, fderiv_fun_mul hf hh, add_apply, smul_apply, smul_eq_mul]
  ring

theorem coordinateDiv_flux_eq {U : Set (Coordinates n)} (hU : IsOpen U)
    {a : ModelIndex n → ModelIndex n → Coordinates n → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U) {f : Coordinates n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : Coordinates n} (hx : x ∈ U) :
    coordinateDiv (coordinateFlux a f) x =
      (∑ i, ∑ j, partialDeriv i (a i j) x * partialDeriv j f x) +
        ∑ i, ∑ j, a i j x * partialDeriv i (partialDeriv j f) x := by
  have hda (i j) := ((ha i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdf (j) := ((contDiffOn_partialDeriv hU hf j).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)
  simp only [coordinateDiv, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun y => ∑ j, a i j y * partialDeriv j f y) x (modelBasis n i) = _
  rw [fderiv_fun_sum (A := fun j y => a i j y * partialDeriv j f y)
    (fun j _ => (hda i j).mul (hdf j)), sum_apply]
  exact Finset.sum_congr rfl fun j _ => partialDeriv_mul (hda i j) (hdf j) i

variable {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M} {m L N : ℝ}

def fluxDivergenceBound (n : ℕ) (m L r N : ℝ) :=
  (n : ℝ) ^ 2 * (inversePartialBound n m L r * (coordinateJetBound n / r)) +
    coordinatePoissonBound n m L N / r ^ 2

theorem IsChart.coordinateDiv_flux_metricEntry_bound [NeZero (Module.finrank ℝ (Coordinates n))]
    (h : IsChart g o r φ) (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) (hr : r ≤ 1)
    (z : coordinateBall n r) (hRic : Real.sqrt (normSq0S g (φ z) 2 (metricRicciAt g (φ z))) ≤ N)
    (l t : ModelIndex n) :
    |coordinateDiv (coordinateFlux (fun i j => parameterScalar (h.inverseEntry i j))
      (parameterScalar (h.metricEntry l t))) (z : Coordinates n)| ≤
        fluxDivergenceBound n m L r N := by
  let a (i j : ModelIndex n) := parameterScalar (h.inverseEntry i j)
  let f := parameterScalar (h.metricEntry l t)
  have hK : 0 ≤ inversePartialBound n m L r := by
    unfold inversePartialBound coordinateInverseGradientBound
    have := coordinateHessianBound_nonneg n m
    have := he.upper_nonneg
    have := (modelBasisBound_pos n).le
    have := h.radius_pos
    positivity
  have hΔ := h.laplacian_eq_inverse_second_partials z (h.contMDiff_metricEntry l t)
  rw [coordinateDiv_flux_eq isOpen_ball
    (fun i j => contDiffOn_parameterScalar (h.contMDiff_inverseEntry i j))
    (contDiffOn_parameterScalar (h.contMDiff_metricEntry l t)) z.property]
  simp only [parameterScalar_apply]
  rw [← hΔ]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (h.laplacian_metricEntry_bound he hr z hRic l t)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : ModelIndex n, ∑ _j : ModelIndex n,
        inversePartialBound n m L r * (coordinateJetBound n / r) := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (h.partial_inverseEntry_bound he z i j i)
        (h.partial_metricEntry_bound z l t j) (abs_nonneg _) hK
    _ = _ := by simp [ModelIndex, Coordinates]; ring

end DifferentialGeometry.HarmonicRadius
