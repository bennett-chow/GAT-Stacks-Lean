/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HolderAlgebra
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.InvariantJets

/-! # Uniform moduli for the harmonic metric, connection, and scalar first jets -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

omit [NeZero (Module.finrank ℝ (Coordinates n))] [∀ s, SigmaCompactSpace (M s)] in
theorem uniformHolderBound_principal (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s))
    {α : ℝ≥0} (ha : α ≤ 1) {K : Set E} (hK : Bornology.IsBounded K) (hKU : K ⊆ U)
    (i j : Idx) : UniformHolderBound α (fun s (x : K) => (h s).chart.principal i j x) := by
  let Λ := Real.toNNReal (∑ _ : Idx, (Real.toNNReal (inversePartialBound n m L r) : ℝ) *
    modelBasisBound n)
  have hl s : LipschitzOnWith Λ ((h s).chart.principal i j) K := by
    obtain ⟨_, rfl, hL⟩ := (h s).principal_bounds
    exact (hL i j).mono hKU
  apply uniformHolderBound_of_lipschitzOn hK ha hl (M := coordinateInverseBound n m)
  intro s x hx
  let z : coordinateBall n r := ⟨x, hKU hx⟩
  change |parameterScalar _ (z : E)| ≤ _
  rw [parameterScalar_apply, IsChart.inverseEntry, (h s).chart.inner_grad_linearCoordinate]
  exact (h s).chart.chartInvGram_bound (h s).ellipticity z i j

theorem uniformHolderBound_connection (hr : r ≤ 1)
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)) {N : ℝ}
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ N)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (i j k : Idx) : UniformHolderBound α (fun s (x : K) => (h s).chart.parameterConnection i j k x)
    := by
  let Q s i j := parameterScalar ((h s).chart.metricEntry i j)
  have hd (i j a : Idx) : UniformHolderBound α (fun s (x : K) => partialDeriv a (Q s i j) x) := by
    obtain ⟨C, hC⟩ := exists_holderOnWith_chartMetric_fderiv hr h hR hK hKU hα ha i j
    obtain ⟨D, hD⟩ := exists_norm_fderiv_bound_of_partials (u := fun s => Q s i j)
      (V := K) (fun a => boundedScalarFamilyOn_of_le
        (fun s x hx => (h s).chart.partial_metricEntry_bound ⟨x, hKU hx⟩ i j a))
    exact (uniformHolderBound_of_holderOn hC hD).clm
      (ContinuousLinearMap.apply ℝ ℝ (modelBasis n a))
  exact (uniformHolderBound_const (1 / 2 : ℝ)).mul (uniformHolderBound_sum fun l =>
    (uniformHolderBound_principal h ha.le hK.isBounded hKU k l).mul
      (((hd l j i).add (hd l i j)).sub (hd i j l)))

theorem uniformHolderBound_harmonic_differential
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)) (f : ∀ s, M s → ℝ)
    (hf : ∀ s, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f s) (φ s '' U))
    (hh : ∀ s, ∀ x ∈ φ s '' U, laplacian (LeviCivita (g s)) (g s) (f s) x = 0) {V A : ℝ}
    (hv : ∀ s, ∀ x ∈ U, |f s (φ s x)| ≤ V)
    (hg : ∀ s, ∀ x ∈ U, Real.sqrt (normGradSqFun (g s) (f s) (φ s x)) ≤ A)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    UniformHolderBound α (fun s (x : K) => fderiv ℝ (f s ∘ φ s) x) := by
  let a s := (h s).chart.principal
  let u s := f s ∘ φ s
  have hb s := (h s).scalarFluxBounds_of_harmonic (hf s) (hh s) (hg s)
  let Λ := Real.toNNReal (∑ _ : Idx, (Real.toNNReal (inversePartialBound n m L r) : ℝ) *
    modelBasisBound n)
  have hLip s i j : LipschitzOnWith Λ (a s i j) U := by
    obtain ⟨Λ', rfl, hΛ⟩ := (h s).principal_bounds
    exact hΛ i j
  have hsym s x (hx : x ∈ U) i j : a s i j x = a s j i x := by
    let z : coordinateBall n r := ⟨x, hx⟩
    change parameterScalar _ (z : E) = parameterScalar _ (z : E)
    simp only [parameterScalar_apply, IsChart.inverseEntry]
    exact (h s).chart.coordinateMetric.symm ..
  have hval : BoundedScalarFamilyOn U u := boundedScalarFamilyOn_of_le hv
  obtain ⟨D, hD⟩ := exists_norm_fderiv_bound_of_partials (u := u)
    (fun i => boundedScalarFamilyOn_of_le (fun s x hx => (hb s).gradient_bound x hx i))
  obtain ⟨C, hC⟩ := exists_holderOnWith_fderiv_of_scalarFluxBounds isOpen_ball
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hb hval hLip hsym hK hKU hα ha
  exact uniformHolderBound_of_holderOn hC (fun s x hx => hD s x (hKU hx))

end DifferentialGeometry.HarmonicRadius
