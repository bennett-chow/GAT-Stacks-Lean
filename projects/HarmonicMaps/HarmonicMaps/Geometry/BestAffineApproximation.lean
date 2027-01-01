/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineSecondMoment
import HarmonicMaps.Analysis.SpectralApproximation
import HarmonicMaps.Probability.CenteredCovariance

/-!
# Best affine approximation by covariance eigenplanes

For a probability measure with finite second moment in a finite-dimensional real
inner-product space, the least squared-distance error among nonempty affine
`k`-planes is the sum of the smallest `dim E - k` covariance eigenvalues.
The plane through the barycenter in the first `k` eigendirections attains it.

Both endpoint dimensions are included; no uniqueness or spectral gap is required.
`isLeast_integral_infDist_sq` gives the minimum and its existence, while
`integral_infDist_sq_eigenplane` identifies an explicit attaining plane.

This is the unrestricted finite-second-moment form of Chow--Jiang--Naber,
`Chapter7.tex`, `p:beta_second_moment`, snapshot `received-2026-10-23`.
The local Jones-beta and finite-mass normalization statements are separate consumers.
-/

open ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [FiniteDimensional ℝ E]

/-- The error of a plane through `∫ z, z ∂μ` is the covariance trace minus the
covariance energy in its tangential directions. For a probability measure this
point is the barycenter; the finite-measure case uses `covarianceBilin`'s convention. -/
theorem integral_infDist_mk'_sq_eq_trace_sub_sum [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (V : Submodule ℝ E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    (∫ z, Metric.infDist z (AffineSubspace.mk' (∫ u, u ∂μ) V : Set E) ^ 2 ∂μ) =
      (centeredCovarianceOperator μ).toLinearMap.trace ℝ E -
        ∑ i, ⟪centeredCovarianceOperator μ (b i : E), (b i : E)⟫ := by
  have hcenter : MemLp (fun z ↦ z - ∫ u, u ∂μ) 2 μ := hμ.sub (memLp_const _)
  have hpyth : (∫ z, ‖z - ∫ u, u ∂μ‖ ^ 2 ∂μ) =
      (∫ z, ‖V.starProjection (z - ∫ u, u ∂μ)‖ ^ 2 ∂μ) +
      (∫ z, ‖Vᗮ.starProjection (z - ∫ u, u ∂μ)‖ ^ 2 ∂μ) := by
    have hp (z : E) := V.norm_sq_eq_add_norm_sq_starProjection (z - ∫ u, u ∂μ)
    simp_rw [hp]
    exact integral_add (V.starProjection.comp_memLp' hcenter).norm.integrable_sq
      (Vᗮ.starProjection.comp_memLp' hcenter).norm.integrable_sq
  rw [integral_norm_sub_sq_eq_trace_centeredCovarianceOperator hμ,
    integral_norm_starProjection_sub_sq hμ V b] at hpyth
  simp_rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
  linarith

/-- Every nonempty affine plane has error at least the corresponding covariance
spectral tail. Its position and direction are unrestricted. -/
theorem sum_eigenvalues_le_integral_infDist_sq [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (s : AffineSubspace ℝ E) [Nonempty s] :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦
      Module.finrank ℝ s.direction ≤ i.val),
      (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric.eigenvalues rfl i) ≤
      ∫ z, Metric.infDist z (s : Set E) ^ 2 ∂μ := by
  classical
  let hQ := (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric
  let b := stdOrthonormalBasis ℝ s.direction
  have hframe : Orthonormal ℝ (fun i ↦ (b i : E)) :=
    b.orthonormal.comp_linearIsometry s.direction.subtypeₗᵢ
  have hbound := hQ.sum_inner_le_sum_eigenvalues rfl hframe
  simp only [Fintype.card_fin] at hbound
  have hcost := s.integral_infDist_sq_eq_integral_infDist_mk'_sq_add hμ
  simp only [id_eq] at hcost
  rw [integral_infDist_mk'_sq_eq_trace_sub_sum hμ s.direction b,
    hQ.trace_eq_sum_eigenvalues rfl] at hcost
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hcost
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (Module.finrank ℝ E) ↦ i.val < Module.finrank ℝ s.direction)
    (hQ.eigenvalues rfl)
  simp only [not_lt] at hsplit
  have hn := sq_nonneg (Metric.infDist (∫ u, u ∂μ) (s : Set E))
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦
    Module.finrank ℝ s.direction ≤ i.val), hQ.eigenvalues rfl i) ≤ _
  simp only [ContinuousLinearMap.coe_coe] at hbound
  linarith

/-- The plane through the barycenter spanned by the first `k` ordered covariance
eigenvectors attains the spectral-tail error. No spectral gap or uniqueness is assumed. -/
theorem integral_infDist_sq_eigenplane [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    let hQ := (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric
    let w : Fin k → E := hQ.eigenvectorBasis rfl ∘ Fin.castLE hk
    (∫ z, Metric.infDist z (AffineSubspace.mk' (∫ u, u ∂μ)
      (Submodule.span ℝ (Set.range w)) : Set E) ^ 2 ∂μ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
        hQ.eigenvalues rfl i := by
  classical
  dsimp only
  let hQ := (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric
  let w : Fin k → E := hQ.eigenvectorBasis rfl ∘ Fin.castLE hk
  have hw : Orthonormal ℝ w :=
    (hQ.eigenvectorBasis rfl).orthonormal.comp _ (Fin.castLE_injective hk)
  have hbw : Orthonormal ℝ (Module.Basis.span hw.linearIndependent) := by
    convert orthonormal_span hw using 1
    ext i
    exact Module.Basis.coe_span_apply _ i
  let b := (Module.Basis.span hw.linearIndependent).toOrthonormalBasis hbw
  have hb (i : Fin k) : (b i : E) = w i := by
    simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.span_apply]
  have heq := integral_infDist_mk'_sq_eq_trace_sub_sum hμ
    (Submodule.span ℝ (Set.range w)) b
  simp only [hb] at heq
  have htop : (∑ j, ⟪centeredCovarianceOperator μ (w j), w j⟫) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ i.val < k),
        hQ.eigenvalues rfl i := by
    simpa only [w, Function.comp_apply, ContinuousLinearMap.coe_coe] using
      hQ.sum_inner_eigenvectorBasis rfl hk
  rw [htop, hQ.trace_eq_sum_eigenvalues rfl] at heq
  simp only [RCLike.ofReal_real_eq_id, id_eq] at heq
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (Module.finrank ℝ E) ↦ i.val < k) (hQ.eigenvalues rfl)
  simp only [not_lt] at hsplit
  change (∫ z, Metric.infDist z (AffineSubspace.mk' (∫ u, u ∂μ)
      (Submodule.span ℝ (Set.range w)) : Set E) ^ 2 ∂μ) = _
  linarith

/-- The best affine `k`-plane error is the covariance spectral tail, and the
minimum is attained. The set of competitors excludes the empty affine subspace. -/
theorem isLeast_integral_infDist_sq [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    IsLeast {r : ℝ | ∃ s : AffineSubspace ℝ E, (s : Set E).Nonempty ∧
      Module.finrank ℝ s.direction = k ∧ (∫ z, Metric.infDist z (s : Set E) ^ 2 ∂μ) = r}
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
        (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric.eigenvalues rfl i) := by
  classical
  constructor
  · let hQ := (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric
    let w : Fin k → E := hQ.eigenvectorBasis rfl ∘ Fin.castLE hk
    have hw : Orthonormal ℝ w :=
      (hQ.eigenvectorBasis rfl).orthonormal.comp _ (Fin.castLE_injective hk)
    refine ⟨AffineSubspace.mk' (∫ u, u ∂μ) (Submodule.span ℝ (Set.range w)),
      ⟨_, AffineSubspace.self_mem_mk' _ _⟩, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk']
      simpa only [Fintype.card_fin] using finrank_span_eq_card hw.linearIndependent
    · exact integral_infDist_sq_eigenplane hμ k hk
  rintro r ⟨s, hne, hdim, rfl⟩
  let : Nonempty s := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  simpa only [hdim] using sum_eigenvalues_le_integral_infDist_sq hμ s

/-- The infimum form of the best affine approximation theorem. -/
theorem sInf_integral_infDist_sq [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    sInf {r : ℝ | ∃ s : AffineSubspace ℝ E, (s : Set E).Nonempty ∧
      Module.finrank ℝ s.direction = k ∧ (∫ z, Metric.infDist z (s : Set E) ^ 2 ∂μ) = r} =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
        (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric.eigenvalues rfl i :=
  (isLeast_integral_infDist_sq hμ k hk).csInf_eq

end MeasureTheory
