/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeDetGrowth
import RicciFlow.Bamler.Structure.SplittingGramRelativeGrowth
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpoint

/-! # Determinants along the transformed branch at a retained pole

At a retained pole `(q,t)` of an actual closed row, the normalizers of the
pole-shifted original pair on the strong branch `[ρ, 1]` have polynomially
comparable determinants, and the normalizer at the stop has determinant
below `100 ρ^(-2η)`.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- A lower-triangular matrix with positive diagonal and operator norm below
`10 ρ^(-η)` has determinant below `100 ρ^(-2η)`. -/
theorem det_lt_of_opNorm_lt_of_lowerTriangular
    {A : Matrix (Fin 2) (Fin 2) ℝ} {ρ η : ℝ} (hA : A.IsLowerTriangular)
    (hAd : ∀ i, 0 < A i i) (hρ : 0 < ρ)
    (hnorm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖ < 10 * Real.rpow ρ (-η)) :
    A.det < 100 * ρ ^ (-(2 * η)) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsLowerTriangular := Matrix.blockTriangular_one
  have h := det_div_det_le_opNorm_sq_of_lowerTriangular A 1 hA h1 hAd
    (fun i => by simp)
  rw [Matrix.det_one, div_one, inv_one, mul_one] at h
  have hn0 : 0 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖ := norm_nonneg _
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖ ^ 2 < (10 * ρ ^ (-η)) ^ 2 :=
    pow_lt_pow_left₀ hnorm hn0 (by norm_num)
  have hpow : (10 * ρ ^ (-η)) ^ 2 = 100 * ρ ^ (-(2 * η)) := by
    rw [mul_pow, ← Real.rpow_natCast (ρ ^ (-η)) 2, ← Real.rpow_mul hρ.le]
    norm_num
    ring_nf
  linarith only [h, hsq, hpow]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Along the strong branch of the pole-shifted pair, the determinant at the
smaller radius is at most `4^η (R/ρ)^(2η)` times the one at the larger. -/
theorem exists_endpoint_branch_det_growth :
    ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 10 ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ η / 32 → δ ≤ 1 / 512 →
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ {t : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ∀ q : X.data.M,
    ∀ {ρ R : ℝ}, 0 < ρ → ρ ≤ R → R ≤ 1 →
    ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η ρ q
      (poleShiftedCoordinates y t q)) A →
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η R q
      (poleShiftedCoordinates y t q)) B →
    (∀ r ∈ Icc ρ R, ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η r q
        (poleShiftedCoordinates y t q)) Q ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel t η r q
        (splittingLinearAction Q (poleShiftedCoordinates y t q))) →
    A.det ≤ (4 : ℝ) ^ η * (R / ρ) ^ (2 * η) * B.det := by
  obtain ⟨η₁, hη₁, hη₁10, hgrowth⟩ :=
    positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch.{uE, uE, u} 2
  refine ⟨η₁, hη₁, hη₁10, ?_⟩
  intro η hη hηη₁ X htime δ hδ hδη hδ512 ha hJ y hy t ht q ρ R hρ hρR hR1 A B hA hB hbranch
  let g := X.data.S.base.metric
  have hK : IsEvolvingHeatKernel g X.kernelStart X.time X.kernel := X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 32 * η⁻¹ ≤ δ⁻¹ := by
    have h := inv_anti₀ hδ hδη
    rwa [inv_div, div_eq_mul_inv] at h
  have hu : 10 ≤ η⁻¹ := by
    have h := inv_anti₀ hη (hηη₁.trans hη₁10)
    norm_num at h
    exact h
  have ha' : X.kernelStart ≤ -δ⁻¹ := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    exact hh
  have h4 : (η / 4)⁻¹ = 4 * η⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hstart : X.kernelStart ≤ splittingStart t (η / 4) 1 := by
    simp only [splittingStart, one_pow, mul_one, h4]
    linarith only [ha', hinv, hu, ht.1]
  have hT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hsmooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (poleShiftedCoordinates y t q i))
      (Icc (splittingStart t (η / 4) 1) t ×ˢ univ) := by
    intro i
    have hsub : Icc (splittingStart t (η / 4) 1) t ⊆
        Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
      intro s hs
      simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, h4, mem_Icc] at hs ⊢
      constructor
      · linarith only [hs.1, hinv, hu, ht.1]
      · linarith only [hs.2, ht.2, hδ512]
    exact ((hy.smooth i).mono (prod_mono hsub Subset.rfl)).sub
      (contMDiffOn_const (c := y i t q))
  have hmain := hgrowth η hη hηη₁ (η / 4) (by positivity) le_rfl E E X.data.M 𝓘(ℝ, E) g X.kernel
    X.kernelStart X.time t 1 hK hg hstart hT one_pos q 2 le_rfl (poleShiftedCoordinates y t q)
    hsmooth ρ R hρ hρR hR1 A B hA hB hbranch
  exact det_le_of_strong_branch_growth hA hB hρ hρR hη.le hmain.1

end RicciFlow.Bamler.Structure
