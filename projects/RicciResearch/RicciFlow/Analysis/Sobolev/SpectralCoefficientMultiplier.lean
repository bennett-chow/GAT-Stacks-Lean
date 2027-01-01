/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarFamily
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum

/-! Smooth dependence of scalar multiplication in operator norm at every
integer Sobolev order, including the orders below the algebra threshold. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private theorem multiplier_bound (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 0,
      ‖appHs g 0 0 k S‖ ≤
        C * ‖ccTensorToHs g 0 ((k + Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) S‖ := by
  classical
  let d := Module.finrank ℝ E / 2
  let m := k + d + 1
  obtain ⟨D, hD, hjet⟩ := hsJet_le g 0 m
  have hpoint (i : ℕ) :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (0 + i)
  choose C hC hpoint using hpoint
  obtain ⟨A, hA, happ⟩ := appHs_uniform g 0 0 k
  let B : ℕ → ℝ := fun i => C i ^ 2 * (d + 2 : ℕ) * D ^ 2
  have hB (i : ℕ) : 0 ≤ B i := by dsimp [B]; positivity
  let Q := ∑ i ∈ Finset.range (k + 1), B i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => hB i
  refine ⟨A * Real.sqrt Q, mul_nonneg hA (Real.sqrt_nonneg _), fun S => ?_⟩
  let N := ‖ccTensorToHs g 0 (m : ℝ) S‖
  have hN : 0 ≤ N := norm_nonneg _
  have hterm (i j : ℕ) (hi : i ≤ k) (hj : j ∈ Finset.range (d + 2)) :
      ‖iteratedCovGrad g 0 (0 + i) j (iteratedCovGrad g 0 0 i S)‖ ≤ D * N := by
    rw [iteratedCovGrad_comp_norm]
    exact (Finset.single_le_sum (fun l _ => norm_nonneg (iteratedCovGrad g 0 0 l S))
      (show i + j ∈ Finset.range (m + 1) by
        rw [Finset.mem_range] at hj ⊢; dsimp [m]; omega)).trans (hjet S)
  have hbnd (i : ℕ) (hi : i ≤ k) (x : M) :
      riemannianFiberNormSq g 0 (0 + i) x ((iteratedCovGrad g 0 0 i S).toSection x) ≤
        B i * N ^ 2 := by
    refine (hpoint i (iteratedCovGrad g 0 0 i S) x).trans ?_
    have hsum : (∑ j ∈ Finset.range (d + 2),
        ‖iteratedCovGrad g 0 (0 + i) j (iteratedCovGrad g 0 0 i S)‖ ^ 2) ≤
        (d + 2 : ℕ) * (D * N) ^ 2 := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hterm i j hi hj) 2)
    calc
      C i ^ 2 * (∑ j ∈ Finset.range (d + 2),
          ‖iteratedCovGrad g 0 (0 + i) j (iteratedCovGrad g 0 0 i S)‖ ^ 2)
          ≤ C i ^ 2 * ((d + 2 : ℕ) * (D * N) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = B i * N ^ 2 := by dsimp [B]; ring
  have hsum : (∑ i ∈ Finset.range (k + 1), B i * N ^ 2) = Q * N ^ 2 :=
    (Finset.sum_mul _ _ _).symm
  calc
    ‖appHs g 0 0 k S‖ ≤ A * Real.sqrt (∑ i ∈ Finset.range (k + 1), B i * N ^ 2) :=
      happ S (fun i => B i * N ^ 2) (fun i _ => mul_nonneg (hB i) (sq_nonneg N)) hbnd
    _ = (A * Real.sqrt Q) * N := by
      rw [hsum, Real.sqrt_mul hQ, Real.sqrt_sq hN, mul_assoc]

private def smoothCoefficientOperator (g : SmoothRiemannianMetric I M) (k : ℕ) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] (TensorHs g 0 0 (k : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ)) where
  toFun a := appHs g 0 0 k (scalarCc g a)
  map_add' a b := by
    ext u : 1
    refine (smoothScalarToHs_denseRange g (by positivity : (0 : ℝ) ≤ (k : ℝ))).induction_on u
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
    intro v
    simp only [add_apply, appHs_smoothScalarToHs, add_mul, map_add]
  map_smul' c a := by
    ext u : 1
    refine (smoothScalarToHs_denseRange g (by positivity : (0 : ℝ) ≤ (k : ℝ))).induction_on u
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
    intro v
    simp only [RingHom.id_apply, smul_apply, appHs_smoothScalarToHs, smul_mul_assoc, map_smul]

/-- A coefficient with `k + floor(dim/2) + 1` Sobolev derivatives acts
boundedly by multiplication on `H^k`, with continuous dependence in operator norm. -/
def scalarHsCoefficientMul (g : SmoothRiemannianMetric I M) (k : ℕ) :
    TensorHs g 0 0 ((k + Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) →L[ℝ]
      TensorHs g 0 0 (k : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  (smoothCoefficientOperator g k).extendOfNorm
    (smoothScalarToHs g ((k + Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ))

/-- On smooth coefficients this is the existing pointwise multiplication
operator, rather than a new abstract action on the Sobolev space. -/
theorem scalarHsCoefficientMul_smoothScalarToHs (g : SmoothRiemannianMetric I M)
    (k : ℕ) (a : C^∞⟮I, M; ℝ⟯) :
    scalarHsCoefficientMul g k
      (smoothScalarToHs g ((k + Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) a) =
        appHs g 0 0 k (scalarCc g a) := by
  obtain ⟨C, _, hC⟩ := multiplier_bound g k
  exact LinearMap.extendOfNorm_eq (smoothScalarToHs_denseRange g (by positivity))
    ⟨C, fun a => hC (scalarCc g a)⟩ a

/-- Jointly smooth scalar coefficients give smooth dependence of multiplication
in the operator norm of `H^k` for every nonnegative integer `k`. -/
theorem contDiffOn_appHs_scalarCc (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU : IsOpen U) (a : V → C^∞⟮I, M; ℝ⟯)
    (ha : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => a z.1 z.2) (U ×ˢ Set.univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p => appHs g 0 0 k (scalarCc g (a p))) U := by
  apply ((scalarHsCoefficientMul g k).contDiff.comp_contDiffOn
    (contDiffOn_smoothScalarToHs g hU a ha (k + Module.finrank ℝ E / 2 + 1))).congr
  intro p _
  exact (scalarHsCoefficientMul_smoothScalarToHs g k (a p)).symm

end RicciFlow.Analysis
