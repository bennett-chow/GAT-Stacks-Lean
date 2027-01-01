/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HarmonicFunctions

/-! # Uniform Hölder control for algebraic expressions in local jets -/

noncomputable section
open Set Metric
open scoped NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

variable {T X F G : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {α : ℝ≥0}

theorem UniformHolderBound.mul {f k : T → X → ℝ} (hf : UniformHolderBound α f)
    (hk : UniformHolderBound α k) : UniformHolderBound α (fun s x => f s x * k s x) := by
  obtain ⟨M, C, hM, hC⟩ := hf
  obtain ⟨N, D, hN, hD⟩ := hk
  exact ⟨M * N, M * D + N * C, fun s x => (norm_mul_le ..).trans
    (mul_le_mul (hM s x) (hN s x) (norm_nonneg _) M.coe_nonneg), fun s =>
    holderWith_smul_of_norm_le (hC s) (hD s) (hM s) (hN s)⟩

theorem uniformHolderBound_const (c : F) : UniformHolderBound α (fun (_ : T) (_ : X) => c) :=
  ⟨‖c‖₊, 0, fun _ _ => le_rfl, fun _ => HolderWith.const⟩

theorem UniformHolderBound.sub {f k : T → X → ℝ} (hf : UniformHolderBound α f)
    (hk : UniformHolderBound α k) : UniformHolderBound α (fun s x => f s x - k s x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    hf.add ((uniformHolderBound_const (-1 : ℝ)).mul hk)

theorem UniformHolderBound.clm [NormedSpace ℝ F] [NormedSpace ℝ G] {f : T → X → F}
    (hf : UniformHolderBound α f) (L : F →L[ℝ] G) :
    UniformHolderBound α (fun s x => L (f s x)) := by
  obtain ⟨M, K, hM, hK⟩ := hf
  refine ⟨‖L‖₊ * M, ‖L‖₊ * K, fun s x => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hM s x) L.opNorm_nonneg), fun s => ?_⟩
  intro x y
  simpa only [one_mul, NNReal.coe_one, NNReal.rpow_one, Function.comp_apply] using
    L.lipschitzWith.holderWith.comp (hK s) x y

theorem uniformHolderBound_of_lipschitzOn {U : Set X} (hU : Bornology.IsBounded U)
    (ha : α ≤ 1) {f : T → X → F} {Λ : ℝ≥0} (hLip : ∀ s, LipschitzOnWith Λ (f s) U)
    {M : ℝ} (hb : ∀ s, ∀ x ∈ U, ‖f s x‖ ≤ M) :
    UniformHolderBound α (fun s (x : U) => f s x) := by
  let D := (Metric.ediam U).toNNReal
  have hd (x) (hx : x ∈ U) (y) (hy : y ∈ U) : edist x y ≤ (D : ENNReal) := by
    rw [show (D : ENNReal) = Metric.ediam U from ENNReal.coe_toNNReal hU.ediam_ne_top]
    exact edist_le_ediam_of_mem hx hy
  exact ⟨M.toNNReal, _, fun s x => (hb s x x.property).trans (Real.le_coe_toNNReal _),
    fun s => ((hLip s).holderOnWith.of_le hd ha).holderWith⟩

theorem uniformHolderBound_of_holderOn {U : Set X} {f : T → X → F} {K : ℝ≥0}
    (hH : ∀ s, HolderOnWith K α (f s) U) {C : ℝ} (hC : ∀ s, ∀ x ∈ U, ‖f s x‖ ≤ C) :
    UniformHolderBound α (fun s (x : U) => f s x) :=
  ⟨C.toNNReal, K, fun s x => (hC s x x.property).trans (Real.le_coe_toNNReal _),
    fun s => (hH s).holderWith⟩

end DifferentialGeometry.HarmonicRadius
