/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.WeakConvolution
import DifferentialGeometry.Analysis.Schauder.Holder.Localization

/-! # Uniform bounds for the smoothed source and its coefficient commutators -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder Analysis.Sobolev

variable {T X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]

def UniformHolderBound (α : ℝ≥0) (f : T → X → F) : Prop :=
  ∃ M K : ℝ≥0, (∀ s x, ‖f s x‖ ≤ M) ∧ ∀ s, HolderWith K α (f s)

theorem UniformHolderBound.add {α : ℝ≥0} {f g : T → X → F}
    (hf : UniformHolderBound α f) (hg : UniformHolderBound α g) :
    UniformHolderBound α (fun s x => f s x + g s x) := by
  obtain ⟨M, K, hm, hk⟩ := hf
  obtain ⟨N, L, hn, hl⟩ := hg
  exact ⟨M + N, K + L, fun s x => (norm_add_le ..).trans (add_le_add (hm s x) (hn s x)),
    fun s => holderWith_add (hk s) (hl s)⟩

theorem uniformHolderBound_sum {ι : Type*} [Fintype ι] {α : ℝ≥0} {f : ι → T → X → F}
    (h : ∀ i, UniformHolderBound α (f i)) : UniformHolderBound α (fun s x => ∑ i, f i s x) := by
  choose M K hM hK using h
  refine ⟨∑ i, M i, ∑ i, K i, fun s x => ?_, fun s => holderWith_finset_sum _ fun i _ => hK i s⟩
  exact (norm_sum_le ..).trans (by simpa only [NNReal.coe_sum] using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM i s x))

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => {ε : ℝ // 0 < ε}

theorem uniformHolderBound_mollification [NormedSpace ℝ F]
    {α K M : ℝ≥0} {f : E → F} (hf : Continuous f) (hH : HolderWith K α f) (hb : ∀ x, ‖f x‖ ≤ M) :
    UniformHolderBound α (fun ε : P => kernelAverage (scaledKernel n ε) f) :=
  ⟨M, K, fun ε => norm_kernelAverage_le
    ((scaledKernel_smooth _).continuous.integrable_of_hasCompactSupport (scaledKernel_compact ε.2))
    (scaledKernel_nonneg ε.2) (integral_scaledKernel ε.2) hb,
    fun ε => holderWith_kernelAverage (scaledKernel_smooth _).continuous (scaledKernel_compact ε.2)
      (scaledKernel_nonneg ε.2) (integral_scaledKernel ε.2) hf hH⟩

theorem uniformHolderBound_scaled_commutator {α K L V J : ℝ≥0} {a v : E → ℝ}
    (ha : Differentiable ℝ a) (hD : HolderWith K α (fderiv ℝ a)) (hL : LipschitzWith L a)
    (hv : HolderWith V α v) (hvc : Continuous v) (hb : ∀ x, ‖v x‖ ≤ J) (b : E) :
    UniformHolderBound α (fun ε : P => coefficientCommutator
      (fun x => fderiv ℝ (scaledKernel n ε) x b) a v) := by
  let J₁ := Real.toNNReal (∫ z, ‖fderiv ℝ mollifier z b‖ * ‖z‖)
  have hJ : (J₁ : ℝ) = ∫ z, ‖fderiv ℝ mollifier z b‖ * ‖z‖ :=
    Real.coe_toNNReal _ (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨L * J * J₁, (K * J + L * V) * J₁, ?_, ?_⟩
  · intro ε x
    obtain ⟨hw, hc⟩ := derivativeKernel_continuous_compact ε.2 b
    simpa only [NNReal.coe_mul, hJ, integral_scaledKernel_derivative_moment ε.2] using
      norm_coefficientCommutator_le hw hc hL hb x
  · intro ε
    obtain ⟨hw, hc⟩ := derivativeKernel_continuous_compact ε.2 b
    simpa only [J₁, integral_scaledKernel_derivative_moment ε.2] using
      holderWith_coefficientCommutator hw hc ha hD hL hv hvc hb

def mollifiedSource {ι : Type*} [Fintype ι] (b : ι → E) (A : ι → ι → E → ℝ)
    (u f : E → ℝ) (ε : P) (x : E) : ℝ := kernelAverage (scaledKernel n ε) f x +
  ∑ i, ∑ j, coefficientCommutator (fun z => fderiv ℝ (scaledKernel n ε) z (b i))
    (A i j) (fun z => fderiv ℝ u z (b j)) x

theorem uniformHolderBound_mollifiedSource {ι : Type*} [Fintype ι] (b : ι → E)
    {A : ι → ι → E → ℝ} {u f : E → ℝ} (hA : ∀ i j, Differentiable ℝ (A i j))
    {α : ℝ≥0} (hAD : ∀ i j, ∃ K, HolderWith K α (fderiv ℝ (A i j)))
    (hAL : ∀ i j, ∃ L, LipschitzWith L (A i j)) (hu : ContDiff ℝ 1 u)
    {J V K M : ℝ≥0} (huD : HolderWith V α (fderiv ℝ u)) (huB : ∀ x, ‖fderiv ℝ u x‖ ≤ J)
    (hf : Continuous f) (hfH : HolderWith K α f) (hfB : ∀ x, ‖f x‖ ≤ M) :
    UniformHolderBound α (mollifiedSource b A u f) := by
  apply (uniformHolderBound_mollification hf hfH hfB).add
  apply uniformHolderBound_sum
  intro i
  apply uniformHolderBound_sum
  intro j
  let L := ContinuousLinearMap.apply ℝ ℝ (b j)
  obtain ⟨k, hk⟩ := hAD i j
  obtain ⟨l, hl⟩ := hAL i j
  apply uniformHolderBound_scaled_commutator (V := ‖L‖₊ * V) (J := ‖L‖₊ * J) (hA i j) hk hl
  · rw [holderWith_iff_dist_bound]
    intro x y
    exact (L.lipschitzWith.dist_le_mul _ _).trans (by
      simpa only [NNReal.coe_mul, coe_nnnorm, mul_assoc] using
        mul_le_mul_of_nonneg_left (huD.dist_le x y) L.opNorm_nonneg)
  · exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · exact fun x => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (huB x) L.opNorm_nonneg)

end DifferentialGeometry.HarmonicRadius
