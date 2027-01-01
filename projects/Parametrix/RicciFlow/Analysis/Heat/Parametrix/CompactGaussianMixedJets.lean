/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.ParabolicGaussianMixedJets
import RicciFlow.Analysis.Calculus.NonnegativePhaseGradient
import RicciFlow.Analysis.Heat.Parametrix.CompactPositiveGapJets

/-! # Sharp mixed Gaussian jets from actual smooth nonnegative phases on compact cores -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open RicciFlow.Analysis.Calculus
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a compact core, ordinary smoothness of a nonnegative phase and a signed
amplitude produces the sharp mixed Gaussian estimate. No phase-gradient or
Gaussian-derivative bound is assumed. The open domain may cross equal times. -/
theorem exists_compact_gaussian_mixed_jet_bound {U K : Set ((E × ℝ) × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {S A : ((E × ℝ) × ℝ) → ℝ} (hS : ContDiffOn ℝ ∞ S U) (hA : ContDiffOn ℝ ∞ A U)
    (hS0 : ∀ z ∈ U, 0 ≤ S z) (a : ℝ) (k l : ℕ) :
    ∃ C > 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ 1 →
      ∀ (v : Fin k → E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ ≤
        C * x.2 ^ (a - (k : ℝ) / 2 - l) * Real.exp (-S x / (2 * x.2)) *
          (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_compact_nonnegative_phase_gradient_bound hU hK hKU
    (hS.of_le (by simp)) hS0
  let f := fun b : Bool => if b then A else S
  have hf (b : Bool) : ContDiffOn ℝ (k + l) (f b) U := by
    cases b
    · exact hS.of_le (by simp)
    · exact hA.of_le (by simp)
  obtain ⟨B, hB, hjet⟩ := FiniteJetBounds.exists_common_jet_bound hU hK hKU (k + l) f hf
  let M := C₀ + B
  have hM : 0 ≤ M := add_nonneg hC₀.le hB
  obtain ⟨C, hC, hb⟩ := exists_gaussian_mixed_jet_bound (E := E) a M hM k l
  let V := U ∩ {z : (E × ℝ) × ℝ | 0 < z.2}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_snd)
  refine ⟨C, hC, ?_⟩
  intro x hx ht ht1 v w σ
  apply hb V hV S A ((hS.of_le (by simp)).mono inter_subset_left)
    ((hA.of_le (by simp)).mono inter_subset_left) (fun _ h => h.2) x ⟨hKU hx, ht⟩
    ht1 (hS0 x (hKU hx)) ?_ ?_ ?_ v w σ
  · exact (hb₀ x hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB) (Real.sqrt_nonneg _))
  · intro i _ hi
    exact (hjet false i hi x hx).trans (le_add_of_nonneg_left hC₀.le)
  · intro i hi
    exact (hjet true i hi x hx).trans (le_add_of_nonneg_left hC₀.le)

/-- The same sharp mixed estimate holds at every positive gap on a compact
core; no unit-gap restriction or additional hypothesis is imposed. -/
theorem exists_compact_gaussian_mixed_jet_bound_all_gaps {U K : Set ((E × ℝ) × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {S A : ((E × ℝ) × ℝ) → ℝ} (hS : ContDiffOn ℝ ∞ S U) (hA : ContDiffOn ℝ ∞ A U)
    (hS0 : ∀ z ∈ U, 0 ≤ S z) (a : ℝ) (k l : ℕ) :
    ∃ C > 0, ∀ x ∈ K, 0 < x.2 →
      ∀ (v : Fin k → E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ ≤
        C * x.2 ^ (a - (k : ℝ) / 2 - l) * Real.exp (-S x / (2 * x.2)) *
          (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_compact_gaussian_mixed_jet_bound hU hK hKU hS hA hS0 a k l
  let V := U ∩ {z : (E × ℝ) × ℝ | 0 < z.2}
  let K' := K ∩ {z : (E × ℝ) × ℝ | 1 ≤ z.2}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_snd)
  have hK' : IsCompact K' := hK.inter_right (isClosed_le continuous_const continuous_snd)
  have hKV : K' ⊆ V := by
    intro z hz
    exact ⟨hKU hz.1, show 0 < z.2 from lt_of_lt_of_le zero_lt_one hz.2⟩
  let F := fun z : (E × ℝ) × ℝ => z.2 ^ a * Real.exp (-S z / z.2) * A z
  have hf : ContDiffOn ℝ (k + l) F V :=
    ((((contDiffOn_snd.rpow_const_of_ne (fun z hz => hz.2.ne')).mul
      ((((hS.mono inter_subset_left).neg.div contDiffOn_snd
        (fun z hz => hz.2.ne')).exp))).mul (hA.mono inter_subset_left))).of_le (by simp)
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_positive_gap_compact_jet_bound hV hK' hKV hf
    (hS.continuousOn.mono inter_subset_left) (fun _ h => h.2) (a - (k : ℝ) / 2 - l)
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro x hx ht v w σ
  have hfac : 0 ≤ x.2 ^ (a - (k : ℝ) / 2 - l) * Real.exp (-S x / (2 * x.2)) *
      (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by positivity
  by_cases ht1 : x.2 ≤ 1
  · have hh := hb₀ x hx ht ht1 v w σ
    have he := mul_le_mul_of_nonneg_right (show C₀ ≤ C₀ + C₁ from
      le_add_of_nonneg_right hC₁.le) hfac
    exact hh.trans (by simpa only [mul_assoc] using he)
  · have hbound := hb₁ x ⟨hx, (lt_of_not_ge ht1).le⟩
    have heval := (iteratedFDeriv ℝ (k + l) F x).le_opNorm
      ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)
    simp only [Function.comp_apply] at heval
    rw [Equiv.prod_comp σ (fun i => ‖Fin.append (fun j => ((v j, 0), 0))
      (fun j => (((0 : E), (w j).1), (w j).2)) i‖), prod_norm_mixed_directions] at heval
    have hp := mul_le_mul_of_nonneg_right hbound
      (show 0 ≤ (∏ i, ‖v i‖) * (∏ i, ‖w i‖) by positivity)
    have he := mul_le_mul_of_nonneg_right (show C₁ ≤ C₀ + C₁ from
      le_add_of_nonneg_left hC₀.le) hfac
    exact heval.trans (hp.trans (by simpa only [mul_assoc] using he))

end HeatParametrix
