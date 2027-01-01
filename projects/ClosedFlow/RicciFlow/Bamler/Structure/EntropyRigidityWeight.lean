/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothCutoffBounds
import RicciFlow.Geometry.Operator.Gradient.CoordinateLocalDiffeomorph
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # The corrected cutoff for the entropy-rigidity argument

The squared gradient-Gram error is cut off near zero. Its closed support stays
in the regular coordinate region when the cutoff scale is sufficiently small.
This implements the corrected weight in arXiv:2009.03243v2, Lem_lower_bound_WW;
no weighted area or entropy conclusion is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The potential cutoff times a cutoff of squared Gram error near zero. -/
def entropyRigidityWeight (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (y : Fin (Module.finrank ℝ E) → M → ℝ) (Z α : ℝ) (p : M) : ℝ :=
  Real.smoothCutoff (Z + 1) (Z + 2) (f p) *
    Real.smoothCutoff α (2 * α)
      (∑ i, ∑ j, (g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
        (if i = j then 1 else 0)) ^ 2)

private theorem smooth_squared_gram_error (g : SmoothRiemannianMetric I M)
    (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun p =>
      ∑ i, ∑ j, (g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
        (if i = j then 1 else 0)) ^ 2) := by
  apply contMDiff_finsetSum
  intro i _
  apply contMDiff_finsetSum
  intro j _
  let V (k : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨gradientFun g (y k), gradientFun_smooth g (hy k)⟩
  exact ((contMDiff_g_inner_of_smooth_sections g (V i) (V j)).sub contMDiff_const).pow 2

/-- Smoothness, range, the plateau and the CLOSED support bounds of the actual
corrected weight. No compactness or sign condition on the potential is needed. -/
theorem entropyRigidityWeight_spec (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) (Z : ℝ) {α : ℝ} (hα : 0 < α) :
    let D := fun p => ∑ i, ∑ j,
      (g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
        (if i = j then 1 else 0)) ^ 2
    ContMDiff I 𝓘(ℝ) ∞ (entropyRigidityWeight g f y Z α) ∧
      (∀ p, entropyRigidityWeight g f y Z α p ∈ Icc 0 1) ∧
      (∀ p, f p ≤ Z + 1 → D p ≤ α → entropyRigidityWeight g f y Z α p = 1) ∧
      tsupport (entropyRigidityWeight g f y Z α) ⊆
        {p | f p ≤ Z + 2 ∧ D p ≤ 2 * α} := by
  let D := fun p => ∑ i, ∑ j,
    (g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
      (if i = j then 1 else 0)) ^ 2
  have hD : ContMDiff I 𝓘(ℝ) ∞ D := smooth_squared_gram_error g y hy
  have hZ : Z + 1 < Z + 2 := by linarith
  have ha : α < 2 * α := by linarith
  refine ⟨((Real.contDiff_smoothCutoff (Z + 1) (Z + 2)).contMDiff.comp hf).mul
    ((Real.contDiff_smoothCutoff α (2 * α)).contMDiff.comp hD), ?_, ?_, ?_⟩
  · intro p
    have h₁ := Real.smoothCutoff_mem_Icc (Z + 1) (Z + 2) (f p)
    have h₂ := Real.smoothCutoff_mem_Icc α (2 * α) (D p)
    exact ⟨mul_nonneg h₁.1 h₂.1,
      (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by simpa only [one_mul] using h₂.2)⟩
  · intro p hp hDp
    change Real.smoothCutoff (Z + 1) (Z + 2) (f p) * Real.smoothCutoff α (2 * α) (D p) = 1
    rw [Real.smoothCutoff_eq_one hZ hp, Real.smoothCutoff_eq_one ha hDp, mul_one]
  · intro p hp
    exact ⟨Real.tsupport_smoothCutoff_comp_subset hf.continuous hZ
        (tsupport_mul_subset_left hp),
      Real.tsupport_smoothCutoff_comp_subset hD.continuous ha
        (tsupport_mul_subset_right hp)⟩

private theorem sum_abs_le_of_sum_sq_le {n : ℕ} (A : Fin n → Fin n → ℝ)
    {α ρ : ℝ} (hρ : 0 ≤ ρ)
    (hα : α ≤ ρ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2))
    (hA : (∑ i, ∑ j, A i j ^ 2) ≤ 2 * α) :
    (∑ i, ∑ j, |A i j|) ≤ ρ := by
  have hcs : (∑ i, ∑ j, |A i j|) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
    simpa [Fintype.sum_prod_type, sq_abs, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n × Fin n => (1 : ℝ)) (fun ij => |A ij.1 ij.2|)
  have hn : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith only [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hD : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hden : 0 < 2 * ((n : ℝ) + 1) ^ 2 := by positivity
  have hα' := (le_div_iff₀ hden).mp hα
  have hbound : (∑ i, ∑ j, |A i j|) ^ 2 ≤ ρ ^ 2 := by
    calc
      _ ≤ (n : ℝ) ^ 2 * ∑ i, ∑ j, A i j ^ 2 := hcs
      _ ≤ ((n : ℝ) + 1) ^ 2 * ∑ i, ∑ j, A i j ^ 2 := mul_le_mul_of_nonneg_right hn hD
      _ ≤ ((n : ℝ) + 1) ^ 2 * (2 * α) := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ ≤ ρ ^ 2 := by nlinarith only [hα']
  nlinarith only [hbound, hρ]

variable [I.Boundaryless]

/-- On the CLOSED support of the weight, the actual total Gram error is at
most the prescribed tolerance and the original coordinate map is regular.
All dimensions, including zero, use the same positive-scale formula. -/
theorem entropyRigidityWeight_regular (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) (Z : ℝ) {α ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2))
    (hα : α ∈ Ioc (0 : ℝ) (ρ ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2))) :
    ∀ p ∈ tsupport (entropyRigidityWeight g f y Z α),
      (∑ i, ∑ j, |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
        (if i = j then 1 else 0)|) ≤ ρ ∧
      IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
        (fun q => WithLp.toLp 2 (fun i => y i q)) p := by
  intro p hp
  have hD := ((entropyRigidityWeight_spec g hf y hy Z hα.1).2.2.2 hp).2
  have hgram := sum_abs_le_of_sum_sq_le
    (fun i j => g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
      (if i = j then 1 else 0)) hρ.1.le hα.2 hD
  exact ⟨hgram, coordinateMap_isLocalDiffeomorphAt_of_gram_error_le_half
    g y hy p (hgram.trans hρ.2)⟩

end RicciFlow.Bamler.Structure
