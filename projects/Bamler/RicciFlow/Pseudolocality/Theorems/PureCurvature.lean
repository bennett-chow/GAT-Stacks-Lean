/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The P+ to P0 constant adjustment

These are implication theorems, not producers of pseudolocality. They preserve
all geometric inputs and the given flow duration, using the source theorem at
coefficient a/2 and a smaller universal spatial constant.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Pseudolocality

private theorem smaller_constant {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    0 < e * min 1 (a / 2) ∧ e * min 1 (a / 2) ≤ e ∧
      (e * min 1 (a / 2)) ^ 2 ≤ (a / 2) * e ^ 2 := by
  have hm0 : 0 < min 1 (a / 2) := lt_min (by norm_num) (by positivity)
  have hm1 := min_le_left (1 : ℝ) (a / 2)
  have hma := min_le_right (1 : ℝ) (a / 2)
  have hm2 : (min 1 (a / 2)) ^ 2 ≤ a / 2 := by nlinarith
  refine ⟨mul_pos he hm0, ?_, ?_⟩
  · nlinarith
  · simpa only [mul_pow, mul_comm] using mul_le_mul_of_nonneg_left hm2 (sq_nonneg e)

section Estimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Absorb the spatial error into half the time singularity, on a smaller ball. -/
theorem EstimatePlus.toZero {g : ℝ → SmoothRiemannianMetric I M} {p : M}
    {r ε e e' a : ℝ} (h : EstimatePlus g p r ε e (a / 2))
    (hr : 0 < r) (hε : 0 < ε) (he : 0 < e) (hεe' : ε ≤ e') (he'e : e' ≤ e)
    (hsmall : e' ^ 2 ≤ (a / 2) * e ^ 2) : EstimateZero g p r ε e' a := by
  intro t ht x hx
  have hx' : x ∈ riemannianBallOf (g t) p (e * r) :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he'e hr.le))
  have hεr : ε * r ≤ e' * r := mul_le_mul_of_nonneg_right hεe' hr.le
  have ht' : t ≤ (a / 2) * (e * r) ^ 2 := calc
    t ≤ (ε * r) ^ 2 := ht.2
    _ ≤ (e' * r) ^ 2 := by nlinarith [mul_pos hε hr]
    _ ≤ (a / 2) * (e * r) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]
  have hrec : 1 / (e * r) ^ 2 ≤ (a / 2) / t :=
    (div_le_div_iff₀ (sq_pos_of_pos (mul_pos he hr)) ht.1).2 (by simpa using ht')
  calc
    curvatureNorm (g t) x ≤ (a / 2) / t + 1 / (e * r) ^ 2 := h t ht x hx'
    _ ≤ (a / 2) / t + (a / 2) / t := add_le_add le_rfl hrec
    _ = a / t := by ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The P0 bound implies P+ with the same constants. -/
theorem EstimateZero.toPlus {g : ℝ → SmoothRiemannianMetric I M} {p : M}
    {r ε e a : ℝ} (h : EstimateZero g p r ε e a) : EstimatePlus g p r ε e a := by
  intro t ht x hx
  exact (h t ht x hx).trans (le_add_of_nonneg_right (by positivity))
end Estimates

/-- Complete P+ at a/2 yields the complete P0 formulation at a. The main P+
producer remains a separate, open theorem. -/
theorem completePseudolocalityZero_of_plus {n : ℕ} {a : ℝ} (ha : 0 < a)
    (h : CompletePseudolocalityPlus.{u} n (a / 2)) : CompletePseudolocalityZero.{u} n a := by
  obtain ⟨δ, e, hδ, hδ1, he, he1, h⟩ := h
  obtain ⟨hm0, hme, hm2⟩ := smaller_constant ha he
  refine ⟨δ, e * min 1 (a / 2), hδ, hδ1, hm0, hme.trans he1, ?_⟩
  intro M _ _ _ _ _ _ g p r ε hr hε hεe hg hc hb hi
  exact (h M g p r ε hr hε (hεe.trans hme) hg hc hb hi).toZero
    hr hε he hεe hme hm2

/-- Closed P+ at a/2 yields the closed P0 formulation at a. -/
theorem closedPseudolocalityZero_of_plus {n : ℕ} {a : ℝ} (ha : 0 < a)
    (h : ClosedPseudolocalityPlus.{u} n (a / 2)) : ClosedPseudolocalityZero.{u} n a := by
  obtain ⟨δ, e, hδ, hδ1, he, he1, h⟩ := h
  obtain ⟨hm0, hme, hm2⟩ := smaller_constant ha he
  refine ⟨δ, e * min 1 (a / 2), hδ, hδ1, hm0, hme.trans he1, ?_⟩
  intro M _ _ _ _ _ _ g p r ε hr hε hεe hg hi
  exact (h M g p r ε hr hε (hεe.trans hme) hg hi).toZero hr hε he hεe hme hm2

/-- Complete P0 implies complete P+ at the same coefficient and constants. -/
theorem completePseudolocalityPlus_of_zero {n : ℕ} {a : ℝ}
    (h : CompletePseudolocalityZero.{u} n a) : CompletePseudolocalityPlus.{u} n a := by
  obtain ⟨δ, e, hδ, hδ1, he, he1, h⟩ := h
  refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
  intro M _ _ _ _ _ _ g p r ε hr hε hεe hg hc hb hi
  exact (h M g p r ε hr hε hεe hg hc hb hi).toPlus

/-- Closed P0 implies closed P+ at the same coefficient and constants. -/
theorem closedPseudolocalityPlus_of_zero {n : ℕ} {a : ℝ}
    (h : ClosedPseudolocalityZero.{u} n a) : ClosedPseudolocalityPlus.{u} n a := by
  obtain ⟨δ, e, hδ, hδ1, he, he1, h⟩ := h
  refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
  intro M _ _ _ _ _ _ g p r ε hr hε hεe hg hi
  exact (h M g p r ε hr hε hεe hg hi).toPlus

end RicciFlow.Pseudolocality
