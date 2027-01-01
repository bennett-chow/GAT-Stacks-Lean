/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.CombinationSliceEnergy
import RicciFlow.Bamler.Structure.StrongSplittingGradientEnergy
import RicciFlow.Bamler.Structure.SplittingGramNormalizerFamily

/-! # Old-time energy transferred from an actual strong scale

For at most two coordinates the actual strong-map slice estimate, together
with the Euclidean norm of a relative matrix, supplies the exact constant
10 in the old-time energy premise of the transformation estimates.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] in
/-- Matrix multiplication is literal composition on the same original
caloric coordinates, with no change of pole, source, time or kernel. -/
theorem splittingLinearAction_mul {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ → M → ℝ) :
    splittingLinearAction (A * B) y =
      splittingLinearAction A (splittingLinearAction B y) := by
  classical
  funext i t x
  simp only [splittingLinearAction, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- At the physical age r², an actual strong pair transfers the required
old-time energy to every relative matrix row. The relative squared norm
budget is numerical; no energy bound on the resulting row is supplied. -/
theorem IsStrongSplittingMap.relative_matrix_slice_energy_lt
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T η r : ℝ} {p : M} {k : ℕ}
    {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T η r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T η r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T η r) (splittingEnd T η r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T η r) (splittingEnd T η r) ⊆ J.carrier)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 10)) (hr : 0 < r) (hk : k ≤ 2)
    (A : Matrix (Fin k) (Fin k) ℝ) (V : ℝ) (hV : 0 < V)
    (hA : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ ^ 2 ≤ 2 * V)
    (i : Fin k) :
    (∫ x, normGradSqFun (S.base.metric (T - r ^ 2))
      (splittingLinearAction A y i (T - r ^ 2)) x
      ∂conjugateKernelMeasure S.base.metric K T p (T - r ^ 2)) < 10 * V := by
  have hη1 : η < 1 := hη.2.trans_lt (by norm_num)
  have hinv : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
  have hinv10 : 10 ≤ η⁻¹ := by
    have hh := inv_anti₀ hη.1 hη.2
    norm_num at hh
    exact hh
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht : T - r ^ 2 ∈ Ioo (splittingStart T η r) (splittingEnd T η r) := by
    constructor <;> dsimp only [splittingStart, splittingEnd]
    · simpa only [one_mul] using sub_lt_sub_left (mul_lt_mul_of_pos_right hinv hr2) T
    · simpa only [one_mul] using sub_lt_sub_left (mul_lt_mul_of_pos_right hη1 hr2) T
  let ν := conjugateKernelMeasure S.base.metric K T p (T - r ^ 2)
  have : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (ha.trans ht.1.le) (by linarith only [hr2]) hTb p
  have hys (j : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y j (T - r ^ 2)) :=
    splitting_component_contMDiff (hy.smooth j) (Ioo_subset_Icc_self ht)
  have henergy (j : Fin k) :
      (∫ x, normGradSqFun (S.base.metric (T - r ^ 2)) (y j (T - r ^ 2)) x ∂ν) ≤
        10 / 9 := by
    have hh := (hy.gradient_energy_bounds hS hK hg ha hTb hflow hcarrier
      ⟨hη.1, hη1⟩ hr ht j).2
    have hden : T - r ^ 2 - splittingStart T η r = (η⁻¹ - 1) * r ^ 2 := by
      dsimp only [splittingStart]; ring
    have hratio : η * r ^ 2 / (T - r ^ 2 - splittingStart T η r) =
        η / (η⁻¹ - 1) := by
      rw [hden, mul_div_mul_right _ _ hr2.ne']
    rw [hratio] at hh
    have he : η / (η⁻¹ - 1) ≤ 1 / 9 := by
      apply (div_le_iff₀ (sub_pos.mpr hinv)).mpr
      linarith only [hη.2, hinv10]
    exact hh.trans (by linarith only [he])
  have hb := integral_normGradSq_matrix_combination_le (S.base.metric (T - r ^ 2)) ν
    (fun j => y j (T - r ^ 2)) hys A i henergy
  have heq : (∑ j, A i j • y j (T - r ^ 2)) =
      splittingLinearAction A y i (T - r ^ 2) := by
    funext x
    simp [splittingLinearAction]
  rw [heq] at hb
  have hkreal : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 : (k : ℝ) ^ 2 ≤ 4 := by nlinarith only [hkreal, hk0]
  have hn0 := sq_nonneg ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖
  have hnum := mul_le_mul hk2 hA hn0 (by norm_num : (0 : ℝ) ≤ 4)
  have hnum' := mul_le_mul_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 10 / 9)
  exact hb.trans_lt (by nlinarith only [hnum', hV])
end RicciFlow.Bamler.Structure
