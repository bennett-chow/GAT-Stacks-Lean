/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingMeanBound
import RicciFlow.Bamler.Structure.StrongSplittingSecondTimeMoments
import RicciFlow.Bamler.Structure.StrongSplittingLaplacianEnergy

/-! # Explicit time bound for the actual radial-pairing mean

Substitute the actual Laplacian, coordinate and Gram time moments into the
accepted mean reduction preceding Bamler III `eq_nabq_nabyi_computation`.
The original epsilon band and the exact cubic radius degree are retained.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual absolute mean pairing has an explicit integrable cubic time bound. -/
theorem IsStrongSplittingMap.almostRadial_pairing_mean_quantitative_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 2)) ^ 2 / 32) (i : Fin k) :
    let g := S.base.metric
    let F := fun t => |∫ x, (g t).inner x
      (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
      (gradientFun (g t) (y i t) x) ∂conjugateKernelMeasure g K T p t|
    let B := Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (4 * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ) / ε ^ 2 +
          4 * (k : ℝ) * Real.sqrt (B / ε) / ε) * r ^ 3 := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun t => |∫ x, (g t).inner x
    (gradientFun (g t) (almostRadialPotential g K T r p y t) x)
    (gradientFun (g t) (y i t) x) ∂ν t|
  let B := Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹
  let Y := fun j => ∫ t in s..d, ∫ x, y j t x ^ 2 ∂ν t
  let G := fun j => ∫ t in s..d, ∫ x,
    ((g t).inner x (gradientFun (g t) (y j t) x)
      (gradientFun (g t) (y i t) x) - (if j = i then 1 else 0)) ^ 2 ∂ν t
  let L := ∫ t in s..d, ∫ x, |laplacian (LeviCivita (g t)) (g t) (y i t) x| ∂ν t
  have hη0 : 0 < min ε (1 / 2) := lt_min hε.1 (by norm_num)
  have hη1 : min ε (1 / 2) < 1 := (min_le_left _ _).trans_lt hε.2
  have hηsq : (min ε (1 / 2)) ^ 2 ≤ min ε (1 / 2) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδεhalf : δ ≤ ε / 2 := by
    linarith only [hsmall, hηsq, min_le_left ε (1 / 2), hε.1]
  have hδε : δ ≤ ε := by linarith only [hδεhalf, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε.2
  have hm := hy.almostRadial_pairing_mean_integrable_and_le hK hg ha hTb hδ hε hδε hr i
  change IntegrableOn F (Icc s d) ∧
    (∫ t in s..d, F t) ≤ (4 * r ^ 2 / ε) * L + 2 * ∑ j, Real.sqrt (Y j) * Real.sqrt (G j)
    at hm
  have hL := hy.abs_laplacian_integrable_and_le hS hK hg ha hTb
    ((Ioo_subset_Ioo le_rfl (splitting_time_order (T := T) hδ hδ1 hr).2.le).trans hflow)
    hcarrier hδ hε hδεhalf hr i
  have hY (j : Fin k) : Y j ≤ 4 * r ^ 4 / ε ^ 2 :=
    (hy.coordinate_second_time_moment_integrable_and_le hS hK hg ha hTb hflow hcarrier
      hδ hε hr hsmall j).2
  have hG (j : Fin k) : G j ≤ B * r ^ 2 / ε :=
    (hy.gram_second_time_moment_integrable_and_le hS hK hg ha hTb hflow hcarrier
      hδ hε hr hsmall j i).2
  have hrootY : Real.sqrt (4 * r ^ 4 / ε ^ 2) = 2 * r ^ 2 / ε := by
    rw [show 4 * r ^ 4 / ε ^ 2 = (2 * r ^ 2 / ε) ^ 2 by ring]
    exact Real.sqrt_sq
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg r)) hε.1.le)
  have hrootG : Real.sqrt (B * r ^ 2 / ε) = r * Real.sqrt (B / ε) := by
    rw [show B * r ^ 2 / ε = r ^ 2 * (B / ε) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hp (j : Fin k) : Real.sqrt (Y j) * Real.sqrt (G j) ≤
      2 * r ^ 3 * Real.sqrt (B / ε) / ε := by
    calc
      _ ≤ Real.sqrt (4 * r ^ 4 / ε ^ 2) * Real.sqrt (B * r ^ 2 / ε) :=
        mul_le_mul (Real.sqrt_le_sqrt (hY j)) (Real.sqrt_le_sqrt (hG j))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (2 * r ^ 2 / ε) * (r * Real.sqrt (B / ε)) := by rw [hrootY, hrootG]
      _ = _ := by ring
  have hsum : (∑ j : Fin k, Real.sqrt (Y j) * Real.sqrt (G j)) ≤
      (k : ℝ) * (2 * r ^ 3 * Real.sqrt (B / ε) / ε) := by
    calc
      _ ≤ ∑ _j : Fin k, 2 * r ^ 3 * Real.sqrt (B / ε) / ε :=
        Finset.sum_le_sum (fun j _ => hp j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfirst := mul_le_mul_of_nonneg_left hL.2
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg r)) hε.1.le)
  change IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤
    (4 * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ) / ε ^ 2 +
      4 * (k : ℝ) * Real.sqrt (B / ε) / ε) * r ^ 3
  refine ⟨hm.1, hm.2.trans ?_⟩
  calc
    _ ≤ (4 * r ^ 2 / ε) * (r * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ) / ε) +
        2 * ((k : ℝ) * (2 * r ^ 3 * Real.sqrt (B / ε) / ε)) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by ring

end RicciFlow.Bamler.Structure
