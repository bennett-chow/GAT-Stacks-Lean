/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialGradientMean
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Radial-gradient mean defect reduced to its actual scalar errors

The signed mean identity is decomposed before taking absolute values, as in
Bamler III `eq_nabq_8nk`. No trace, Gram or pairing budget is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual radial-gradient mean defect is controlled by the actual
Laplacian trace defect, diagonal Gram defects and weighted radial pairings. -/
theorem almostRadialPotential_gradient_mean_defect_abs_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (p : M) :
    let q := almostRadialPotential g K T r p y t
    let ν := conjugateKernelMeasure g K T p t
    let Q := fun i x => normGradSqFun (g t) (y i t) x
    let P := fun i x => (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) (y i t) x)
    |∫ x, normGradSqFun (g t) q x -
      8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν| ≤
      4 * (T - t) * (∫ x, |laplacian (LeviCivita (g t)) (g t) q x -
        2 * ((Module.finrank ℝ E : ℝ) - ∑ i : Fin k, Q i x)| ∂ν) +
      8 * (T - t) * ∑ i : Fin k, ∫ x, |Q i x - 1| ∂ν +
      2 * ∑ i : Fin k, ∫ x, |y i t x| * |P i x| ∂ν := by
  classical
  let q := almostRadialPotential g K T r p y t
  let ν := conjugateKernelMeasure g K T p t
  let Q := fun i x => normGradSqFun (g t) (y i t) x
  let P := fun i x => (g t).inner x (gradientFun (g t) q x) (gradientFun (g t) (y i t) x)
  let L := fun x => laplacian (LeviCivita (g t)) (g t) q x
  let D := fun x => L x - 2 * ((Module.finrank ℝ E : ℝ) - ∑ i : Fin k, Q i x)
  let G := fun i x => Q i x - 1
  let B := fun i x => y i t x * P i x
  let := hK.isProbabilityMeasure_conjugate ht.1 ht.2.le hTb p
  have hτ : 0 ≤ T - t := sub_nonneg.mpr ht.2.le
  have hf := kernelPotential_contMDiff hK ht.1 ht.2 hTb p
  have hq : ContMDiff I 𝓘(ℝ) ∞ q :=
    (contMDiff_const.mul (hf.sub contMDiff_const)).sub
      (contMDiff_finsetSum fun i _ => (hy i).pow 2)
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ (i : Fin k) : Continuous (Q i) := (normGradSqFun_contMDiff (g t) (hy i)).continuous
  have hLi : Integrable L ν := hi (contMDiff_laplacian_leviCivita (g t) hq).continuous
  have hQsum : Integrable (fun x => ∑ i : Fin k, Q i x) ν :=
    integrable_finsetSum Finset.univ (fun i _ => hi (hQ i))
  have hGmean (i : Fin k) : (∫ x, G i x ∂ν) = (∫ x, Q i x ∂ν) - 1 := by
    dsimp only [G]
    rw [integral_sub (hi (hQ i)) (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
  have hDmean : (∫ x, D x ∂ν) = (∫ x, L x ∂ν) -
      2 * ((Module.finrank ℝ E : ℝ) - ∑ i : Fin k, ∫ x, Q i x ∂ν) := by
    have hN : Integrable (fun _ : M => (Module.finrank ℝ E : ℝ)) ν := integrable_const _
    have hdiff : Integrable (fun x => (Module.finrank ℝ E : ℝ) - ∑ i : Fin k, Q i x) ν :=
      hN.sub hQsum
    dsimp only [D]
    rw [integral_sub hLi (hdiff.const_mul 2), integral_const_mul,
      integral_sub hN hQsum, integral_const, integral_finsetSum Finset.univ (fun i _ => hi (hQ i))]
    simp only [probReal_univ, one_smul]
  have he : (∫ x, normGradSqFun (g t) q x -
      8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν) =
      4 * (T - t) * (∫ x, D x ∂ν) - 8 * (T - t) * ∑ i, ∫ x, G i x ∂ν -
        2 * ∑ i, ∫ x, B i x ∂ν := by
    have hU : Integrable (fun x => normGradSqFun (g t) q x) ν :=
      hi (normGradSqFun_contMDiff (g t) hq).continuous
    have hc : Integrable (fun _ : M => 8 * (T - t) *
        ((Module.finrank ℝ E : ℝ) - (k : ℝ))) ν := integrable_const _
    rw [integral_sub hU hc, integral_const,
      almostRadialPotential_gradient_energy_mean_eq hK hTb ht hy r p, hDmean]
    simp only [probReal_univ, one_smul, hGmean, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hG : |∑ i : Fin k, ∫ x, G i x ∂ν| ≤ ∑ i : Fin k, ∫ x, |G i x| ∂ν :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => abs_integral_le_integral_abs))
  have hB : |∑ i : Fin k, ∫ x, B i x ∂ν| ≤ ∑ i : Fin k, ∫ x, |y i t x| * |P i x| ∂ν := by
    simpa only [B, abs_mul] using (Finset.abs_sum_le_sum_abs
      (fun i => ∫ x, B i x ∂ν) Finset.univ).trans
      (Finset.sum_le_sum (fun i _ => abs_integral_le_integral_abs))
  change |∫ x, normGradSqFun (g t) q x -
    8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν| ≤ _
  rw [he]
  have hb := (abs_sub (4 * (T - t) * (∫ x, D x ∂ν) -
    8 * (T - t) * ∑ i, ∫ x, G i x ∂ν) (2 * ∑ i, ∫ x, B i x ∂ν)).trans
    (add_le_add (abs_sub _ _) le_rfl)
  simp only [abs_mul, abs_of_nonneg hτ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
  exact hb.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity))
      (mul_le_mul_of_nonneg_left hG (by positivity)))
    (mul_le_mul_of_nonneg_left hB (by norm_num)))

end RicciFlow.Bamler.Structure
