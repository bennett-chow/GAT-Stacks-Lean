/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPairMoment
import RicciFlow.Bamler.Entropy.NashCenter
import Mathlib.Tactic.LinearCombination

/-! # A prior pair Gaussian controls actual column-level transport moments

The prior envelope is used only at the genuine intermediate time. The outer
column levels, entropy reference, probabilities, metrics, and kernel stay fixed.
The point-distance hypotheses are closed inequalities, so compact closure
minimizers from open localization balls can be used directly.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual outer pair amplitude plus two physical root-moment squares is
controlled by the prior pair prefactor and the original-reference entropy.
No independent entropy oscillation, energy or moment bound is assumed. -/
theorem actual_kernel_pair_level_log_moment_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (x z y₁ y₂ v₁ v₂ : M) (hz : IsHnCenter S.family.metric K x t r z)
    {R Q Z : ℝ} (hQ : 0 < Q) (hZ : 0 < Z)
    (hd₁ : (riemannianEDistOf (S.family.metric r) z v₁).toReal ≤ R)
    (hd₂ : (riemannianEDistOf (S.family.metric r) z v₂).toReal ≤ R)
    (hlev₁ : K x t y₁ s / 2 ≤ K v₁ r y₁ s)
    (hlev₂ : K x t y₂ s / 2 ≤ K v₂ r y₂ s)
    (hprior : ∀ v u w : M, K v r u s * K v r w s ≤
      Z * Real.exp (-2 * pointedNashEntropy S.family.metric K s r v) *
        (r - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) u w).toReal ^ 2 /
          (Q * (r - s)))) :
    Real.log (K x t y₁ s * K x t y₂ s) +
      ((∫ w, (riemannianEDistOf (S.family.metric s) y₁ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₁ s) +
      (∫ w, (riemannianEDistOf (S.family.metric s) y₂ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₂ s)) / (Q * (r - s)) ≤
      2 * Real.log Z + 2 * Real.log 2 -
      (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * (r - s)) -
      2 * pointedNashEntropy S.family.metric K s t x +
      2 * Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + R) +
      (Module.finrank ℝ E : ℝ) +
      2 * (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi) := by
  let ρ := r - s
  let n : ℝ := Module.finrank ℝ E
  let Nt := pointedNashEntropy S.family.metric K s t x
  let Cn := n / 2 + n * Real.log (4 * Real.pi)
  let Osc := Real.sqrt (n / (2 * ρ) - Rmin) *
    (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + R)
  let B := Real.log Z - n / 2 * Real.log (4 * Real.pi * ρ) - Nt + Osc + Cn
  have hρ : 0 < ρ := sub_pos.mpr hsr
  have hpoint (v y : M) (hlev : K x t y s / 2 ≤ K v r y s)
      (hd : (riemannianEDistOf (S.family.metric r) z v).toReal ≤ R) :
      (∫ w, (riemannianEDistOf (S.family.metric s) y w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v s) / (Q * ρ) +
      Real.log (K x t y s / 2) ≤ B := by
    let Mv := ∫ w, (riemannianEDistOf (S.family.metric s) y w).toReal ^ 2
      ∂conjugateKernelMeasure S.family.metric K r v s
    let Fi := kernelPotential S.family.metric K s r v y
    let Ni := pointedNashEntropy S.family.metric K s r v
    have hM := actual_kernel_second_moment_le_of_pair_gaussian hK has hsr (hrt.trans htb)
      v y hQ hZ (hprior v y)
    have hM' : Mv ≤ Q * ρ * (Real.log Z + Fi - Ni + Cn) := by
      simpa only [Mv, Fi, Ni, Cn, n, ρ, add_assoc] using hM
    have hDiv : Mv / (Q * ρ) ≤ Real.log Z + Fi - Ni + Cn :=
      (div_le_iff₀ (mul_pos hQ hρ)).mpr (by simpa only [mul_comm] using hM')
    have hKa := hK.positive s t has (hsr.trans_le hrt) htb x y
    have hlog := Real.log_le_log (div_pos hKa (by norm_num : (0 : ℝ) < 2)) hlev
    have hF : Fi + Real.log (K x t y s / 2) ≤
        -n / 2 * Real.log (4 * Real.pi * ρ) := by
      change -Real.log (K v r y s) - n / 2 * Real.log (4 * Real.pi * ρ) +
        Real.log (K x t y s / 2) ≤ _
      linear_combination hlog
    have hN : Nt - Ni ≤ Osc := by
      have hh := pointedNashEntropy_sub_le_of_isHnCenter S hS hK hg hflow hcarrier
        has hsr hrt htb hn Rmin hR hz v
      exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (Real.sqrt_nonneg _))
    change Mv / (Q * ρ) + Real.log (K x t y s / 2) ≤ B
    dsimp only [B]
    linear_combination hDiv + hF + hN
  have h₁ := hpoint v₁ y₁ hlev₁ hd₁
  have h₂ := hpoint v₂ y₂ hlev₂ hd₂
  have ha₁ := hK.positive s t has (hsr.trans_le hrt) htb x y₁
  have ha₂ := hK.positive s t has (hsr.trans_le hrt) htb x y₂
  rw [Real.log_div ha₁.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h₁
  rw [Real.log_div ha₂.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h₂
  have hh : Real.log (K x t y₁ s * K x t y₂ s) +
      ((∫ w, (riemannianEDistOf (S.family.metric s) y₁ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₁ s) +
      (∫ w, (riemannianEDistOf (S.family.metric s) y₂ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₂ s)) / (Q * ρ) ≤
        2 * B + 2 * Real.log 2 := by
    rw [Real.log_mul ha₁.ne' ha₂.ne', add_div]
    linear_combination h₁ + h₂
  convert hh using 1
  dsimp only [B, Cn, Nt, Osc, n, ρ]
  ring

end RicciFlow.VolumeDichotomy
