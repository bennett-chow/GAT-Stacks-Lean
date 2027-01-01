/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density

/-! Actual Sobolev membership of smooth functions on relatively compact subdomains. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace DifferentialGeometry.Analysis.Sobolev.Euclidean
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Interior smoothness supplies all finite Sobolev orders on a relatively
compact open subdomain, without derivative bounds at the original boundary. -/
theorem memWkp_of_contDiffOn_of_isCompact_closure
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) : MemWkp k p f U := by
  obtain ⟨χ, hχs, hχc, hχone, hχsupp, _⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hUc hΩ hUΩ
  have hFs : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * f x) := by
    simpa only [smul_eq_mul] using
      DifferentialGeometry.Analysis.contDiff_cutoff_smul hΩ hχs hχsupp hf
  have hFc : HasCompactSupport (fun x => χ x * f x) := by
    simpa only [Pi.mul_apply] using! hχc.mul_right (f' := f)
  have hFW := MemWkp_of_smooth_compactSupport isOpen_univ hFs hFc (subset_univ _) hp k
  have hFU := hFW.mono_set hp hU (subset_univ U)
  apply (MemWkp_congr_ae hp hU _).mp hFU
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  rw [hχone.self_of_nhdsSet (subset_closure hx), Pi.one_apply, one_mul]
end DifferentialGeometry.Analysis.Sobolev.Euclidean
