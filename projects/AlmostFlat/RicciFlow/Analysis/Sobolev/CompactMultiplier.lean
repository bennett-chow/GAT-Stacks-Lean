/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local
/-!
# Local smooth multipliers on compactly supported Sobolev functions

A coefficient need only be smooth on the open domain when the Sobolev input
vanishes almost everywhere outside a compact subset of that domain. The proof
uses an actual smooth compact cutoff and the existing bounded multiplier theorem.
There is no global boundedness assumption on the original coefficient.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace DifferentialGeometry.Analysis.Sobolev.Euclidean
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A smooth local coefficient preserves the Sobolev order of an a.e. compactly supported input. -/
theorem MemWkp.mul_contDiffOn_of_ae_zero_off_compact
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a f : E → ℝ} (ha : ContDiffOn ℝ ∞ a Ω) (hf : MemWkp k p f Ω)
    (hs : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → f x = 0) :
    MemWkp k p (fun x => a x * f x) Ω := by
  obtain ⟨χ, hχ, hc, hone, hsupport, _⟩ := Analysis.exists_bump_compact hK hΩ hKΩ
  have hb : ContDiff ℝ ∞ (fun x => χ x * a x) := by
    simpa only [smul_eq_mul] using Analysis.contDiff_cutoff_smul hΩ hχ hsupport ha
  have hbc : HasCompactSupport (fun x => χ x * a x) := hc.mul_right
  obtain ⟨C, _, hC⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hb hbc k
  have hm := MemWkp.smul_smooth_bounded k hp hΩ hb (fun j hj x _ => hC x j hj) hf
  apply (MemWkp_congr_ae hp hΩ ?_).mp hm
  filter_upwards [hs] with x hx
  by_cases h : x ∈ K
  · simp only [hone.self_of_nhdsSet h, Pi.one_apply, one_mul]
  · simp only [hx h, mul_zero]
end DifferentialGeometry.Analysis.Sobolev.Euclidean
