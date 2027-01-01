/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentPairs
import HarmonicMaps.Analysis.Sobolev.SobolevCompactnessBall
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.MeasureTheory.Affine

/-!
# The same specified tangent pair retains the original closed target

Source: Chow--Jiang--Naber, Chapter1 `d:tangent_pair`, complete working
book V209. The original sequence, weak limit and defect are retained. No stationarity or
target compactness is needed for this conclusion about a specified pair.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Every already specified literal tangent pair at an interior point has
its map in the original closed target almost everywhere. -/
theorem IsTangentPairAt.ae_mem_closed
    {u v : E → T} {ν : Measure E} {b : E} (hpair : IsTangentPairAt u b v ν)
    {Ω : Set E} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball b ρ ⊆ Ω)
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∀ᵐ x ∂volume, v x ∈ K := by
  obtain ⟨_hnreg, _hnfin, r, hr, hlim, _μ, _hmreg, _hmfin, hlocal⟩ := hpair
  have hloc (j : ℕ) : ∀ᵐ x ∂volume.restrict (ball (0 : E) ((j : ℝ) + 1)),
      v x ∈ K := by
    obtain ⟨N, hv, htail, hvalue, hgrad, _henergy⟩ := hlocal j
    have hsmall : ∀ᶠ i in atTop, r (i + N) * ((j : ℝ) + 1) ≤ ρ := by
      have ht : Tendsto (fun i => r (i + N) * ((j : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, zero_mul] using!
          (hlim.comp (tendsto_add_atTop_nat N)).mul_const ((j : ℝ) + 1)
      exact ((tendsto_order.mp ht).2 ρ hρ).mono fun _ hi => hi.le
    obtain ⟨M, hM⟩ := eventually_atTop.mp hsmall
    have htarget (i : ℕ) : ∀ᵐ x ∂volume.restrict
        (ball (0 : E) ((j : ℝ) + 1)), u (b + r (i + M + N) • x) ∈ K := by
      have hpre : ball (0 : E) ((j : ℝ) + 1) ⊆
          (fun x => b + r (i + M + N) • x) ⁻¹' Ω :=
        ball_subset_blowup_domain b hball (hr _) (hM (i + M) (by omega))
      exact ((quasiMeasurePreserving_add_smul_restrict volume b (hr _).ne' Ω).ae
        himage).filter_mono (ae_mono (Measure.restrict_mono_set volume hpre))
    exact ae_mem_closed_of_weakH1_limit_ball 0 (by positivity)
      (fun i => htail (i + M)) hv
      (fun F => (hvalue F).comp (tendsto_add_atTop_nat M))
      (fun a F => (hgrad a F).comp (tendsto_add_atTop_nat M)) hK htarget
  have hcover : (⋃ j : ℕ, ball (0 : E) ((j : ℝ) + 1)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    refine ⟨j, ?_⟩
    simpa only [mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
  rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcover,
    ae_restrict_iUnion_iff]
  exact hloc

end DeGiorgi
end
