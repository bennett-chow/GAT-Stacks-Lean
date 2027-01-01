/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Mollification
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import HarmonicMaps.MeasureTheory.LpRepresentatives

/-!
# One smooth approximation retaining all original weak derivatives

Choose one summable subsequence in the finite product of the value and all
coordinate derivative L2 spaces. Every direction then retains the same sequence.

Source: Chapter3 V144, `e:minimizing:summable_graph_increments`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A single actual smooth compact approximation has summable L2 increments
simultaneously for its values and every original stored weak derivative.
Its literal measurable pointwise limit represents the original map. -/
theorem MemW1pWitness.exists_summable_smooth_sequence
    {u : E → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u) :
    ∃ v : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ HasCompactSupport (v n)) ∧
      (∀ n, MemLp (v n) 2 (volume : Measure E)) ∧
      ((∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E)) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E)) atTop (𝓝 0) ∧
      (∀ i : Fin d,
        ((∑' n, eLpNorm (fun x =>
          fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
            fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
          (volume : Measure E)) ≠ ∞) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (v n) x (EuclideanSpace.single i 1) - hu.weakGrad x i) 2
          (volume : Measure E)) atTop (𝓝 0)) ∧
      StronglyMeasurable (fun x => limUnder atTop (fun n => v n x)) ∧
      (fun x => limUnder atTop (fun n => v n x)) =ᵐ[volume] u := by
  classical
  have hum : MemLp u 2 (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hug (i : Fin d) : MemLp (fun x => hu.weakGrad x i) 2
      (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp i
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let w : ℕ → E → ℝ := fun n => mollifyEps (hε n) u
  have hw (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (w n) :=
    mollifyEps_contDiff (hε n) (hum.locallyIntegrable (by norm_num))
  have hwc (n : ℕ) : HasCompactSupport (w n) :=
    mollifyEps_hasCompactSupport (hε n) hucpt
  have hwm (n : ℕ) : MemLp (w n) 2 (volume : Measure E) :=
    (hw n).continuous.memLp_of_hasCompactSupport (hwc n)
  let G : ℕ → Fin d → E → ℝ := fun n i x =>
    fderiv ℝ (w n) x (EuclideanSpace.single i 1)
  have hGm (n : ℕ) (i : Fin d) : MemLp (G n i) 2 (volume : Measure E) := by
    have hc : Continuous (G n i) :=
      ((hw n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport ((hwc n).fderiv_apply (𝕜 := ℝ) _)
  let F : ℕ → Option (Fin d) → Lp ℝ 2 (volume : Measure E) := fun n j =>
    match j with
    | none => (hwm n).toLp (w n)
    | some i => (hGm n i).toLp (G n i)
  let U : Option (Fin d) → Lp ℝ 2 (volume : Measure E) := fun j =>
    match j with
    | none => hum.toLp u
    | some i => (hug i).toLp (fun x => hu.weakGrad x i)
  have hF : Tendsto F atTop (𝓝 U) := by
    apply tendsto_pi_nhds.mpr
    intro j
    cases j with
    | none =>
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hwm u hum).mpr
      exact tendsto_eLpNorm_mollifyEps_sub_of_memLp hum hε hεlim
    | some i =>
      apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (fun n => G n i) (fun n => hGm n i) (fun x => hu.weakGrad x i) (hug i)).mpr
      exact tendsto_eLpNorm_partial_mollifyEps_sub_weakGrad hu hε hεlim i
  obtain ⟨σ, hσ, hsum⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq F
    hF.cauchySeq
  have hsumF (j : Option (Fin d)) :
      (∑' n, ‖F (σ (n + 1)) j - F (σ n) j‖ₑ) ≠ ∞ := by
    apply tsum_enorm_ne_top_iff_summable_norm.mpr
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hsum
    intro n
    rw [dist_eq_norm]
    exact norm_le_pi_norm (F (σ (n + 1)) - F (σ n)) j
  let v : ℕ → E → ℝ := fun n => w (σ n)
  have hvm (n : ℕ) : MemLp (v n) 2 (volume : Measure E) := hwm (σ n)
  have hvsum : (∑' n, eLpNorm (v (n + 1) - v n) 2
      (volume : Measure E)) ≠ ∞ := by
    have heq (n : ℕ) : ‖F (σ (n + 1)) none - F (σ n) none‖ₑ =
        eLpNorm (v (n + 1) - v n) 2 (volume : Measure E) := by
      rw [Lp.enorm_def]
      apply eLpNorm_congr_ae
      exact (Lp.coeFn_sub _ _).trans
        ((hwm (σ (n + 1))).coeFn_toLp.sub (hwm (σ n)).coeFn_toLp)
    simpa only [heq] using hsumF none
  have hvlim : Tendsto (fun n => eLpNorm (v n - u) 2
      (volume : Measure E)) atTop (𝓝 0) :=
    (tendsto_eLpNorm_mollifyEps_sub_of_memLp hum hε hεlim).comp hσ.tendsto_atTop
  refine ⟨v, fun n => ⟨hw (σ n), hwc (σ n)⟩, hvm, hvsum, hvlim, ?_, ?_, ?_⟩
  · intro i
    constructor
    · have heq (n : ℕ) : ‖F (σ (n + 1)) (some i) - F (σ n) (some i)‖ₑ =
          eLpNorm (fun x =>
            fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
              fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
            (volume : Measure E) := by
        rw [Lp.enorm_def]
        apply eLpNorm_congr_ae
        exact (Lp.coeFn_sub _ _).trans
          ((hGm (σ (n + 1)) i).coeFn_toLp.sub (hGm (σ n) i).coeFn_toLp)
      simpa only [heq] using hsumF (some i)
    · exact (tendsto_eLpNorm_partial_mollifyEps_sub_weakGrad hu hε hεlim i).comp
        hσ.tendsto_atTop
  · exact StronglyMeasurable.limUnder fun n => (hw (σ n)).continuous.stronglyMeasurable
  · exact limUnder_ae_eq_of_summable_eLpNorm_sub (by norm_num) hvm hum hvsum hvlim

end DeGiorgi
end
