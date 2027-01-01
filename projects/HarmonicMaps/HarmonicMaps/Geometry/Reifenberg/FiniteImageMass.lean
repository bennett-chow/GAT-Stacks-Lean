/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineImageMass
import HarmonicMaps.Geometry.Reifenberg.FiniteImages
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Geometry.JonesBeta

/-!
# Local and all-ball spherical mass of each actual finite stage

Smoothness and properness give local finiteness with no graph-smallness premise.
Compactly supported displacement makes every finite map globally Lipschitz.
Under the existing graph budget, the inverse seed estimate gives one mass
coefficient for all balls at each fixed stage. It may grow with the stage.
Source: working2026-10-26-v79, Chapter6,
`l:reifenberg:finite_image_local_mass`, `l:reifenberg:finite_image_ball_mass`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Every actual finite image has finite spherical mass on compact ambient
sets. This uses only the actual finite-map smoothness and properness, so no
smallness or finite-coherence-integral hypothesis is required. There is no
asserted uniform mass constant as the stage varies. -/
theorem finiteImage_sphericalHausdorffMeasure_inter_lt_top
    (n : ℕ) {K : Set E} (hK : IsCompact K) :
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (d.finiteImage hF n ∩ K) < ∞ := by
  let P := L 0 ((c 0 + 2) / 2)
  obtain ⟨hs1, hcs, hs2, a, ha, _haBall⟩ := hF.seed_scale_properties
  let : Nonempty P := ⟨⟨a, ha⟩⟩
  have hdim : Module.finrank ℝ P.direction = k :=
    (hF.dimension 0 (mem_ball_self (by norm_num)) _ (by linarith only [hs1])
      hcs.le hs2.le).2
  have h := P.sphericalHausdorffMeasure_image_inter_lt_top_of_contDiff_of_isProperMap
    ((d.finiteMap_contDiff hF n).of_le (by norm_num))
    (d.finiteMap_isProperMap hF n) hK
  simpa only [finiteImage, P, hdim] using h

/-- Actual spatial beta planes exist on every bounded ball of every finite
construction stage, even at zero beta. The required finite local mass is
proved from that construction, not supplied as an input. -/
theorem finiteImage_exists_affineSubspace_jonesBetaSq_eq
    (n : ℕ) (x : E) (r : ℝ) :
    let μ := (Measure.sphericalHausdorffMeasure k : Measure E).restrict
      (d.finiteImage hF n)
    ∃ P : AffineSubspace ℝ E, (P : Set E).Nonempty ∧
      Module.finrank ℝ P.direction = k ∧
      (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
        (∫⁻ y in ball x r, ENNReal.ofReal (infDist y (P : Set E) ^ 2) ∂μ) =
        μ.jonesBetaSq k x r := by
  let μ := (Measure.sphericalHausdorffMeasure k : Measure E).restrict
    (d.finiteImage hF n)
  change ∃ P : AffineSubspace ℝ E, _
  have hfinite : μ (ball x r) ≠ ∞ := by
    have h := d.finiteImage_sphericalHausdorffMeasure_inter_lt_top hF n
      (isCompact_closedBall x r)
    have hsub : d.finiteImage hF n ∩ ball x r ⊆
        d.finiteImage hF n ∩ closedBall x r :=
      inter_subset_inter_right _ ball_subset_closedBall
    have hb := (measure_mono hsub).trans_lt h
    simpa only [μ, Measure.restrict_apply measurableSet_ball, inter_comm] using hb.ne
  have hk : k ≤ Module.finrank ℝ E := by
    obtain ⟨hs1, hcs, hs2, _⟩ := hF.seed_scale_properties
    have hdim := (hF.dimension 0 (mem_ball_self (by norm_num)) _
      (by linarith only [hs1]) hcs.le hs2.le).2
    rw [← hdim]
    exact Submodule.finrank_le _
  exact μ.exists_affineSubspace_jonesBetaSq_eq k x r hk hfinite

end Reifenberg.CutoffData
end

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Each actual finite ambient map is globally Lipschitz. This uses smoothness
and its proved exterior identity, without graph-smallness or a mass premise.
No uniform bound on the resulting constants is asserted. -/
theorem finiteMap_exists_lipschitzWith (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (d.finiteMap hF n) := by
  let f : E → E := fun x => d.finiteMap hF n x - x
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 2)
    intro x hx
    by_contra hxB
    have hnorm : 2 ≤ ‖x‖ := by
      have hn : ¬ ‖x‖ ≤ 2 := by
        simpa only [mem_closedBall, dist_zero_right] using hxB
      exact (lt_of_not_ge hn).le
    exact hx (sub_eq_zero.mpr (d.finiteMap_eq_self_of_two_le_norm hF n hnorm))
  have hf : ContDiff ℝ 1 f :=
    ((d.finiteMap_contDiff hF n).of_le (by norm_num)).sub contDiff_id
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  refine ⟨1 + K, ?_⟩
  have h := LipschitzWith.id.add hK
  have heq : (fun x : E => x + f x) = d.finiteMap hF n := by
    funext x
    dsimp only [f]
    abel
  simpa only [id_eq, heq] using h

variable [MeasurableSpace E] [BorelSpace E]

/-- One actual finite stage has a rough upper bound on every ambient ball.
The coefficient is explicit in its produced global Lipschitz constant and
the checked inverse seed constant `2^n`. It may grow with the stage. -/
theorem finiteImage_exists_all_ball_mass_bound
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (d.finiteMap hF n) ∧
      ∀ x : E, ∀ r : ℝ, 0 < r →
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (d.finiteImage hF n ∩ ball x r) ≤
            ((2 * K * 2 ^ n : ℝ≥0) : ℝ≥0∞) ^ k * ENNReal.ofReal r ^ k := by
  obtain ⟨K, hK⟩ := d.finiteMap_exists_lipschitzWith hF n
  refine ⟨K, hK, ?_⟩
  intro x r hr
  let P := L 0 ((c 0 + 2) / 2)
  obtain ⟨hs1, hcs, hs2, _⟩ := hF.seed_scale_properties
  have hdim : Module.finrank ℝ P.direction = k :=
    (hF.dimension 0 (mem_ball_self (by norm_num)) _ (by linarith only [hs1])
      hcs.le hs2.le).2
  have h := P.sphericalHausdorffMeasure_image_inter_ball_le_of_lipschitz_antilipschitz
    (C := 2 ^ n) (by positivity) hK.lipschitzOnWith
    (d.finiteMap_antilipschitz_seed hF hsmall n) x hr
  simpa only [finiteImage, P, hdim] using h

end Reifenberg.CutoffData
end
