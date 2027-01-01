/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffinePlaneL2Comparison
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Plane comparison from bilateral approximation and actual lower masses

An exact quarter-scale orthonormal simplex in a reference plane supplies a
separated frame. Bilateral approximation and lower masses at actual carrier
points supply its sampling masses inside the original comparison ball.
The same measure enters the lower bounds and finite extended fit; no local
finiteness, closedness or measurability of the carrier is assumed. Rank zero
and zero error are included. Source: working2026-10-26-v78, Chapter6,
`c:reifenberg:bilateral_L2_comparison`.
-/

open Set Metric MeasureTheory EuclideanGeometry
open scoped ENNReal

noncomputable section

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_quarter_simplex
    (L : AffineSubspace ℝ E) {k : ℕ}
    (hdim : Module.finrank ℝ L.direction = k)
    {x q : E} {s : ℝ} (hs : 0 < s) (hq : q ∈ L)
    (hqx : dist q x < s / 8) :
    ∃ b : Fin k → E,
      (∀ i, b i ∈ (L : Set E) ∩ ball x (s / 2)) ∧
      (∀ i, (1 / 4 : ℝ) * s ≤ infDist (b i - q)
        (Submodule.span ℝ ((fun j => b j - q) '' Iio i) : Set E)) := by
  classical
  let e : OrthonormalBasis (Fin k) ℝ L.direction :=
    (stdOrthonormalBasis ℝ L.direction).reindex (finCongr hdim)
  let v : Fin k → E := fun i => (s / 4) • (e i : E)
  let b : Fin k → E := fun i => v i + q
  have hvnorm (i : Fin k) : ‖v i‖ = s / 4 := by
    change ‖(s / 4) • (e i : E)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      show ‖(e i : E)‖ = 1 from e.norm_eq_one i, mul_one]
  have hbq (i : Fin k) : b i - q = v i := by simp [b]
  refine ⟨b, ?_, ?_⟩
  · intro i
    constructor
    · exact vadd_mem_of_mem_direction (L.direction.smul_mem _ (e i).property) hq
    · apply mem_ball.mpr
      have hdist : dist (b i) q = s / 4 := by rw [dist_eq_norm, hbq, hvnorm]
      exact (dist_triangle (b i) q x).trans_lt (by
        rw [hdist]
        linarith only [hqx, hs])
  · intro i
    let W := Submodule.span ℝ (v '' Iio i)
    have hW : W ≤ (Submodule.span ℝ {v i})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      have hinner : inner ℝ (e i : E) (e j : E) = 0 :=
        e.inner_eq_zero (ne_of_gt hj)
      simp only [v, inner_smul_left, inner_smul_right, hinner, mul_zero]
    have hi : v i ∈ Wᗮ := by
      apply (W.mem_orthogonal' _).mpr
      intro z hz
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hW hz)
    have hzero : W.starProjection (v i) = 0 :=
      W.starProjection_apply_eq_zero_iff.mpr hi
    have heq : infDist (v i) (W : Set E) = s / 4 := by
      rw [← W.dist_starProjection_eq_infDist, hzero, dist_zero_right, hvnorm]
    simpa only [hbq, one_div, mul_comm (4 : ℝ)⁻¹ s, ← div_eq_mul_inv]
      using heq.ge

variable [MeasurableSpace E] [BorelSpace E]

/-- Bilateral approximation by a reference `k`-plane and lower mass on actual
carrier-centered interior balls supply all the frame hypotheses for spatial L2
comparison. The constants are chosen before the carrier, measure, planes, and
scale. No identification with a separately constructed plane family is claimed.

The lower-mass premise is required only for balls contained in the same ball
whose actual extended L2 cost occurs in the statement. The carrier itself may be
nonclosed and nonmeasurable. The actual integral upper bound includes zero error.
-/
theorem exists_constants_hausdorffEDist_inter_ball_le_of_lintegral_reifenberg
    (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (μ : Measure E) (S : Set E) (L P Q : AffineSubspace ℝ E)
        (_ : Module.finrank ℝ L.direction = k)
        (_ : Nonempty P) (_ : Nonempty Q)
        (_ : Module.finrank ℝ P.direction = k)
        (_ : Module.finrank ℝ Q.direction = k)
        (x : E) (s ℓ e : ℝ),
        0 < s → 0 < ℓ → 0 ≤ e → e ≤ ε₀ → x ∈ S →
        hausdorffEDist (S ∩ ball x s) ((L : Set E) ∩ ball x s) ≤
          ENNReal.ofReal (δ₀ * s) →
        (∀ z ∈ S ∩ ball x s, ∀ t : ℝ, 0 < t → ball z t ⊆ ball x s →
          ENNReal.ofReal (ℓ * t ^ k) ≤ μ (ball z t)) →
        (∫⁻ z in ball x s, ENNReal.ofReal (infDist z (P : Set E) ^ 2 +
          infDist z (Q : Set E) ^ 2) ∂μ) ≤
          ENNReal.ofReal (ℓ * e ^ 2 * s ^ (k + 2)) →
        ((P : Set E) ∩ ball x (s / 2)).Nonempty ∧
        ((Q : Set E) ∩ ball x (s / 2)).Nonempty ∧
        hausdorffEDist ((P : Set E) ∩ ball x s) ((Q : Set E) ∩ ball x s) ≤
          ENNReal.ofReal (C * e * s) := by
  classical
  obtain ⟨a, ε, C, ha, ha4, hε, hC, hcompare⟩ :=
    exists_constants_hausdorffEDist_inter_ball_le_of_lintegral_frame
      (E := E) k (by norm_num : (0 : ℝ) < 1 / 4)
  let β : ℝ := (a / 2) ^ k
  have hβ : 0 < β := pow_pos (half_pos ha) _
  have hβ1 : β ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [ha4])
  refine ⟨a / 8, ε * β, C / β, by positivity, mul_pos hε hβ,
    div_pos hC hβ, ?_⟩
  intro μ S L P Q hLdim hP hQ hPdim hQdim x s ℓ e hs hℓ he heε hx
    hH hlower hfit
  have hsmall : e / β ≤ ε := (div_le_iff₀ hβ).mpr heε
  have haxs : 0 < a * s := mul_pos ha hs
  have hxball : x ∈ S ∩ ball x s := ⟨hx, mem_ball_self hs⟩
  have hxclose : infEDist x ((L : Set E) ∩ ball x s) <
      ENNReal.ofReal (a * s / 4) := by
    apply ((infEDist_le_hausdorffEDist_of_mem hxball).trans hH).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < a * s / 4)).mpr
    nlinarith only [haxs]
  obtain ⟨q, hq, hxq⟩ := infEDist_lt_iff.mp hxclose
  have hqx : dist q x < a * s / 4 := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < a * s / 4)] at hxq
    simpa only [dist_comm] using hxq
  have haq : a * s / 4 ≤ s / 16 := by nlinarith only [ha4, hs]
  have hqx8 : dist q x < s / 8 :=
    hqx.trans_le (haq.trans (by linarith only [hs]))
  have hqx4 : q ∈ ball x (s / 4) :=
    mem_ball.mpr (hqx8.trans (by linarith only [hs]))
  obtain ⟨b, hb, hsep⟩ := exists_quarter_simplex L hLdim hs hq.1 hqx8
  have hqhalf : q ∈ ball x (s / 2) :=
    ball_subset_ball (by linarith only [hs]) hqx4
  have hsub (w : E) (hw : w ∈ ball x (s / 2)) :
      ball w (a * s) ⊆ ball x s := by
    intro z hz
    have hw' := mem_ball.mp hw
    have hz' := mem_ball.mp hz
    have ha' : a * s ≤ s / 4 := by nlinarith only [ha4, hs]
    apply mem_ball.mpr
    exact (dist_triangle z w x).trans_lt (by linarith only [hw', hz', ha', hs])
  have hmass (w : E) (hwL : w ∈ L) (hw : w ∈ ball x (s / 2)) :
      ENNReal.ofReal ((ℓ * β ^ 2) * s ^ k) ≤ μ (ball w (a * s)) := by
    have hwfull : w ∈ (L : Set E) ∩ ball x s :=
      ⟨hwL, ball_subset_ball (by linarith only [hs]) hw⟩
    have hwclose : infEDist w (S ∩ ball x s) <
        ENNReal.ofReal (a * s / 2) := by
      have hHrev : hausdorffEDist ((L : Set E) ∩ ball x s) (S ∩ ball x s) ≤
          ENNReal.ofReal ((a / 8) * s) := by
        rw [hausdorffEDist_comm]
        exact hH
      apply ((infEDist_le_hausdorffEDist_of_mem hwfull).trans hHrev).trans_lt
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < a * s / 2)).mpr
      nlinarith only [haxs]
    obtain ⟨z, hz, hwz⟩ := infEDist_lt_iff.mp hwclose
    have hzw : dist z w < a * s / 2 := by
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff
        (by positivity : 0 < a * s / 2)] at hwz
      simpa only [dist_comm] using hwz
    have hlocal : ball z (a * s / 2) ⊆ ball w (a * s) := by
      intro y hy
      apply mem_ball.mpr
      exact (dist_triangle y z w).trans_lt (by
        have hy' := mem_ball.mp hy
        linarith only [hy', hzw])
    have hlow := hlower z hz (a * s / 2) (by positivity)
      (hlocal.trans (hsub w hw))
    have hβsq : β ^ 2 ≤ β := by
      calc
        β ^ 2 = β * β := sq β
        _ ≤ β * 1 := mul_le_mul_of_nonneg_left hβ1 hβ.le
        _ = β := mul_one β
    have hscalar : (ℓ * β ^ 2) * s ^ k ≤ ℓ * (a * s / 2) ^ k := by
      calc
        _ ≤ (ℓ * β) * s ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβsq hℓ.le)
            (pow_nonneg hs.le _)
        _ = ℓ * (a * s / 2) ^ k := by
          rw [show a * s / 2 = (a / 2) * s by ring, mul_pow]
          change (ℓ * ((a / 2) ^ k)) * s ^ k = _
          ring
    exact (ENNReal.ofReal_le_ofReal hscalar).trans (hlow.trans (measure_mono hlocal))
  have hfit' : (∫⁻ z in ball x s,
      ENNReal.ofReal (infDist z (P : Set E) ^ 2 + infDist z (Q : Set E) ^ 2) ∂μ) ≤
      ENNReal.ofReal ((ℓ * β ^ 2) * (e / β) ^ 2 * s ^ (k + 2)) := by
    apply hfit.trans_eq
    congr 1
    field_simp [hβ.ne']
  obtain ⟨hPin, hQin, hdist⟩ := hcompare μ P Q hP hQ hPdim hQdim
    x q b s (ℓ * β ^ 2) (e / β) hs (by positivity)
    (div_nonneg he hβ.le) hsmall hqx4 (fun i => (hb i).2) hsep
    (hmass q hq.1 hqhalf) (fun i => hmass (b i) (hb i).1 (hb i).2) hfit'
  refine ⟨hPin, hQin, ?_⟩
  have hcoef : C * (e / β) * s = (C / β) * e * s := by ring
  simpa only [hcoef] using hdist

end AffineSubspace
end

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem exists_constants_hausdorffEDist_inter_ball_le_of_l2_reifenberg
    (k : ℕ) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (μ : Measure E) (S : Set E) (L P Q : AffineSubspace ℝ E)
        (_ : Module.finrank ℝ L.direction = k)
        (_ : Nonempty P) (_ : Nonempty Q)
        (_ : Module.finrank ℝ P.direction = k)
        (_ : Module.finrank ℝ Q.direction = k)
        (x : E) (s ℓ e : ℝ),
        0 < s → 0 < ℓ → 0 ≤ e → e ≤ ε₀ → x ∈ S →
        hausdorffEDist (S ∩ ball x s) ((L : Set E) ∩ ball x s) ≤
          ENNReal.ofReal (δ₀ * s) →
        μ (ball x s) ≠ ∞ →
        (∀ z ∈ S ∩ ball x s, ∀ t : ℝ, 0 < t → ball z t ⊆ ball x s →
          ENNReal.ofReal (ℓ * t ^ k) ≤ μ (ball z t)) →
        (∫ z in ball x s, infDist z (P : Set E) ^ 2 +
          infDist z (Q : Set E) ^ 2 ∂μ) ≤ ℓ * e ^ 2 * s ^ (k + 2) →
        ((P : Set E) ∩ ball x (s / 2)).Nonempty ∧
        ((Q : Set E) ∩ ball x (s / 2)).Nonempty ∧
        hausdorffEDist ((P : Set E) ∩ ball x s) ((Q : Set E) ∩ ball x s) ≤
          ENNReal.ofReal (C * e * s)  := by
  obtain ⟨δ₀, ε₀, C, hδ, hε, hC, hcompare⟩ :=
    exists_constants_hausdorffEDist_inter_ball_le_of_lintegral_reifenberg (E := E) k
  refine ⟨δ₀, ε₀, C, hδ, hε, hC, ?_⟩
  intro μ S L P Q hLdim hP hQ hPdim hQdim x s ℓ e hs hℓ he heε hx hH
    hfinite hlower hfit
  let : IsFiniteMeasure (μ.restrict (ball x s)) :=
    isFiniteMeasure_restrict.mpr hfinite
  have hLp := memLp_id_restrict_of_isBounded
    (Metric.isBounded_ball (x := x) (r := s)) hfinite 2
  have hf : IntegrableOn (fun z => infDist z (P : Set E) ^ 2 +
      infDist z (Q : Set E) ^ 2) (ball x s) μ :=
    (hLp.integrable_sq_infDist (P : Set E)).add
      (hLp.integrable_sq_infDist (Q : Set E))
  have hcost : (∫⁻ z in ball x s,
      ENNReal.ofReal (infDist z (P : Set E) ^ 2 + infDist z (Q : Set E) ^ 2) ∂μ) ≤
      ENNReal.ofReal (ℓ * e ^ 2 * s ^ (k + 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Filter.Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hfit
  exact hcompare μ S L P Q hLdim hP hQ hPdim hQdim x s ℓ e hs hℓ he heε
    hx hH hlower hcost

end AffineSubspace
end
