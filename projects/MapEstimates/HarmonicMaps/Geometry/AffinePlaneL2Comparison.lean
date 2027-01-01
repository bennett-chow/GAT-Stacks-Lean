/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffinePlaneComparison
import HarmonicMaps.Analysis.QuantitativeLinearIndependence
import HarmonicMaps.MeasureTheory.SecondMoment
import HarmonicMaps.MeasureTheory.Distance
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Clipped affine-plane comparison from finite extended fitting cost

Actual positive sampling masses at a separated frame and a finite nonnegative
fit integral give two-sided control in the same open ball, even for infinite
ball mass. Both inner anchors are derived. Rank zero and zero error are included.
The finite-mass real-integral theorem is a compatibility wrapper around this
single geometric proof. Source: working2026-10-26-v78, Chapter6,
`l:reifenberg:finite_frame_L2_comparison`.
-/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section

namespace ExtendedAffineFitSelection
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_mem_ball_sq_infDist_add_le_of_lintegral
    (μ : Measure E) (P Q : Set E) {x a : E} {R ρ ν c : ℝ}
    (hsub : ball a ρ ⊆ ball x R) (hν : 0 < ν) (hc : 0 ≤ c)
    (hmass : ENNReal.ofReal ν ≤ μ (ball a ρ))
    (hcost : (∫⁻ z in ball x R,
      ENNReal.ofReal (infDist z P ^ 2 + infDist z Q ^ 2) ∂μ) ≤
        ENNReal.ofReal (ν * c)) :
    ∃ y ∈ ball a ρ, infDist y P ^ 2 + infDist y Q ^ 2 ≤ c := by
  by_contra hnot
  push Not at hnot
  let f : E → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (infDist z P ^ 2 + infDist z Q ^ 2)
  have hf : Measurable f :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_infDist_pt P).pow 2).add ((continuous_infDist_pt Q).pow 2))).measurable
  have hlt (y : E) (hy : y ∈ ball a ρ) : ENNReal.ofReal c < f y :=
    (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt (hnot y hy))).mpr (hnot y hy)
  have hlocal : (∫⁻ z in ball a ρ, f z ∂μ) ≤ ENNReal.ofReal (ν * c) :=
    (lintegral_mono_set hsub).trans hcost
  have hconst : (∫⁻ _z in ball a ρ, ENNReal.ofReal c ∂μ) ≤
      ∫⁻ z in ball a ρ, f z ∂μ :=
    setLIntegral_mono' measurableSet_ball (fun z hz => (hlt z hz).le)
  have hfinite : (∫⁻ _z in ball a ρ, ENNReal.ofReal c ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hconst.trans hlocal)
  have hpos : μ (ball a ρ) ≠ 0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr hν).trans_le hmass)
  have hstrict := setLIntegral_strict_mono measurableSet_ball hpos hf hfinite
    (Filter.Eventually.of_forall hlt)
  have hlower : ENNReal.ofReal (ν * c) ≤
      ∫⁻ _z in ball a ρ, ENNReal.ofReal c ∂μ := by
    rw [setLIntegral_const, mul_comm ν c, ENNReal.ofReal_mul hc]
    exact mul_le_mul_right hmass _
  exact (not_lt_of_ge hlower) (hstrict.trans_le hlocal)

end ExtendedAffineFitSelection
end

open Set Metric MeasureTheory EuclideanGeometry
open scoped ENNReal

noncomputable section

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem normalized_frame_separation {k : ℕ} (w : Fin k → E)
    {s γ : ℝ} (hs : 0 < s)
    (hsep : ∀ i, γ * s ≤ infDist (w i)
      (Submodule.span ℝ (w '' Iio i) : Set E)) (i : Fin k) :
    γ ≤ infDist (s⁻¹ • w i)
      (Submodule.span ℝ ((fun j => s⁻¹ • w j) '' Iio i) : Set E) := by
  let W := Submodule.span ℝ (w '' Iio i)
  have hspan : Submodule.span ℝ ((fun j => s⁻¹ • w j) '' Iio i) = W := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact W.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hm := (Submodule.span ℝ ((fun j => s⁻¹ • w j) '' Iio i)).smul_mem s
        (Submodule.subset_span (show s⁻¹ • w j ∈
          (fun j => s⁻¹ • w j) '' Iio i from ⟨j, hj, rfl⟩))
      rw [smul_inv_smul₀ hs.ne'] at hm
      exact hm
  rw [hspan]
  have hscale : infDist (s⁻¹ • w i) (W : Set E) =
      s⁻¹ * infDist (w i) (W : Set E) := by
    rw [← W.dist_starProjection_eq_infDist (s⁻¹ • w i),
      ← W.dist_starProjection_eq_infDist (w i),
      map_smul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  rw [hscale]
  calc
    γ = s⁻¹ * (γ * s) := by field_simp [hs.ne']
    _ ≤ s⁻¹ * infDist (w i) (W : Set E) :=
      mul_le_mul_of_nonneg_left (hsep i) (inv_nonneg.mpr hs.le)

private theorem sample_projection_offset
    (P Q : AffineSubspace ℝ E) [Nonempty P] [Nonempty Q]
    {z : E} {t : ℝ} (hP : infDist z (P : Set E) ≤ t)
    (hQ : infDist z (Q : Set E) ≤ t) :
    dist (orthogonalProjection P z : E) (orthogonalProjection Q z : E) ≤ 2 * t := by
  have hP' : dist (orthogonalProjection P z : E) z ≤ t := by
    simpa only [dist_comm, dist_orthogonalProjection_eq_infDist] using hP
  have hQ' : dist z (orthogonalProjection Q z : E) ≤ t := by
    simpa only [dist_orthogonalProjection_eq_infDist] using hQ
  exact (dist_triangle _ z _).trans (by linarith only [hP', hQ'])

private theorem normal_bound_of_sampled_frame
    (P Q : AffineSubspace ℝ E) [Nonempty P] [Nonempty Q]
    {k : ℕ} (hPdim : Module.finrank ℝ P.direction = k)
    (v : Fin k → E) {γ a e s : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a)
    (he : 0 ≤ e) (hs : 0 < s) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsep : ∀ i, γ ≤ infDist (v i)
      (Submodule.span ℝ (v '' Iio i) : Set E))
    (x₀ z₀ : E) (b z : Fin k → E)
    (hvdef : ∀ i, v i = s⁻¹ • (b i - x₀))
    (hz₀ : dist z₀ x₀ ≤ a * s) (hz : ∀ i, dist (z i) (b i) ≤ a * s)
    (hP₀ : infDist z₀ (P : Set E) ≤ e * s)
    (hQ₀ : infDist z₀ (Q : Set E) ≤ e * s)
    (hPz : ∀ i, infDist (z i) (P : Set E) ≤ e * s)
    (hQz : ∀ i, infDist (z i) (Q : Set E) ≤ e * s) :
    let κ : ℝ := Real.sqrt ((k : ℝ) ^ 2 *
      (1 + 2 / γ ^ 2 * ((k : ℝ) ^ 2 + 1)) ^ k)
    κ * (2 * (a + e)) ≤ 1 / 2 →
      ∀ u ∈ P.direction, ‖Q.directionᗮ.starProjection u‖ ≤ 8 * κ * e * ‖u‖ := by
  classical
  let κ : ℝ := Real.sqrt ((k : ℝ) ^ 2 *
    (1 + 2 / γ ^ 2 * ((k : ℝ) ^ 2 + 1)) ^ k)
  change κ * (2 * (a + e)) ≤ 1 / 2 → _
  intro hsmall
  let πP : E → E := fun y => (orthogonalProjection P y : E)
  let πQ : E → E := fun y => (orthogonalProjection Q y : E)
  let p : Fin k → P.direction := fun i => ⟨s⁻¹ • (πP (z i) - πP z₀),
    P.direction.smul_mem _ (P.vsub_mem_direction
      (orthogonalProjection_mem _) (orthogonalProjection_mem _))⟩
  have hPdist (y : E) (hy : infDist y (P : Set E) ≤ e * s) :
      dist (πP y) y ≤ e * s := by
    simpa only [πP, dist_comm, dist_orthogonalProjection_eq_infDist] using hy
  have hp (i : Fin k) : ‖(p i : E) - v i‖ ≤ 2 * (a + e) := by
    have h0 : dist (πP z₀) x₀ ≤ (a + e) * s :=
      (dist_triangle _ z₀ _).trans (by linarith only [hPdist z₀ hP₀, hz₀])
    have hi : dist (πP (z i)) (b i) ≤ (a + e) * s :=
      (dist_triangle _ (z i) _).trans
        (by linarith only [hPdist (z i) (hPz i), hz i])
    have hn : ‖(πP (z i) - πP z₀) - (b i - x₀)‖ ≤ 2 * (a + e) * s := by
      have hid : (πP (z i) - πP z₀) - (b i - x₀) =
          (πP (z i) - b i) - (πP z₀ - x₀) := by abel
      rw [hid]
      exact (norm_sub_le _ _).trans (by
        rw [← dist_eq_norm, ← dist_eq_norm]
        linarith only [hi, h0])
    change ‖s⁻¹ • (πP (z i) - πP z₀) - v i‖ ≤ _
    rw [hvdef, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    calc
      _ ≤ s⁻¹ * (2 * (a + e) * s) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hs.le)
      _ = 2 * (a + e) := by field_simp [hs.ne']
  have hAp (i : Fin k) : ‖Q.directionᗮ.starProjection (p i : E)‖ ≤ 4 * e := by
    have h0 : dist (πP z₀) (πQ z₀) ≤ 2 * (e * s) :=
      sample_projection_offset P Q hP₀ hQ₀
    have hi : dist (πP (z i)) (πQ (z i)) ≤ 2 * (e * s) :=
      sample_projection_offset P Q (hPz i) (hQz i)
    have hm : πQ (z i) - πQ z₀ ∈ Q.direction :=
      Q.vsub_mem_direction (orthogonalProjection_mem _) (orthogonalProjection_mem _)
    have hzQ : Q.directionᗮ.starProjection (πQ (z i) - πQ z₀) = 0 := by
      rw [Submodule.starProjection_orthogonal_val,
        Q.direction.starProjection_eq_self_iff.mpr hm, sub_self]
    have heq : Q.directionᗮ.starProjection (πP (z i) - πP z₀) =
        Q.directionᗮ.starProjection
          ((πP (z i) - πQ (z i)) - (πP z₀ - πQ z₀)) := by
      have hid : (πP (z i) - πQ (z i)) - (πP z₀ - πQ z₀) =
          (πP (z i) - πP z₀) - (πQ (z i) - πQ z₀) := by abel
      rw [hid]
      conv_rhs => rw [map_sub, hzQ, sub_zero]
    have hn : ‖Q.directionᗮ.starProjection (πP (z i) - πP z₀)‖ ≤ 4 * e * s := by
      rw [heq]
      apply (Q.directionᗮ.norm_starProjection_apply_le _).trans
      apply (norm_sub_le _ _).trans
      rw [← dist_eq_norm, ← dist_eq_norm]
      linarith only [hi, h0]
    change ‖Q.directionᗮ.starProjection (s⁻¹ • (πP (z i) - πP z₀))‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    calc
      _ ≤ s⁻¹ * (4 * e * s) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hs.le)
      _ = 4 * e := by field_simp [hs.ne']
  have hbound := Q.directionᗮ.starProjection.norm_apply_le_of_perturbed_separated_frame
    P.direction hPdim v hγ (by positivity : 0 ≤ 2 * (a + e))
    (by positivity : 0 ≤ 4 * e) hv hsep p hp hAp
  simp only [one_pow, mul_one] at hbound
  intro u hu
  have hh := hbound hsmall ⟨u, hu⟩
  calc
    ‖Q.directionᗮ.starProjection u‖ ≤ 2 * κ * (4 * e) * ‖u‖ := hh
    _ = 8 * κ * e * ‖u‖ := by ring

private theorem frame_budget {κ : ℝ} (hκ : 0 ≤ κ) :
    let a : ℝ := 1 / (64 * (κ + 1))
    0 < a ∧ a ≤ 1 / 64 ∧ κ * a ≤ 1 / 64 := by
  dsimp only
  have hp : 0 < 64 * (κ + 1) := by positivity
  have ha : 0 < 1 / (64 * (κ + 1)) := div_pos zero_lt_one hp
  have hid : 64 * (κ + 1) * (1 / (64 * (κ + 1))) = 1 := by field_simp
  refine ⟨ha, ?_, ?_⟩
  · nlinarith only [hid, mul_nonneg hκ ha.le]
  · nlinarith only [hid, ha.le]

variable [MeasurableSpace E] [BorelSpace E]

/-- Actual finite extended fit cost and lower sampling masses give two-sided
same-ball comparison, without local finiteness of the measure. -/
theorem exists_constants_hausdorffEDist_inter_ball_le_of_lintegral_frame
    (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ a ε₀ C : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (μ : Measure E) (P Q : AffineSubspace ℝ E)
        (_ : Nonempty P) (_ : Nonempty Q)
        (_ : Module.finrank ℝ P.direction = k)
        (_ : Module.finrank ℝ Q.direction = k)
        (x x₀ : E) (b : Fin k → E) (s ν e : ℝ),
        0 < s → 0 < ν → 0 ≤ e → e ≤ ε₀ →
        x₀ ∈ ball x (s / 4) → (∀ i, b i ∈ ball x (s / 2)) →
        (∀ i, γ * s ≤ infDist (b i - x₀)
          (Submodule.span ℝ ((fun j => b j - x₀) '' Iio i) : Set E)) →
        ENNReal.ofReal (ν * s ^ k) ≤ μ (ball x₀ (a * s)) →
        (∀ i, ENNReal.ofReal (ν * s ^ k) ≤ μ (ball (b i) (a * s))) →
        (∫⁻ z in ball x s, ENNReal.ofReal (infDist z (P : Set E) ^ 2 +
          infDist z (Q : Set E) ^ 2) ∂μ) ≤
          ENNReal.ofReal (ν * e ^ 2 * s ^ (k + 2)) →
        ((P : Set E) ∩ ball x (s / 2)).Nonempty ∧
        ((Q : Set E) ∩ ball x (s / 2)).Nonempty ∧
        hausdorffEDist ((P : Set E) ∩ ball x s) ((Q : Set E) ∩ ball x s) ≤
          ENNReal.ofReal (C * e * s) := by
  classical
  let κ : ℝ := Real.sqrt ((k : ℝ) ^ 2 *
    (1 + 2 / γ ^ 2 * ((k : ℝ) ^ 2 + 1)) ^ k)
  let a : ℝ := 1 / (64 * (κ + 1))
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  obtain ⟨ha, ha64, hκa⟩ := frame_budget hκ
  change 0 < a at ha
  change a ≤ 1 / 64 at ha64
  change κ * a ≤ 1 / 64 at hκa
  refine ⟨a, a, 8 + 96 * κ, ha, by linarith only [ha64], ha, by positivity, ?_⟩
  intro μ P Q hP hQ hPdim hQdim x x₀ b s ν e hs hν he hea hx₀ hb hsep
    hmass₀ hmass hfit
  let : Nonempty P := hP
  let : Nonempty Q := hQ
  have he64 : e ≤ 1 / 64 := hea.trans ha64
  have hκe : κ * e ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_left hea hκ).trans hκa
  have hsmall : κ * (2 * (a + e)) ≤ 1 / 2 := by
    nlinarith only [hκa, hκe]
  have hνs : 0 < ν * s ^ k := mul_pos hν (pow_pos hs _)
  have hsub (y : E) (hy : y ∈ ball x (s / 2)) :
      ball y (a * s) ⊆ ball x s := by
    intro z hz
    have hz' := mem_ball.mp hz
    have hy' := mem_ball.mp hy
    have ha' := mul_le_mul_of_nonneg_right ha64 hs.le
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by
      linarith only [hz', hy', ha', hs]))
  have hx₀half : x₀ ∈ ball x (s / 2) := by
    exact mem_ball.mpr ((mem_ball.mp hx₀).trans (by linarith only [hs]))
  have hselect (y : E) (hy : y ∈ ball x (s / 2))
      (hm : ENNReal.ofReal (ν * s ^ k) ≤ μ (ball y (a * s))) :
      ∃ z ∈ ball y (a * s), infDist z (P : Set E) ≤ e * s ∧
        infDist z (Q : Set E) ≤ e * s := by
    have hcost : (∫⁻ z in ball x s,
        ENNReal.ofReal (infDist z (P : Set E) ^ 2 + infDist z (Q : Set E) ^ 2) ∂μ) ≤
        ENNReal.ofReal ((ν * s ^ k) * (e * s) ^ 2) := by
      apply hfit.trans_eq
      congr 1
      rw [pow_add, pow_two]
      ring
    obtain ⟨z, hz, hsq⟩ :=
      ExtendedAffineFitSelection.exists_mem_ball_sq_infDist_add_le_of_lintegral
        μ (P : Set E) (Q : Set E) (hsub y hy) hνs (sq_nonneg _) hm hcost
    refine ⟨z, hz, ?_, ?_⟩
    · exact (sq_le_sq₀ infDist_nonneg (mul_nonneg he hs.le)).mp
        (by nlinarith only [hsq, sq_nonneg (infDist z (Q : Set E))])
    · exact (sq_le_sq₀ infDist_nonneg (mul_nonneg he hs.le)).mp
        (by nlinarith only [hsq, sq_nonneg (infDist z (P : Set E))])
  obtain ⟨z₀, hz₀, hP₀, hQ₀⟩ := hselect x₀ hx₀half hmass₀
  choose z hz hPz hQz using fun i => hselect (b i) (hb i) (hmass i)
  let v : Fin k → E := fun i => s⁻¹ • (b i - x₀)
  have hv (i : Fin k) : ‖v i‖ ≤ 1 := by
    have hh : ‖b i - x₀‖ ≤ s := by
      rw [← dist_eq_norm]
      apply (dist_triangle (b i) x x₀).trans
      have h0 := mem_ball.mp hx₀
      have hi := mem_ball.mp (hb i)
      rw [dist_comm x x₀]
      linarith only [h0, hi, hs]
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel₀ hs.ne')
  have hvsep (i : Fin k) : γ ≤ infDist (v i)
      (Submodule.span ℝ (v '' Iio i) : Set E) :=
    normalized_frame_separation (fun i => b i - x₀) hs hsep i
  have hnormalPQ := normal_bound_of_sampled_frame P Q hPdim v hγ ha.le he hs hv
    hvsep x₀ z₀ b z (fun _ => rfl) (mem_ball.mp hz₀).le
    (fun i => (mem_ball.mp (hz i)).le) hP₀ hQ₀ hPz hQz hsmall
  have hnormalQP := normal_bound_of_sampled_frame Q P hQdim v hγ ha.le he hs hv
    hvsep x₀ z₀ b z (fun _ => rfl) (mem_ball.mp hz₀).le
    (fun i => (mem_ball.mp (hz i)).le) hQ₀ hP₀ hQz hPz hsmall
  have hgap : ‖P.direction.starProjection - Q.direction.starProjection‖ ≤
      16 * κ * e := by
    have hh := P.direction.norm_starProjection_sub_le_of_normal_bounds Q.direction
      (by positivity : 0 ≤ 8 * κ * e) (by positivity : 0 ≤ 8 * κ * e)
      hnormalPQ hnormalQP
    nlinarith only [hh]
  let p₀ : E := (orthogonalProjection P z₀ : E)
  let q₀ : E := (orthogonalProjection Q z₀ : E)
  have hp₀ : p₀ ∈ P := orthogonalProjection_mem _
  have hq₀ : q₀ ∈ Q := orthogonalProjection_mem _
  have hpz : dist p₀ z₀ ≤ e * s := by
    simpa only [p₀, dist_comm, dist_orthogonalProjection_eq_infDist] using hP₀
  have hqz : dist q₀ z₀ ≤ e * s := by
    simpa only [q₀, dist_comm, dist_orthogonalProjection_eq_infDist] using hQ₀
  have hzx : dist z₀ x ≤ (a + 1 / 4) * s := by
    apply (dist_triangle z₀ x₀ x).trans
    have h0 := mem_ball.mp hx₀
    have hz0 := mem_ball.mp hz₀
    linarith only [h0, hz0]
  have hxz : dist x z₀ ≤ s / 2 := by
    rw [dist_comm]
    apply hzx.trans
    nlinarith only [mul_le_mul_of_nonneg_right ha64 hs.le, hs]
  have hpx : dist p₀ x ≤ (a + e + 1 / 4) * s :=
    (dist_triangle p₀ z₀ x).trans (by linarith only [hpz, hzx])
  have hqx : dist q₀ x ≤ (a + e + 1 / 4) * s :=
    (dist_triangle q₀ z₀ x).trans (by linarith only [hqz, hzx])
  have hinner : (a + e + 1 / 4) * s < s / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha64 hs.le,
      mul_le_mul_of_nonneg_right he64 hs.le, hs]
  have hoff : dist (orthogonalProjection P z₀ : E)
      (orthogonalProjection Q z₀ : E) ≤ 2 * e * s := by
    simpa only [mul_assoc] using sample_projection_offset P Q hP₀ hQ₀
  have hγquarter : 16 * κ * e ≤ 1 / 4 := by nlinarith only [hκe]
  have hmargin : dist p₀ x + 2 * e * s + 16 * κ * e * dist p₀ z₀ ≤ s / 2 := by
    have hprod : 16 * κ * e * dist p₀ z₀ ≤ (1 / 4) * (e * s) :=
      mul_le_mul hγquarter hpz dist_nonneg (by norm_num)
    nlinarith only [hpx, hprod,
      mul_le_mul_of_nonneg_right ha64 hs.le,
      mul_le_mul_of_nonneg_right he64 hs.le, hs]
  refine ⟨⟨p₀, hp₀, mem_ball.mpr (hpx.trans_lt hinner)⟩,
    ⟨q₀, hq₀, mem_ball.mpr (hqx.trans_lt hinner)⟩, ?_⟩
  apply (hausdorffEDist_inter_ball_le_of_projection_bounds P Q hs hp₀ hgap
    hoff hmargin).trans
  apply ENNReal.ofReal_le_ofReal
  have hprod := mul_le_mul_of_nonneg_left hxz (by positivity : 0 ≤ 16 * κ * e)
  nlinarith only [hprod]

end AffineSubspace

end

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem exists_constants_hausdorffEDist_inter_ball_le_of_l2_frame
    (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ a ε₀ C : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (μ : Measure E) (P Q : AffineSubspace ℝ E)
        (_ : Nonempty P) (_ : Nonempty Q)
        (_ : Module.finrank ℝ P.direction = k)
        (_ : Module.finrank ℝ Q.direction = k)
        (x x₀ : E) (b : Fin k → E) (s ν e : ℝ),
        0 < s → 0 < ν → 0 ≤ e → e ≤ ε₀ →
        x₀ ∈ ball x (s / 4) → (∀ i, b i ∈ ball x (s / 2)) →
        (∀ i, γ * s ≤ infDist (b i - x₀)
          (Submodule.span ℝ ((fun j => b j - x₀) '' Iio i) : Set E)) →
        μ (ball x s) ≠ ∞ →
        ENNReal.ofReal (ν * s ^ k) ≤ μ (ball x₀ (a * s)) →
        (∀ i, ENNReal.ofReal (ν * s ^ k) ≤ μ (ball (b i) (a * s))) →
        (∫ z in ball x s, infDist z (P : Set E) ^ 2 +
          infDist z (Q : Set E) ^ 2 ∂μ) ≤ ν * e ^ 2 * s ^ (k + 2) →
        ((P : Set E) ∩ ball x (s / 2)).Nonempty ∧
        ((Q : Set E) ∩ ball x (s / 2)).Nonempty ∧
        hausdorffEDist ((P : Set E) ∩ ball x s) ((Q : Set E) ∩ ball x s) ≤
          ENNReal.ofReal (C * e * s)  := by
  obtain ⟨a, ε₀, C, ha, ha4, hε, hC, hcompare⟩ :=
    exists_constants_hausdorffEDist_inter_ball_le_of_lintegral_frame (E := E) k hγ
  refine ⟨a, ε₀, C, ha, ha4, hε, hC, ?_⟩
  intro μ P Q hP hQ hPdim hQdim x x₀ b s ν e hs hν he heε hx₀ hb hsep
    hfinite hmass₀ hmass hfit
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
      ENNReal.ofReal (ν * e ^ 2 * s ^ (k + 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Filter.Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hfit
  exact hcompare μ P Q hP hQ hPdim hQdim x x₀ b s ν e hs hν he heε
    hx₀ hb hsep hmass₀ hmass hcost

end AffineSubspace
end
