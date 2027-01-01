/-
Copyright (c) 2026–2027 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Adapted from the handoff TranslatedSegment.lean for intrinsic terminal speed.
-/
import TranslatedEnergy

/-! # Translation with the terminal speed measured in the original metric

Choose a normalized smooth translation density after fixing the target
error. The pointwise competitor inequality includes the two short joins.
The time limit is taken with the translation density fixed.
-/

open Filter Function MeasureTheory Metric Set
open scoped Topology ContDiff

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional coefficient is evaluated on z minus y. Only the
terminal squared speed B² enters the leading term. The Euclidean norm
controls the joins and domination at strictly positive times. -/
theorem intrinsic_segment [FiniteDimensional ℝ E] [HasContDiffBump E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (J : E → E) {a B L : ℝ} (ha : 0 < a) (hb : 0 ≤ B) (hl : 0 < L)
    {y z : E} (hy : y ∈ ball (0 : E) (a / 4)) (hz : z ∈ ball (0 : E) (a / 4))
    {d : ℝ → ℝ}
    {β χ : E → ℝ} (hβ : ContinuousOn β (ball 0 a)) (hχ : ContinuousOn χ (ball 0 a))
    {F g : ℝ → E → ℝ}
    (hf : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ContDiffOn ℝ ∞ (F t) (ball 0 a))
    (htr : ∀ K, IsCompact K → K ⊆ ball 0 a → TendstoUniformlyOn F (F 0) (𝓝[>] 0) K)
    (hg : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ContinuousOn (g t) (ball 0 a) ∧
      ∀ u ∈ ball (0 : E) a, 0 ≤ g t u ∧
        let v := z - y
        g t u = β u + t * χ u +
          (fderiv ℝ (fderiv ℝ (F t)) u v v + fderiv ℝ (fderiv ℝ (F t)) u (J v) (J v)) / 2)
    (terminal : ∀ u ∈ ball (0 : E) a, g 0 u ≤ B ^ 2)
    (cap : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ ball (0 : E) a, g t u ≤ (L * ‖z - y‖) ^ 2)
    (paths : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w ∈ ball (0 : E) (a / 4),
      d t ≤ 2 * L * ‖w‖ + ∫ s in Icc (0 : ℝ) 1, √(g t ((1 - s) • y + s • z + w))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), d t ≤ B + ε := by
  classical
  intro ε hε
  let δ := min (a / 8) (ε / (4 * L))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδa : δ < a / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hδε : 2 * L * δ ≤ ε / 2 := by
    have h : δ ≤ ε / (4 * L) := min_le_right _ _
    have he := (le_div_iff₀ (by positivity : 0 < 4 * L)).mp h
    linarith
  let κ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let φ := κ.normed μ
  have hw (w : E) (h : w ∈ tsupport φ) : ‖w‖ ≤ δ := by
    simpa only [φ, κ.tsupport_normed_eq, mem_closedBall, dist_zero_right] using h
  let σ : Measure ℝ := volume.restrict (Icc 0 1)
  let : IsProbabilityMeasure σ :=
    ⟨by simp only [σ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hσ : ∀ᵐ s ∂σ, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  let x := fun s : ℝ => (1 - s) • y + s • z
  have hx : Continuous x := by unfold x; fun_prop
  let O := ball (0 : E) a
  have inside (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : E) (h : w ∈ tsupport φ) :
      x s + w ∈ O := by
    have hn : x s ∈ ball (0 : E) (a / 4) :=
      (convex_ball _ _) hy hz (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rw [mem_ball, dist_zero_right] at hn
    change x s + w ∈ ball (0 : E) a
    rw [mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith [hw w h])
  let G := fun t => O.piecewise (g t) (fun _ => 0)
  let speed := fun (t s : ℝ) (w : E) => √(G t (x s + w))
  have point (t s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : E) (h : w ∈ tsupport φ) :
      speed t s w = √(g t (x s + w)) := by
    change √(G t (x s + w)) = _
    exact congrArg Real.sqrt (piecewise_eqOn O (g t) (fun _ => 0) (inside s hs w h))
  have sqspeed (t s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : E) (h : w ∈ tsupport φ)
      (hp : 0 ≤ g t (x s + w)) : speed t s w ^ 2 = g t (x s + w) := by
    rw [point t s hs w h, Real.sq_sqrt hp]
  have hpos := hg.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hzero := hg.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  have cmp : ∀ᶠ t in 𝓝[>] (0 : ℝ), d t ≤ 2 * L * δ + (B + ε / 2) := by
    refine translated_energy (σ := σ) (L := L * ‖z - y‖) μ J (z - y)
      isOpen_ball (convex_ball _ _) (mem_ball_self ha) hβ hχ
      (φ := φ) κ.contDiff_normed κ.hasCompactSupport_normed κ.nonneg_normed κ.integral_normed
      hf htr x speed (hσ.mono inside) ?_ ?_ (by positivity) ?_ ?_ ?_ _ (half_pos hε)
    · filter_upwards [hσ] with s hs
      filter_upwards [hg] with t ht
      intro w h
      obtain ⟨hp, he⟩ := ht.2 _ (inside s hs w h)
      exact (sqspeed t s hs w h hp).trans he
    · filter_upwards [hg] with t ht
      have hmeas : Measurable (G t) :=
        ht.1.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
      have hmap : Measurable (fun p : ℝ × E => x p.1 + p.2) :=
        (hx.measurable.comp measurable_fst).add measurable_snd
      exact (hmeas.comp hmap).sqrt.aestronglyMeasurable
    · filter_upwards [hσ] with s hs
      intro w h
      have hu := inside s hs w h
      exact (sqspeed 0 s hs w h (hzero.2 _ hu).1).trans_le (terminal _ hu)
    · filter_upwards [cap, hpos] with t ht hgt
      filter_upwards [hσ] with s hs
      intro w h
      have hu := inside s hs w h
      exact (sqspeed t s hs w h (hgt.2 _ hu).1).trans_le (ht _ hu)
    · filter_upwards [paths] with t ht
      intro w h
      have hm : w ∈ ball (0 : E) (a / 4) := by
        rw [mem_ball, dist_zero_right]
        exact (hw w h).trans_lt hδa
      exact (ht w hm).trans (add_le_add (mul_le_mul_of_nonneg_left (hw w h) (by positivity))
        (le_of_eq (integral_congr_ae (hσ.mono fun s hs => (point t s hs w h).symm))))
  filter_upwards [cmp] with t ht
  linarith

end MMPCheck.Projective
