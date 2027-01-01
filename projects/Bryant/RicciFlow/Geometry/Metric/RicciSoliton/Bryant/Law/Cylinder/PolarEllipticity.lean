/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarMetricLimit

/-! # Uniform ellipticity on compact subsets of the fixed blow-down chart -/

noncomputable section
open Manifold Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem logPolarCylinderGram_pos {T : ℝ} {y v : Euc 4}
    (hT : T < 1) (hy : y ≠ 0) (hv : v ≠ 0) : 0 < logPolarCylinderGram T y v v := by
  let n := radialDirection y
  have hn : ‖n‖ = 1 := NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hy)
  have h := NormalEndChart.inner_angularParts hn v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  change 0 < (4 * (1-T) * ⟪NormalEndChart.angularPart n v, NormalEndChart.angularPart n v⟫_ℝ +
    ⟪n,v⟫_ℝ * ⟪n,v⟫_ℝ) / ‖y‖^2
  rw [real_inner_self_eq_norm_sq]
  apply div_pos _ (pow_pos (norm_pos_iff.mpr hy) _)
  have hp : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) _
  rcases eq_or_lt_of_le (sq_nonneg ‖NormalEndChart.angularPart n v‖) with he | he
  · rw [← he, mul_zero, zero_add]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hT)) he)
      (mul_self_nonneg _)

private theorem continuousAt_gramPair {x : (ℝ × Euc 4) × Euc 4} (hy : x.1.2 ≠ 0) :
    ContinuousAt (fun z : (ℝ × Euc 4) × Euc 4 =>
      logPolarCylinderGram z.1.1 z.1.2 z.2 z.2) x := by
  unfold logPolarCylinderGram radialDirection NormalEndChart.angularPart
  fun_prop (disch := positivity)

/-- On every compact spacetime set before the singular time, the rescaled
quadratic forms are uniformly comparable to the Euclidean norm squared. -/
theorem eventually_logPolarGram_elliptic (C : NormalEndChart g f) (hround : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Euc 4 → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (K : Set (ℝ × Euc 4)) (hK : IsCompact K)
    (hgood : ∀ q ∈ K, q.1 < 1 ∧ q.2 ≠ 0) :
    ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ q ∈ K, ∀ v : Euc 4,
      c * ‖v‖^2 ≤ logPolarGram C R q.1 q.2 v v ∧ logPolarGram C R q.1 q.2 v v ≤ D * ‖v‖^2 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, by simp⟩
  let S := K ×ˢ Metric.sphere (0 : Euc 4) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have he : S.Nonempty := hne.prod ⟨NormalEndChart.north, by simp [NormalEndChart.norm_north]⟩
  let F := fun z : (ℝ × Euc 4) × Euc 4 => logPolarCylinderGram z.1.1 z.1.2 z.2 z.2
  have hc : ContinuousOn F S := fun x hx =>
    (continuousAt_gramPair (hgood x.1 hx.1).2).continuousWithinAt
  obtain ⟨p, hp, hl⟩ := hS.exists_isMinOn he hc
  obtain ⟨p', hp', hu⟩ := hS.exists_isMaxOn he hc
  have hpos (x) (hx : x ∈ S) : 0 < F x := by
    have hn : ‖x.2‖ = 1 := by simpa using hx.2
    apply logPolarCylinderGram_pos (hgood x.1 hx.1).1 (hgood x.1 hx.1).2
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  refine ⟨F p / 2, half_pos (hpos p hp), F p' + 1, by linarith [hpos p' hp'], ?_⟩
  let P := fun R (z : (ℝ × Euc 4) × Euc 4) =>
    F p / 2 < logPolarGram C R z.1.1 z.1.2 z.2 z.2 ∧
    logPolarGram C R z.1.1 z.1.2 z.2 z.2 < F p' + 1
  have hlocal (x) (hx : x ∈ S) : ∀ᶠ z : ℝ × ((ℝ × Euc 4) × Euc 4) in atTop ×ˢ 𝓝 x, P z.1 z.2 := by
    have hz : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have h := tendsto_logPolarGram C hround hscalar (L := (atTop : Filter ℝ) ×ˢ 𝓝 x)
      tendsto_fst hz.fst_nhds.fst_nhds hz.fst_nhds.snd_nhds hz.snd_nhds hz.snd_nhds
      (hgood x.1 hx.1).1 (hgood x.1 hx.1).2
    change Tendsto _ _ (𝓝 (F x)) at h
    have hlo : F p / 2 < F x := (half_lt_self (hpos p hp)).trans_le (hl hx)
    have hhi : F x < F p' + 1 := (hu hx).trans_lt (lt_add_one _)
    exact h.eventually ((lt_mem_nhds hlo).and (gt_mem_nhds hhi))
  have hglobal : ∀ᶠ z : ℝ × ((ℝ × Euc 4) × Euc 4) in atTop ×ˢ 𝓝ˢ S, P z.1 z.2 :=
    hS.mem_prod_nhdsSet_of_forall hlocal
  have hall := hglobal.curry
  filter_upwards [hall] with R hR
  intro q hq v
  have h := hR.self_of_nhdsSet
  by_cases hv : v = 0
  · simp [hv,logPolarGram]
  let u := radialDirection v
  have hu' : ‖u‖ = 1 := NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hv)
  have hp' := h (q,u) (show (q,u) ∈ S from ⟨hq, by simpa using hu'⟩)
  have hsv : ‖v‖ • u = v := NormalEndChart.norm_smul_radialDirection (norm_pos_iff.mpr hv)
  have hsc : logPolarGram C R q.1 q.2 v v = ‖v‖^2 * logPolarGram C R q.1 q.2 u u := by
    conv_lhs => rw [← hsv]
    simp only [logPolarGram, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hsc]
  exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left hp'.1.le (sq_nonneg ‖v‖),
    by simpa [mul_comm] using mul_le_mul_of_nonneg_left hp'.2.le (sq_nonneg ‖v‖)⟩

end BryantLaw
