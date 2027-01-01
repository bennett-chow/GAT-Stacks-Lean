/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A uniform radial derivative limit at infinity

The mean-value estimate on rays has a uniform integration constant because each starting
sphere is compact. This allows the direction to vary with the observation point.
-/

open Set Filter
open scoped Topology

/-- If the derivative along every outward unit ray tends uniformly to `L`, division of
the primitive by the radius has the same uniform limit. -/
theorem tendsto_div_norm_of_radial_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {u v : E → ℝ} {L : ℝ}
    (hu : ∀ᶠ x in comap (norm : E → ℝ) atTop, ContinuousAt u x)
    (hd : ∀ᶠ s : ℝ in atTop, ∀ θ : E, ‖θ‖ = 1 →
      HasDerivAt (fun t : ℝ => u (t • θ)) (v (s • θ)) s)
    (hv : Tendsto v (comap (norm : E → ℝ) atTop) (𝓝 L)) :
    Tendsto (fun x => u x / ‖x‖) (comap (norm : E → ℝ) atTop) (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / 2
  have he : 0 < e := half_pos hε
  have htail := hu.and ((Metric.tendsto_nhds.mp hv) e he)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp htail)
  obtain ⟨D, hD⟩ := eventually_atTop.mp hd
  let T := max 1 (max S D)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left ..)
  have hST : S ≤ T := (le_max_left ..).trans (le_max_right 1 _)
  have hDT : D ≤ T := (le_max_right ..).trans (le_max_right 1 _)
  have hnorm (s : ℝ) (hs : T ≤ s) (θ : E) (hθ : ‖θ‖ = 1) : ‖s • θ‖ = s := by
    simp [norm_smul, hθ, abs_of_pos (hT.trans_le hs)]
  have hcont : ContinuousOn (fun x => u x - L * T) (Metric.sphere (0 : E) T) := by
    apply ContinuousOn.sub _ continuousOn_const
    intro x hx
    have hxt : ‖x‖ = T := by simpa using hx
    exact (hS T hST x hxt).1.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) T).exists_bound_of_continuousOn hcont
  have hlim : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hlim.eventually (eventually_ge_atTop T),
    hlim.eventually (eventually_gt_atTop (B / e))] with x hr hlarge
  let r := ‖x‖
  have hrpos : 0 < r := hT.trans_le hr
  let θ := r⁻¹ • x
  have hθ : ‖θ‖ = 1 := by
    rw [show θ = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos)]
    exact inv_mul_cancel₀ hrpos.ne'
  have hrec : r • θ = x := by simp [θ, smul_smul, hrpos.ne']
  let w := fun t : ℝ => u (t • θ) - L * t
  have hder (t : ℝ) (ht : T ≤ t) : HasDerivAt w (v (t • θ) - L) t := by
    simpa [w, Pi.sub_def] using (hD t (hDT.trans ht) θ hθ).sub ((hasDerivAt_id t).const_mul L)
  have hbnd (t : ℝ) (ht : T ≤ t) : ‖v (t • θ) - L‖ ≤ e :=
    (hS t (hST.trans ht) (t • θ) (hnorm t ht θ hθ)).2.le
  have hm := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hder t ht).hasDerivWithinAt) hbnd (x := T) (show T ≤ T from le_rfl) (y := r) hr
  have hinit : ‖w T‖ ≤ B := hB (T • θ) (by simpa using hnorm T le_rfl θ hθ)
  have hwr := (norm_add_le (w r - w T) (w T)).trans (add_le_add hm hinit)
  rw [sub_add_cancel, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr)] at hwr
  change |u (r • θ) - L * r| ≤ _ at hwr
  rw [hrec] at hwr
  change dist (u x / r) L < ε
  rw [Real.dist_eq, div_sub' hrpos.ne', abs_div, abs_of_pos hrpos, div_lt_iff₀ hrpos]
  have hBr := (div_lt_iff₀ he).mp hlarge
  rw [mul_comm r L]
  change B < r * e at hBr
  change |u x - L * r| ≤ e * (r - T) + B at hwr
  dsimp [e] at hwr hBr
  nlinarith [mul_pos hε hT]
