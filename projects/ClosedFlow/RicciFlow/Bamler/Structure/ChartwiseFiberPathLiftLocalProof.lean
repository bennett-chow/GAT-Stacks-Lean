/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartwiseFiberPathLiftChildren

/-! # Child (i-2) of the chartwise fiber path lift, over the Euclidean child (i-1)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
(`Lem_conv_P_star`); Bamler II, arXiv:2008.09298v2, Theorem 9.31. Lemma for 7a-4 (the fiber
lift).

`fiberFlatReachLocal_of_euclidean` proves the named child (i-2) `FiberFlatReachLocalStatement`
(`ChartwiseFiberPathLiftChildren.lean`) over the named child (i-1)
`UniformEuclideanLevelLiftStatement`: in the chart `e = chartAt x`, the Euclidean child is
applied to `Gₙ = Fₙ ∘ e.symm` and `g = f ∘ e.symm` on `O = B(e x, 2r) ⊆ e.target`; the curves
are pushed back by `e.symm`, the compact set is `e.symm(B̄(e x, r))`, and the `g`-speed is
bounded by a bound of the pulled-back metric coefficients on `B̄(e x, r)` times `Λ²`.
`chartwiseFiberPathLift_of_euclidean` then closes the frozen `ChartwiseFiberPathLiftStatement`
over (i-1) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (i-2) over child (i-1).** See the module docstring. -/
theorem fiberFlatReachLocal_of_euclidean (hE : UniformEuclideanLevelLiftStatement) :
    FiberFlatReachLocalStatement.{u} := by
  intro d k N _ _ _ _ g U _ hexh F hF f hf hconv x hx hsub
  set e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have hea : e ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ x
  have hxs : x ∈ e.source := mem_chart_source _ x
  have hz₀ : e x ∈ e.target := e.map_source hxs
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1 e.open_target (e x) hz₀
  have h2r : closedBall (e x) (2 * (R / 4)) ⊆ e.target :=
    (closedBall_subset_ball (by linarith)).trans hRt
  have hO : IsOpen (ball (e x) (2 * (R / 4))) := isOpen_ball
  have hrO : closedBall (e x) (R / 4) ⊆ ball (e x) (2 * (R / 4)) :=
    closedBall_subset_ball (by linarith)
  have hOt : ball (e x) (2 * (R / 4)) ⊆ e.target := ball_subset_closedBall.trans h2r
  have hrt : closedBall (e x) (R / 4) ⊆ e.target := hrO.trans hOt
  let G : ℕ → Fin k → EuclideanSpace ℝ (Fin d) → ℝ := fun n a z => F n a (e.symm z)
  let g₀ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ := fun a z => f a (e.symm z)
  have hsymm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hKimg : IsCompact (e.symm '' closedBall (e x) (2 * (R / 4))) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono h2r)
  have hGs : ∀ᶠ n in atTop, ∀ a, ContDiffOn ℝ ∞ (G n a) (ball (e x) (2 * (R / 4))) := by
    filter_upwards [hexh _ hKimg] with n hn a
    have hmaps : MapsTo e.symm (ball (e x) (2 * (R / 4))) (U n) :=
      fun z hz => hn ⟨z, ball_subset_closedBall hz, rfl⟩
    exact contMDiffOn_iff_contDiffOn.mp ((hF n a).comp (hsymm.mono hOt) hmaps)
  have hgs : ∀ a, ContDiffOn ℝ ∞ (g₀ a) (ball (e x) (2 * (R / 4))) := fun a =>
    contMDiffOn_iff_contDiffOn.mp ((hf a).comp_contMDiffOn (hsymm.mono hOt))
  have hcv : ∀ a, MapCPConvergenceOn (closedBall (e x) (R / 4)) 1 (fun n => G n a) (g₀ a) :=
    fun a => hconv a e hea _ (isCompact_closedBall _ _) hrt 1
  have hg0 : ∀ a, g₀ a (e x) = 0 := fun a => by
    change f a (e.symm (e x)) = 0
    rw [e.left_inv hxs]
    exact hx a
  have hsurj : ∀ v : Fin k → ℝ, ∃ w, ∀ a, fderiv ℝ (g₀ a) (e x) w = v a := by
    intro v
    obtain ⟨w, hw⟩ := hsub v
    refine ⟨mfderiv (𝓡 d) (𝓡 d) e x w, fun a => ?_⟩
    have hga : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (g₀ a) (e x) :=
      (((hf a).comp_contMDiffOn hsymm).contMDiffAt
        (e.open_target.mem_nhds hz₀)).mdifferentiableAt (by simp)
    have he' : MDifferentiableAt (𝓡 d) (𝓡 d) e x := mdifferentiableAt_atlas hea hxs
    have hcomp : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (g₀ a ∘ e) x w =
        mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (g₀ a) (e x) (mfderiv (𝓡 d) (𝓡 d) e x w) :=
      mfderiv_comp_apply x hga he' w
    have hev : (g₀ a ∘ e) =ᶠ[𝓝 x] f a := by
      filter_upwards [e.open_source.mem_nhds hxs] with y hy
      change f a (e.symm (e y)) = f a y
      rw [e.left_inv hy]
    have s1 : fderiv ℝ (g₀ a) (e x) (mfderiv (𝓡 d) (𝓡 d) e x w) =
        mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (g₀ a) (e x) (mfderiv (𝓡 d) (𝓡 d) e x w) := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hev.mfderiv_eq] at hcomp
    exact s1.trans (hcomp.symm.trans (hw a))
  obtain ⟨ρ, hρ, Λ, hlift⟩ := hE d k _ (e x) (R / 4) hO (by linarith) hrO G hGs g₀ hgs hcv hg0
    hsurj
  have hcont : ContinuousOn (pullbackMetricCoefficients g e.symm) (closedBall (e x) (R / 4)) :=
    (g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp)
      e.open_target contMDiffOn_chart_symm).continuousOn.mono hrt
  obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (e x) (R / 4)).exists_bound_of_continuousOn hcont
  have hBg0 : 0 ≤ max Bg 0 := le_max_right _ _
  have key : ∀ u v : N, u ∈ e.source → v ∈ e.source → e u ∈ ball (e x) ρ →
      e v ∈ ball (e x) ρ → (∀ a, f a v = 0) → FiberFlatReach g F u v := by
    intro u v hu hv hub hvb hfv q hq hq0
    have hp : Tendsto (fun n => e (q n)) atTop (𝓝 (e u)) :=
      (e.continuousAt hu).tendsto.comp hq
    have hqs : ∀ᶠ n in atTop, q n ∈ e.source := hq.eventually (e.open_source.mem_nhds hu)
    have hp0 : ∀ᶠ n in atTop, ∀ a, G n a (e (q n)) = 0 := by
      filter_upwards [hq0, hqs] with n h1 h2 a
      change F n a (e.symm (e (q n))) = 0
      rw [e.left_inv h2]
      exact h1 a
    have hgv : ∀ a, g₀ a (e v) = 0 := fun a => by
      change f a (e.symm (e v)) = 0
      rw [e.left_inv hv]
      exact hfv a
    obtain ⟨σ, hσ1, hσev⟩ := hlift (e u) hub (e v) hvb hgv _ hp hp0
    have hend : Tendsto (fun n => e.symm (σ n 1)) atTop (𝓝 v) := by
      have h := (e.continuousAt_symm (e.map_source hv)).tendsto.comp hσ1
      rwa [Function.comp_def, e.left_inv hv] at h
    refine ⟨e.symm '' closedBall (e x) (R / 4),
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hrt),
      max Bg 0 * Λ * Λ, fun n t => e.symm (σ n t), hend, ?_⟩
    filter_upwards [hσev, hqs] with n hn hqn
    obtain ⟨hs, hK, hG, h0, hd, hf0, hf1⟩ := hn
    refine ⟨hsymm.comp_contMDiff (contMDiff_iff_contDiff.mpr hs) (fun t => hrt (hK t)),
      fun t => ⟨σ n t, hK t, rfl⟩, fun t a => hG t a, ?_, fun t ht => ?_, ?_, ?_⟩
    · rw [h0]
      exact e.left_inv hqn
    · have hsm : MDifferentiableAt (𝓡 d) (𝓡 d) e.symm (σ n t) :=
        mdifferentiableAt_atlas_symm hea (hrt (hK t))
      have hσm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) (σ n) t :=
        (hs.differentiable (by simp) t).mdifferentiableAt
      have hder : mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (σ n) t 1 = deriv (σ n) t := by
        rw [mfderiv_eq_fderiv]
        rfl
      have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun s => e.symm (σ n s)) t 1 =
          mfderiv (𝓡 d) (𝓡 d) e.symm (σ n t) (deriv (σ n) t) := by
        rw [show (fun s => e.symm (σ n s)) = e.symm ∘ σ n from rfl,
          mfderiv_comp_apply t hsm hσm, hder]
        rfl
      rw [hm]
      have hw : ‖deriv (σ n) t‖ ≤ Λ := hd t ht
      have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hw
      have hP : ‖pullbackMetricCoefficients g e.symm (σ n t)‖ ≤ max Bg 0 :=
        (hBg _ (hK t)).trans (le_max_left _ _)
      calc g.inner (e.symm (σ n t)) (mfderiv (𝓡 d) (𝓡 d) e.symm (σ n t) (deriv (σ n) t))
            (mfderiv (𝓡 d) (𝓡 d) e.symm (σ n t) (deriv (σ n) t)) =
            pullbackMetricCoefficients g e.symm (σ n t) (deriv (σ n) t) (deriv (σ n) t) := rfl
        _ ≤ ‖pullbackMetricCoefficients g e.symm (σ n t) (deriv (σ n) t) (deriv (σ n) t)‖ :=
          Real.le_norm_self _
        _ ≤ ‖pullbackMetricCoefficients g e.symm (σ n t)‖ * ‖deriv (σ n) t‖ *
            ‖deriv (σ n) t‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ max Bg 0 * Λ * Λ :=
          mul_le_mul (mul_le_mul hP hw (norm_nonneg _) hBg0) hw (norm_nonneg _)
            (mul_nonneg hBg0 hΛ)
    · filter_upwards [hf0] with s hs
      exact (congrArg e.symm hs).trans (e.left_inv hqn)
    · filter_upwards [hf1] with s hs
      exact congrArg e.symm hs
  filter_upwards [e.open_source.mem_nhds hxs,
    (e.continuousAt hxs).preimage_mem_nhds (ball_mem_nhds (e x) hρ)] with y hys hyb hfy
  exact ⟨key x y hxs hys (mem_ball_self hρ) hyb hfy,
    key y x hys hxs hyb (mem_ball_self hρ) hx⟩

/-- **`ChartwiseFiberPathLiftStatement` over the Euclidean child (i-1) alone.** -/
theorem chartwiseFiberPathLift_of_euclidean (hE : UniformEuclideanLevelLiftStatement) :
    ChartwiseFiberPathLiftStatement.{u} :=
  chartwiseFiberPathLift_of_children (fiberFlatReachLocal_of_euclidean hE)

end RicciFlow.Bamler.Structure
