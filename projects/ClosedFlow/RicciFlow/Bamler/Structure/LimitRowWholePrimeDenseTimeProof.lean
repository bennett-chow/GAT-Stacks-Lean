/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseChildren
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseTimeRow
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime

/-! # Kernel time variation at the image of a point of `ℛ*`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430) and Lemma 9.19(a) (`Lem_HK_regular_weak`); Bamler I (`H_n`-centres).

`limitRowWholePrimeDenseTime`: the frozen `LimitRowWholePrimeDenseTimeStatement E`, proved.

Proof. Let `x ∈ ℛ*`, so `a < t(x) < 0`. `radius_lower` on `{x}` gives `r > 0` with
`r ≤ r_Rm(ψ_k x, T_k + t(x))` eventually. The squared curvature radius at a fixed point
varies in time at most like `2 (n² + 1) |Δt|` (`curvatureRadius_sq_le_sq_add_time`), so for
`|t₂ - t(x)| < δ` with `2 (n² + 1) δ < r²/2`, `r/2 < r_Rm(ψ_k x, T_k + t₂)`. For
`t₁ ≤ t₂` within `δ` of `t(x)`, `δ ≤ min(t(x) - a, -t(x))` and `2δ < r²/4`, Lemma 9.19(a) on the
slab pair (`LimitRow.exists_slab_wassersteinOnePrimal_dirac_le`) gives
`d_{W₁}(ν_{(ψ_k x, t₂); t₁}, δ_{ψ_k x}) ≤ C √(2δ) + 2 √(H_n 2δ)`, which is `≤ ε` for `δ` small.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Curvature radius floor at nearby times.** If `r ≤ r_Rm(y, T + t₀)` on a limit row, and
`T + t₀`, `T + t` lie in the row domain with `2 (n² + 1) |t - t₀| < r²/2`, then
`r/2 < r_Rm(y, T + t)`. -/
theorem LimitRow.half_lt_curvatureRadius_of_near {Y : ℝ} (X : LimitRow.{u} E Y) (y : X.M)
    {t₀ t r : ℝ} (hr : 0 < r) (ht₀ : X.T + t₀ ∈ X.D.carrier) (ht : X.T + t ∈ X.D.carrier)
    (hfloor : ENNReal.ofReal r ≤ curvatureRadius X.S y (X.T + t₀))
    (hnear : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |t - t₀| < r ^ 2 / 2) :
    ENNReal.ofReal (r / 2) < curvatureRadius X.S y (X.T + t) := by
  have hcmp := curvatureRadius_sq_le_sq_add_time X.S X.isSolutionOn X.interval X.regular
    ht ht₀ y
  rw [show X.T + t - (X.T + t₀) = t - t₀ by ring] at hcmp
  by_contra hle
  rw [not_lt] at hle
  have h1 : ENNReal.ofReal r ^ 2 ≤ ENNReal.ofReal (r / 2) ^ 2 +
      ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |t - t₀|) :=
    (pow_le_pow_left₀ bot_le hfloor 2).trans
      (hcmp.trans (add_le_add (pow_le_pow_left₀ bot_le hle 2) le_rfl))
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  nlinarith

/-- **Kernel time variation at the image of a point of `ℛ*`** (the frozen
`LimitRowWholePrimeDenseTimeStatement E`): see the module docstring. -/
theorem limitRowWholePrimeDenseTime : LimitRowWholePrimeDenseTimeStatement.{u} E := by
  intro _ Y Z _ φ R C _ a M hstart _ hI hIn hcompat D x hx ε hε
  obtain ⟨hsw, -⟩ := id hx
  obtain ⟨r, hr, hrk⟩ := D.radius_lower {x} isCompact_singleton (singleton_subset_iff.2 hx)
  obtain ⟨Cw, hCw, hW⟩ := LimitRow.exists_slab_wassersteinOnePrimal_dirac_le.{u} (E := E)
  set cR : ℝ := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) with hcR
  have hcR0 : 0 ≤ cR := by positivity
  set Hn' : ℝ := Hn (Module.finrank ℝ E) with hHn'
  have hHn0 : 0 ≤ Hn' := (Hn_pos _).le
  -- the real target `e ≤ ε`
  set e : ℝ := (min ε 1).toReal with he_def
  have he : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have hee : ENNReal.ofReal e ≤ ε := by
    rw [he_def, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  -- the choice of `δ`
  set f : ℝ → ℝ := fun δ => Cw * Real.sqrt (2 * δ) + 2 * Real.sqrt (Hn' * (2 * δ)) with hf
  have ev : ∀ (g : ℝ → ℝ) (c : ℝ), Continuous g → g 0 = 0 → 0 < c →
      ∀ᶠ δ in 𝓝 (0 : ℝ), g δ < c := fun g c hg h0 hc =>
    (hg.tendsto 0).eventually_lt_const (by rw [h0]; exact hc)
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < (x.time : ℝ) - a ∧ δ < -(x.time : ℝ) ∧
      cR * δ < r ^ 2 / 2 ∧ 2 * δ < (r / 2) ^ 2 ∧ f δ < e := by
    refine (ev id _ continuous_id rfl (by linarith [hsw.1])).and
      ((ev id _ continuous_id rfl (by linarith [hsw.2])).and
      ((ev (fun δ => cR * δ) _ (by fun_prop) (mul_zero _) (by positivity)).and
      ((ev (fun δ => 2 * δ) _ (by fun_prop) (mul_zero _) (by positivity)).and
      (ev f _ (by rw [hf]; fun_prop) (by simp [hf]) he))))
  obtain ⟨δ, ⟨hδa, hδ0, hδr, hδr2, hδf⟩, hδ⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  have hδ : 0 < δ := hδ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hrk, eventually_ge_atTop M] with k hk hkM
  intro y₁ y₂ h₁ h₂ ht₁ ht₂ h
  have hfloor := hk x rfl
  have hsk : (Z (φ k)).shiftStart < a := by
    have := hstart (k - M)
    rwa [Nat.sub_add_cancel hkM] at this
  have h₁₂ : ((y₁.time : ℝ)) ≤ y₂.time := h
  have ht₁' := abs_lt.1 ht₁
  have ht₂' := abs_lt.1 ht₂
  have hs₁ : (Z (φ k)).shiftStart < (y₁.time : ℝ) := by linarith
  have ha₂ : (y₂.time : ℝ) < 0 := by linarith
  have hgap : (y₂.time : ℝ) - y₁.time ≤ (r / 2) ^ 2 := by linarith
  have hmem : ∀ s : ℝ, (Z (φ k)).shiftStart ≤ s → s ≤ 0 → (Z (φ k)).T + s ∈ (Z (φ k)).D.carrier :=
    fun s hs1 hs2 => (Z (φ k)).window
      ⟨by have := (Z (φ k)).shiftStart_eq; linarith, by linarith⟩
  have hrad : ENNReal.ofReal (r / 2) <
      curvatureRadius (Z (φ k)).S y₂.point.val ((Z (φ k)).T + y₂.time) := by
    rw [h₂]
    refine (Z (φ k)).half_lt_curvatureRadius_of_near (D.map k x) hr
      (hmem _ (by linarith) hsw.2.le) (hmem _ (by linarith) ha₂.le) hfloor ?_
    have habs : |(y₂.time : ℝ) - x.time| ≤ δ := ht₂.le
    calc cR * |(y₂.time : ℝ) - x.time| ≤ cR * δ := mul_le_mul_of_nonneg_left habs hcR0
      _ < r ^ 2 / 2 := hδr
  have hb := hW (Z (φ k)) y₂ y₁ h (h₂.trans h₁.symm) hs₁ ha₂ (half_pos hr) hgap hrad
  refine hb.trans ((ENNReal.ofReal_le_ofReal ?_).trans hee)
  have hτ : (y₂.time : ℝ) - y₁.time ≤ 2 * δ := by linarith
  have hs1 : Real.sqrt ((y₂.time : ℝ) - y₁.time) ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt hτ
  have hs2 : Real.sqrt (Hn' * ((y₂.time : ℝ) - y₁.time)) ≤ Real.sqrt (Hn' * (2 * δ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ hHn0)
  have : f δ = Cw * Real.sqrt (2 * δ) + 2 * Real.sqrt (Hn' * (2 * δ)) := rfl
  nlinarith [mul_le_mul_of_nonneg_left hs1 hCw.le]

end RicciFlow.Bamler.Structure
