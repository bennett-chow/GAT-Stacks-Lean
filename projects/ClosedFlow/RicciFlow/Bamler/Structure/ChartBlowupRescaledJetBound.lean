/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetCore

/-! # The jet bounds of the rescaled densities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. We prove the frozen child `ChartBlowupRescaledJetBoundStatement`
(`chartBlowupRescaledJetBound`): on `[a, b] × B̄(0, R)`, `a > 0`, the mixed jets
`∂_y^j ∂_T^k u_n` (time derivatives within `[a, b]`) are eventually bounded.

Proof. With `T₀ = (a + b) / 2` and `η = b / 2` (so `0 < η < T₀` and
`[a, b] ⊆ (T₀ - η, T₀ + η)`), the shifted densities `w_n(σ, z) = u_n(T₀ + σ, z)` are eventually
uniformly smooth on `(-η, η) × B(0, |R| + 1)` (`blowupShifted_uniformlySmooth`). Hence the full
within-jets of `u_n = w_n(· - T₀, ·)` on `[a, b] × B(0, |R| + 1)` are eventually bounded on the
compact `[a, b] × B̄(0, R)`, and the proved `exists_mixed_jet_bound_of_full` bounds the mixed
jets.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Topology Manifold ContDiff ENNReal

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **The jet bounds of the rescaled densities** (the bound half of conjunct (J)). -/
theorem chartBlowupRescaledJetBound : ChartBlowupRescaledJetBoundStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs a b R ha hab
    k j
  set T₀ := (a + b) / 2 with hT₀
  set η := b / 2 with hη
  set R' := |R| + 1 with hR'
  have hη0 : 0 < η := by rw [hη]; linarith
  have hηT : η < T₀ := by rw [hη, hT₀]; linarith
  have hU := blowupShifted_uniformlySmooth hRF ht p hv hv0 hmass L hL hτs0 hτs hη0 hηT R'
  set W := Ioo (-η) η ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R' with hW
  have hWo : IsOpen W := isOpen_Ioo.prod isOpen_ball
  have hRR' : closedBall (0 : EuclideanSpace ℝ (Fin m)) R ⊆ ball 0 R' :=
    closedBall_subset_ball (by rw [hR']; linarith [le_abs_self R])
  set Q := Icc (a - T₀) (b - T₀) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) R with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQW : Q ⊆ W := fun q hq => ⟨⟨by rw [hη]; linarith [hq.1.1], by rw [hη]; linarith [hq.1.2]⟩,
    hRR' hq.2⟩
  obtain ⟨C, hC⟩ := EventuallyUniformlySmoothOnVec.bounds_le (hU.2 Q hQc hQW) (k + j)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.1.and hC)
  -- the translated family
  set f : ℕ → ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun i q =>
    blowupRescaled p L v t τs (i + N) q.1 q.2 with hf
  have hfw : ∀ i, f i = fun q => blowupShifted p L v t τs T₀ (i + N) (q - (T₀, 0)) := by
    intro i
    funext q
    simp only [hf, blowupShifted, Prod.fst_sub, Prod.snd_sub, sub_zero, add_sub_cancel]
  set O := Ioo (T₀ - η) (T₀ + η) ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R' with hO
  have hOo : IsOpen O := isOpen_Ioo.prod isOpen_ball
  have hOW : ∀ q ∈ O, q - (T₀, 0) ∈ W := fun q hq =>
    ⟨⟨by simp only [Prod.fst_sub]; linarith [hq.1.1],
      by simp only [Prod.fst_sub]; linarith [hq.1.2]⟩, by simpa using hq.2⟩
  have hfO : ∀ i, ContDiffOn ℝ ∞ (f i) O := by
    intro i
    rw [hfw i]
    exact (hN (i + N) (by omega)).1.comp (by fun_prop) (fun q hq => hOW q hq)
  have hIO : Icc a b ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R' ⊆ O := fun q hq =>
    ⟨⟨by rw [hη, hT₀]; linarith [hq.1.1], by rw [hη, hT₀]; linarith [hq.1.2]⟩, hq.2⟩
  have hS : Icc a b ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m)) R ⊆
      Icc a b ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R' :=
    fun q hq => ⟨hq.1, hRR' hq.2⟩
  have hb : ∀ k' ≤ k + j, ∃ B : ℝ, ∀ i, ∀ q ∈ Icc a b ×ˢ closedBall
      (0 : EuclideanSpace ℝ (Fin m)) R,
      ‖iteratedFDerivWithin ℝ k' (f i) (Icc a b ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R') q‖ ≤
        B := by
    intro k' hk'
    refine ⟨C, fun i q hq => ?_⟩
    have hqO : q ∈ O := hIO (hS hq)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv
      ((uniqueDiffOn_Icc hab).prod isOpen_ball.uniqueDiffOn)
      (((hfO i).contDiffAt (hOo.mem_nhds hqO)).of_le (by exact_mod_cast le_top)) (hS hq),
      hfw i, iteratedFDeriv_comp_sub]
    refine (hN (i + N) (by omega)).2 k' hk' _ ⟨⟨?_, ?_⟩, by simpa using hq.2⟩
    · simp only [Prod.fst_sub]; linarith [hq.1.1]
    · simp only [Prod.fst_sub]; linarith [hq.1.2]
  obtain ⟨B, hB⟩ := exists_mixed_jet_bound_of_full (uniqueDiffOn_Icc hab) isOpen_ball hS f
    (fun i => (hfO i).mono hIO) k j hb
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn T hT x hx
  have h := hB (n - N) (T, x) ⟨hT, hx⟩
  simp only [hf, Nat.sub_add_cancel hn] at h
  exact h

end RicciFlow.Bamler.Structure
