/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Local
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.Parameter

/-!
# Local smooth flows with finite-dimensional parameters

A smooth field on an open parameter-phase domain has a smooth local parameter
flow whose orbits stay in the original domain and solve the original field.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.ODE

/-- Localizes the exact parameter-ODE theorem by a genuine smooth extension.
The produced orbit stays in the original open domain and solves the original
field, not merely its cutoff extension. -/
theorem exists_local_parametric_flow
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set (P × X)} (hU : IsOpen U) (F : P × X → X)
    (hF : ContDiffOn ℝ ∞ F U) (p₀ : P) (x₀ : X) (hx₀ : (p₀, x₀) ∈ U) :
    ∃ (rP rX ε : ℝ) (Φ : P × X × ℝ → X),
      0 < rP ∧ 0 < rX ∧ 0 < ε ∧
      (∀ p ∈ Metric.ball p₀ rP, ∀ x ∈ Metric.ball x₀ rX, Φ (p, x, 0) = x) ∧
      (∀ p ∈ Metric.ball p₀ rP, ∀ x ∈ Metric.ball x₀ rX,
        ∀ s ∈ Ioo (-ε) ε,
          (p, Φ (p, x, s)) ∈ U ∧
          HasDerivAt (fun u => Φ (p, x, u)) (F (p, Φ (p, x, s))) s) ∧
      ContDiffOn ℝ ∞ Φ (Metric.ball p₀ rP ×ˢ Metric.ball x₀ rX ×ˢ Ioo (-ε) ε) := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  obtain ⟨G, hG, hGF⟩ := DifferentialGeometry.Analysis.exists_contDiff_extension
    (⊤ : ℕ∞) F (p₀, x₀) ⟨r, hr, hF.mono hrU⟩
  obtain ⟨rP, rX, ε, Φ, hrP, hrX, hε, hinit, hode, hsmooth⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_isLocalFlow_param_contDiffOn_top
      (f := fun (_ : ℝ) (p : P) (x : X) => G (p, x))
      (t₀ := 0) (x₀ := x₀) (lam₀ := p₀)
      (hG.comp (contDiff_snd : ContDiff ℝ ∞ (fun q : ℝ × P × X => q.2)))
  simp only [zero_sub, zero_add] at hode hsmooth
  let D := Metric.ball p₀ rP ×ˢ Metric.ball x₀ rX ×ˢ Ioo (-ε) ε
  have hD : IsOpen D := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod isOpen_Ioo)
  have hcenter : (p₀, x₀, 0) ∈ D :=
    ⟨Metric.mem_ball_self hrP, Metric.mem_ball_self hrX, by constructor <;> linarith⟩
  have hσ : ContinuousAt (fun w : P × X × ℝ => (w.1, Φ w)) (p₀, x₀, 0) :=
    continuousAt_fst.prodMk (hsmooth.contDiffAt (hD.mem_nhds hcenter)).continuousAt
  have hσzero : (p₀, Φ (p₀, x₀, 0)) = (p₀, x₀) := by
    rw [hinit p₀ (Metric.mem_ball_self hrP) x₀ (Metric.mem_ball_self hrX)]
  have hgood : ∀ᶠ w : P × X × ℝ in 𝓝 (p₀, x₀, 0),
      (w.1, Φ w) ∈ U ∧ G (w.1, Φ w) = F (w.1, Φ w) := by
    have hh : ∀ᶠ q : P × X in 𝓝 (p₀, x₀), q ∈ U ∧ G q = F q :=
      Filter.Eventually.and (hU.mem_nhds hx₀) hGF
    exact (hσ.tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl)).eventually
      (by simpa only [hσzero] using hh)
  obtain ⟨δ, hδ, hδgood⟩ := Metric.mem_nhds_iff.mp hgood
  let a := min rP δ
  let b := min rX δ
  let c := min ε δ
  have ha : 0 < a := lt_min hrP hδ
  have hb : 0 < b := lt_min hrX hδ
  have hc : 0 < c := lt_min hε hδ
  have hmaps : Metric.ball p₀ a ×ˢ Metric.ball x₀ b ×ˢ Ioo (-c) c ⊆ D := by
    rintro ⟨p, x, s⟩ ⟨hp, hx, hs⟩
    exact ⟨Metric.ball_subset_ball (min_le_left _ _) hp,
      Metric.ball_subset_ball (min_le_left _ _) hx,
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_left _ _)⟩⟩
  refine ⟨a, b, c, Φ, ha, hb, hc, ?_, ?_, hsmooth.mono hmaps⟩
  · intro p hp x hx
    exact hinit p (Metric.ball_subset_ball (min_le_left _ _) hp)
      x (Metric.ball_subset_ball (min_le_left _ _) hx)
  · intro p hp x hx s hs
    have hm : (p, x, s) ∈ D := hmaps ⟨hp, hx, hs⟩
    have hball : (p, x, s) ∈ Metric.ball (p₀, x₀, 0) δ := by
      rw [← ball_prod_same, ← ball_prod_same]
      refine ⟨Metric.ball_subset_ball (min_le_right _ _) hp,
        Metric.ball_subset_ball (min_le_right _ _) hx, ?_⟩
      rw [Real.ball_zero_eq_Ioo]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hg := hδgood hball
    refine ⟨hg.1, ?_⟩
    rw [← hg.2]
    exact hode p hm.1 x hm.2.1 s hm.2.2

end DifferentialGeometry.Analysis.ODE
