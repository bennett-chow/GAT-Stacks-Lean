/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ScalarProof

/-! # Theorem 15.69 (Sc-1a): row Nash convergence forces `𝒲 → W` on compact scale intervals

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69, second paragraph
(l.5609–5611), "as in the proof of `Prop_NN_almost_constant_selfsimilar`" (l.2346), with
`Prop_NN_basic_properties` (`eq_ddt_2_NN`: `d/dτ (τ𝒩(τ)) = 𝒲(τ)`, `𝒲` nonincreasing in `τ`).

`thm1569RowWEntropyOfNash` proves `Thm1569RowWEntropyOfNashStatement`. On a row containing the
slab `[T - 2τ₀, T]`, the proved derivative `scale_pointedNashEntropy_hasDerivWithinAt` and the
proved monotonicity `pointedWEntropy_antitoneOn_scale` give the secant bracket
`(L - τ)𝒲(L) ≤ L𝒩(L) - τ𝒩(τ) ≤ (L - τ)𝒲(τ)` (`secant_bracket_of_antitone_deriv`, pure real
analysis). For `τ ∈ [δτ₀, τ₀]`:
`(2τ₀𝒩(2τ₀) - τ₀𝒩(τ₀))/τ₀ ≤ 𝒲(τ₀) ≤ 𝒲(τ) ≤ 𝒲(δτ₀) ≤ (δτ₀𝒩(δτ₀) - (δτ₀/2)𝒩(δτ₀/2))/(δτ₀/2)`,
and both outer quotients tend to `W`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Secant bracket.** If `F' = w` within `(0, A]` and `w` is antitone there, then for
`0 < τ ≤ L ≤ A` the increment `F L - F τ` lies between `(L - τ) w L` and `(L - τ) w τ`. -/
theorem secant_bracket_of_antitone_deriv {F w : ℝ → ℝ} {A : ℝ}
    (hd : ∀ r ∈ Ioc 0 A, HasDerivWithinAt F (w r) (Ioc 0 A) r)
    (hw : AntitoneOn w (Ioc 0 A)) {τ L : ℝ} (hτ : 0 < τ) (hτL : τ ≤ L) (hL : L ≤ A) :
    (L - τ) * w L ≤ F L - F τ ∧ F L - F τ ≤ (L - τ) * w τ := by
  have hsub : Icc τ L ⊆ Ioc 0 A := fun _ hv => ⟨hτ.trans_le hv.1, hv.2.trans hL⟩
  have hτm : τ ∈ Ioc 0 A := hsub ⟨le_rfl, hτL⟩
  have hLm : L ∈ Ioc 0 A := hsub ⟨hτL, le_rfl⟩
  have hdG (c : ℝ) (v : ℝ) (hv : v ∈ Icc τ L) :
      HasDerivWithinAt (fun r => F r - r * c) (w v - c) (Icc τ L) v := by
    have h : HasDerivWithinAt (fun r => F r - r * c) (w v - 1 * c) (Icc τ L) v :=
      ((hd v (hsub hv)).mono hsub).sub ((hasDerivWithinAt_id v (Icc τ L)).mul_const c)
    rwa [one_mul] at h
  have hmono : MonotoneOn (fun r => F r - r * w L) (Icc τ L) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun v hv => (hdG _ v hv).continuousWithinAt)
      (fun v hv => (hdG _ v (interior_subset hv)).mono interior_subset)
      (fun v hv => sub_nonneg.mpr (hw (hsub (interior_subset hv)) hLm
        (interior_subset hv).2))
  have hanti : AntitoneOn (fun r => F r - r * w τ) (Icc τ L) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun v hv => (hdG _ v hv).continuousWithinAt)
      (fun v hv => (hdG _ v (interior_subset hv)).mono interior_subset)
      (fun v hv => sub_nonpos.mpr (hw hτm (hsub (interior_subset hv))
        (interior_subset hv).1))
  have h1 := hmono ⟨le_rfl, hτL⟩ ⟨hτL, le_rfl⟩ hτL
  have h2 := hanti ⟨le_rfl, hτL⟩ ⟨hτL, le_rfl⟩ hτL
  dsimp only at h1 h2
  constructor <;> nlinarith only [h1, h2]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **Row secant bracket.** On a limit row containing the slab `[T - A, T]`, scale times pointed
Nash entropy has `W`-bracketed increments: for `0 < τ ≤ L ≤ A`,
`(L - τ)𝒲(L) ≤ L𝒩(L) - τ𝒩(τ) ≤ (L - τ)𝒲(τ)`, and `𝒲` is antitone on `(0, A]`. -/
theorem limitRow_secant_bracket {Y : ℝ} (X : LimitRow.{u} E Y) {A : ℝ} (hA : 0 < A)
    (hslab : Icc (X.T - A) X.T ⊆ X.D.carrier) :
    AntitoneOn (fun r => densityWEntropy (X.S.base.metric (X.T - r)) r
        (fun y => X.K X.p X.T y (X.T - r))) (Ioc 0 A) ∧
      ∀ τ L : ℝ, 0 < τ → τ ≤ L → L ≤ A →
        (L - τ) * densityWEntropy (X.S.base.metric (X.T - L)) L
            (fun y => X.K X.p X.T y (X.T - L)) ≤
          L * pointedNashEntropy X.S.base.metric X.K (X.T - L) X.T X.p -
            τ * pointedNashEntropy X.S.base.metric X.K (X.T - τ) X.T X.p ∧
        L * pointedNashEntropy X.S.base.metric X.K (X.T - L) X.T X.p -
            τ * pointedNashEntropy X.S.base.metric X.K (X.T - τ) X.T X.p ≤
          (L - τ) * densityWEntropy (X.S.base.metric (X.T - τ)) τ
            (fun y => X.K X.p X.T y (X.T - τ)) := by
  have hlt : X.T - A < X.T := sub_lt_self _ hA
  have hK := X.kernel _ _ hlt hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn X.flow.metric_local_extension hslab
  have hflow : Ioo (X.T - A) X.T ⊆ X.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans X.regular
  have hIoc : Ioc (0 : ℝ) (X.T - (X.T - A)) = Ioc 0 A := by rw [sub_sub_cancel]
  have hw : AntitoneOn (fun r => densityWEntropy (X.S.base.metric (X.T - r)) r
      (fun y => X.K X.p X.T y (X.T - r))) (Ioc 0 A) := by
    have h := pointedWEntropy_antitoneOn_scale X.S X.isSolutionOn hK hg le_rfl hflow hslab X.p
    rwa [hIoc] at h
  have hd : ∀ r ∈ Ioc 0 A, HasDerivWithinAt
      (fun r => r * pointedNashEntropy X.S.base.metric X.K (X.T - r) X.T X.p)
      (densityWEntropy (X.S.base.metric (X.T - r)) r (fun y => X.K X.p X.T y (X.T - r)))
      (Ioc 0 A) r := by
    intro r hr
    have h := scale_pointedNashEntropy_hasDerivWithinAt X.S X.isSolutionOn hK hg le_rfl hflow
      hslab (by rw [hIoc]; exact hr) X.p
    rwa [hIoc] at h
  exact ⟨hw, fun τ L hτ hτL hL => secant_bracket_of_antitone_deriv hd hw hτ hτL hL⟩

/-- **(Sc-1a) proved.** Row Nash entropies converging to `W` at every scale force `𝒲` to be
`δ`-close to `W` on `[δτ₀, τ₀]` eventually. -/
theorem thm1569RowWEntropyOfNash : Thm1569RowWEntropyOfNashStatement.{u} E := by
  intro _ Y X hX W hN τ₀ hτ₀ δ hδ
  have hs : 0 < δ * τ₀ := mul_pos hδ hτ₀
  have hs2 : 0 < δ * τ₀ / 2 := half_pos hs
  have h2 : 0 < 2 * τ₀ := by positivity
  have hU : Tendsto (fun k => δ * τ₀ * pointedNashEntropy (X k).S.base.metric (X k).K
      ((X k).T - δ * τ₀) (X k).T (X k).p - δ * τ₀ / 2 * pointedNashEntropy
        (X k).S.base.metric (X k).K ((X k).T - δ * τ₀ / 2) (X k).T (X k).p) atTop
      (𝓝 (δ * τ₀ * W - δ * τ₀ / 2 * W)) :=
    ((hN _ hs).const_mul _).sub ((hN _ hs2).const_mul _)
  have hL : Tendsto (fun k => 2 * τ₀ * pointedNashEntropy (X k).S.base.metric (X k).K
      ((X k).T - 2 * τ₀) (X k).T (X k).p - τ₀ * pointedNashEntropy
        (X k).S.base.metric (X k).K ((X k).T - τ₀) (X k).T (X k).p) atTop
      (𝓝 (2 * τ₀ * W - τ₀ * W)) :=
    ((hN _ h2).const_mul _).sub ((hN _ hτ₀).const_mul _)
  have hUlt : δ * τ₀ * W - δ * τ₀ / 2 * W < δ * τ₀ / 2 * (W + δ) := by
    nlinarith only [mul_pos hs2 hδ]
  have hLlt : τ₀ * (W - δ) < 2 * τ₀ * W - τ₀ * W := by
    nlinarith only [mul_pos hτ₀ hδ]
  filter_upwards [thm1569_eventually_slab hX h2, hU.eventually (gt_mem_nhds hUlt),
    hL.eventually (lt_mem_nhds hLlt)] with k hk hUk hLk
  intro τ hτ
  obtain ⟨hw, hbr⟩ := limitRow_secant_bracket (X k) h2 hk
  have hδτ : δ * τ₀ ≤ τ₀ := hτ.1.trans hτ.2
  have hτpos : 0 < τ := hs.trans_le hτ.1
  have hup := (hbr (δ * τ₀ / 2) (δ * τ₀) hs2 (by linarith) (by linarith)).1
  have hlo := (hbr τ₀ (2 * τ₀) hτ₀ (by linarith) le_rfl).2
  have hm1 := hw ⟨hs, hτ.1.trans (hτ.2.trans (by linarith))⟩
    ⟨hτpos, hτ.2.trans (by linarith)⟩ hτ.1
  have hm2 := hw ⟨hτpos, hτ.2.trans (by linarith)⟩ ⟨hτ₀, by linarith⟩ hτ.2
  have hWup : densityWEntropy ((X k).S.base.metric ((X k).T - δ * τ₀)) (δ * τ₀)
      (fun y => (X k).K (X k).p (X k).T y ((X k).T - δ * τ₀)) < W + δ := by
    refine lt_of_mul_lt_mul_left ?_ hs2.le
    rw [show δ * τ₀ - δ * τ₀ / 2 = δ * τ₀ / 2 by ring] at hup
    exact hup.trans_lt hUk
  have hWlo : W - δ < densityWEntropy ((X k).S.base.metric ((X k).T - τ₀)) τ₀
      (fun y => (X k).K (X k).p (X k).T y ((X k).T - τ₀)) := by
    refine lt_of_mul_lt_mul_left ?_ hτ₀.le
    rw [show 2 * τ₀ - τ₀ = τ₀ by ring] at hlo
    exact hLk.trans_le hlo
  dsimp only at hm1 hm2
  rw [abs_le]
  constructor <;> linarith

end RicciFlow.Bamler.Structure
