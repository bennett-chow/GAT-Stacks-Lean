/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.QuantitativeInverse
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Common-domain inverse branches for arbitrary topological parameter spaces. -/
noncomputable section
open Set Metric Filter Topology
open scoped NNReal
namespace ParametricInverse
variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_normalization (A : E ≃L[ℝ] E) :
    Continuous (fun D : E →L[ℝ] E =>
      ‖ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp D‖) :=
  (continuous_const.sub (continuous_const.clm_comp continuous_id)).norm

private theorem normalization_zero (A : E ≃L[ℝ] E) :
    ‖ContinuousLinearMap.id ℝ E -
      A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap‖ = 0 := by
  apply norm_eq_zero.mpr
  ext x
  exact sub_eq_zero.mpr (A.symm_apply_apply x).symm

omit [NormedSpace ℝ E] in
private theorem product_neighborhood_lt (f : P × E → ℝ) {p : P} {a : E} {c : ℝ}
    (hf : ContinuousAt f (p, a)) (hc : f (p, a) < c) :
    ∃ U : Set P, ∃ W : Set E, IsOpen U ∧ p ∈ U ∧ IsOpen W ∧ a ∈ W ∧
      ∀ q ∈ U, ∀ x ∈ W, f (q, x) < c := by
  have hn : {z | f z < c} ∈ 𝓝 (p, a) := hf.eventually_lt continuousAt_const hc
  obtain ⟨U, W, hU, hp, hW, ha, hprod⟩ := mem_nhds_prod_iff'.mp hn
  exact ⟨U, W, hU, hp, hW, ha, fun q hq x hx => hprod ⟨hq, hx⟩⟩

private theorem derivative_neighborhood (F : P → E → E) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) (p₀ : P)
    (hDF : ContinuousOn (fun q : P × E => fderiv ℝ (F q.1) q.2) (univ ×ˢ Ω))
    (A : E ≃L[ℝ] E) (hA : fderiv ℝ (F p₀) a = A.toContinuousLinearMap) :
    ∃ U : Set P, ∃ W : Set E, IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ a ∈ W ∧
      ∀ p ∈ U, ∀ x ∈ W,
        ‖ContinuousLinearMap.id ℝ E -
          A.symm.toContinuousLinearMap.comp (fderiv ℝ (F p) x)‖ < (1 / 2 : ℝ) := by
  have hd : ContinuousAt (fun q : P × E => fderiv ℝ (F q.1) q.2) (p₀, a) :=
    (hDF (p₀, a) ⟨mem_univ _, ha⟩).continuousAt
      ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, ha⟩)
  have he : ContinuousAt (fun q : P × E =>
      ‖ContinuousLinearMap.id ℝ E -
        A.symm.toContinuousLinearMap.comp (fderiv ℝ (F q.1) q.2)‖) (p₀, a) :=
    (continuous_normalization A).continuousAt.comp hd
  apply product_neighborhood_lt _ he
  rw [hA, normalization_zero]
  norm_num

private theorem center_neighborhood (F : P → E → E) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) (p₀ : P)
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Ω))
    (A : E ≃L[ℝ] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, ‖A.symm (F p a - F p₀ a)‖ < ε := by
  have hf : ContinuousAt (Function.uncurry F) (p₀, a) :=
    (hF (p₀, a) ⟨mem_univ _, ha⟩).continuousAt
      ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, ha⟩)
  have hfa : ContinuousAt (fun p : P => F p a) p₀ :=
    hf.comp (f := fun p : P => (p, a))
      (continuousAt_id.prodMk continuousAt_const)
  have hc : ContinuousAt (fun p => ‖A.symm (F p a - F p₀ a)‖) p₀ :=
    (A.symm.continuous.continuousAt.comp (hfa.sub_const (F p₀ a))).norm
  have hcent : {p | ‖A.symm (F p a - F p₀ a)‖ < ε} ∈ 𝓝 p₀ := by
    apply hc.eventually_lt continuousAt_const
    simpa only [sub_self, map_zero, norm_zero] using hε
  obtain ⟨U, hsub, hU, hp⟩ := mem_nhds_iff.mp hcent
  exact ⟨U, hU, hp, fun p hp => hsub hp⟩

/-- Continuity of the actual first derivative gives one uniform contraction neighborhood. -/
theorem exists_uniform_bounds (F : P → E → E) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) (p₀ : P)
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Ω))
    (hDF : ContinuousOn (fun q : P × E => fderiv ℝ (F q.1) q.2) (univ ×ˢ Ω))
    (A : E ≃L[ℝ] E) (hA : fderiv ℝ (F p₀) a = A.toContinuousLinearMap) :
    ∃ r > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ closedBall a (2 * r) ⊆ Ω ∧
      (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
        ‖ContinuousLinearMap.id ℝ E -
          A.symm.toContinuousLinearMap.comp (fderiv ℝ (F p) x)‖ ≤ (1 / 2 : ℝ)) ∧
      (∀ p ∈ U, ‖A.symm (F p a - F p₀ a)‖ < r / 8) := by
  obtain ⟨U₁, W, hU₁, hp₁, hW, haW, hprod⟩ :=
    derivative_neighborhood F hΩ ha p₀ hDF A hA
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    ((hW.inter hΩ).mem_nhds ⟨haW, ha⟩)
  let r := δ / 4
  have hr : 0 < r := div_pos hδ (by norm_num)
  have hball : closedBall a (2 * r) ⊆ W ∩ Ω := by
    intro x hx
    apply hδsub
    rw [mem_ball]
    have hx' : dist x a ≤ 2 * r := hx
    dsimp [r] at hx'
    linarith only [hx', hδ]
  obtain ⟨U₂, hU₂, hp₂, hcent⟩ :=
    center_neighborhood F hΩ ha p₀ hF A (div_pos hr (by norm_num : (0 : ℝ) < 8))
  refine ⟨r, hr, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hp₁, hp₂⟩,
    fun x hx => (hball hx).2, ?_, ?_⟩
  · intro p hp x hx
    exact (hprod p hp.1 x (hball hx).1).le
  · intro p hp
    exact hcent p hp.2

variable [CompleteSpace E]

/-- Residual estimates prove joint continuity of the actual ball inverse. -/
theorem continuousOn_inverse (F : P → E → E) (A : E ≃L[ℝ] E) (a : E)
    {r : ℝ} (hr : 0 < r) (θ : ℝ≥0) (hθ : θ < 1) {U : Set P} {V : Set E}
    (hF : ∀ x ∈ closedBall a r, ContinuousOn (fun p => F p x) U)
    (hf : ∀ p ∈ U, ∀ x ∈ closedBall a r, DifferentiableAt ℝ (F p) x)
    (hD : ∀ p ∈ U, ∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ E -
        A.symm.toContinuousLinearMap.comp (fderiv ℝ (F p) x)‖ ≤ θ)
    (hy : ∀ p ∈ U, ∀ y ∈ V, ‖A.symm (F p a - y)‖ < (1 - θ) * r) :
    ContinuousOn (fun q : P × E => QuantitativeInverse.inverse (F q.1) a r q.2)
      (U ×ˢ V) := by
  intro q₀ hq₀
  let z := QuantitativeInverse.inverse (F q₀.1) a r q₀.2
  have hz := QuantitativeInverse.inverse_spec (F q₀.1) A a hr θ hθ
    (hf q₀.1 hq₀.1) (hD q₀.1 hq₀.1) q₀.2 (hy q₀.1 hq₀.1 q₀.2 hq₀.2)
  have hc : ContinuousWithinAt (fun q : P × E =>
      ‖A.symm (F q.1 z - q.2)‖ / (1 - (θ : ℝ))) (U ×ˢ V) q₀ := by
    have hp : ContinuousWithinAt (fun q : P × E => F q.1 z) (U ×ˢ V) q₀ :=
      (hF z hz.1 q₀.1 hq₀.1).comp continuousWithinAt_fst
        (fun _ hq => hq.1)
    exact ((A.symm.continuous.continuousAt.comp_continuousWithinAt
      (hp.sub continuousWithinAt_snd)).norm).div_const _
  have hc0 : Tendsto (fun q : P × E => ‖A.symm (F q.1 z - q.2)‖ / (1 - (θ : ℝ)))
      (𝓝[U ×ˢ V] q₀) (𝓝 0) := by
    have hzf : F q₀.1 z = q₀.2 := hz.2.1
    simpa only [hzf, sub_self, map_zero, norm_zero, zero_div] using hc.tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hc0
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (QuantitativeInverse.inverse_spec (F q.1) A a hr θ hθ
    (hf q.1 hq.1) (hD q.1 hq.1) q.2 (hy q.1 hq.1 q.2 hq.2)).2.2 z hz.1

/-- The common target uses the inverse base derivative, without division by its norm. -/
def target (A : E ≃L[ℝ] E) (y₀ : E) (r : ℝ) : Set E :=
  {y | ‖A.symm (y - y₀)‖ < r / 8}

/-- Continuity of the forward family and its derivative produces actual common inverse branches. -/
theorem exists_common_inverse (F : P → E → E) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) (p₀ : P)
    (hf : ∀ p, ∀ x ∈ Ω, DifferentiableAt ℝ (F p) x)
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Ω))
    (hDF : ContinuousOn (fun q : P × E => fderiv ℝ (F q.1) q.2) (univ ×ˢ Ω))
    (A : E ≃L[ℝ] E) (hA : fderiv ℝ (F p₀) a = A.toContinuousLinearMap) :
    ∃ r > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ closedBall a (2 * r) ⊆ Ω ∧
      IsOpen (target A (F p₀ a) r) ∧ F p₀ a ∈ target A (F p₀ a) r ∧
      (∀ p ∈ U, ‖A.symm (F p a - F p₀ a)‖ < r / 8) ∧
      (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
        ‖ContinuousLinearMap.id ℝ E -
          A.symm.toContinuousLinearMap.comp (fderiv ℝ (F p) x)‖ ≤ (1 / 2 : ℝ)) ∧
      ∃ G : P → E → E,
        ContinuousOn (Function.uncurry G) (U ×ˢ target A (F p₀ a) r) ∧
        (∀ p ∈ U, ∀ y ∈ target A (F p₀ a) r,
          G p y ∈ ball a (r / 2) ∧ F p (G p y) = y ∧
            ∀ x ∈ closedBall a r, F p x = y → G p y = x) ∧
        (∀ p ∈ U, ∀ x ∈ ball a r,
          F p x ∈ target A (F p₀ a) r → G p (F p x) = x) ∧
        (∀ p ∈ U, target A (F p₀ a) r ⊆ F p '' ball a r) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
          (fderiv ℝ (F p) x).IsInvertible ∧
            ‖(fderiv ℝ (F p) x).inverse‖ ≤
              ‖A.symm.toContinuousLinearMap‖ / (1 - (1 / 2 : ℝ))) := by
  obtain ⟨r, hr, U, hU, hp₀, hball, hD, hcent⟩ :=
    exists_uniform_bounds F hΩ ha p₀ hF hDF A hA
  let V := target A (F p₀ a) r
  have hV : IsOpen V := isOpen_lt
    ((A.symm.continuous.comp (continuous_id.sub continuous_const)).norm) continuous_const
  have hy₀ : F p₀ a ∈ V := by
    simp only [V, target, mem_ofPred_eq, sub_self, map_zero, norm_zero]
    positivity
  have hsub : closedBall a r ⊆ closedBall a (2 * r) := closedBall_subset_closedBall (by linarith)
  have hfs (p : P) : ∀ x ∈ closedBall a r, DifferentiableAt ℝ (F p) x :=
    fun x hx => hf p x (hball (hsub hx))
  have hres (p : P) (hp : p ∈ U) (y : E) (hy : y ∈ V) :
      ‖A.symm (F p a - y)‖ < r / 4 := by
    have hy' : ‖A.symm (y - F p₀ a)‖ < r / 8 := hy
    have he : A.symm (F p a - y) =
        A.symm (F p a - F p₀ a) - A.symm (y - F p₀ a) := by
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    have hn := norm_sub_le (A.symm (F p a - F p₀ a)) (A.symm (y - F p₀ a))
    linarith [hcent p hp]
  have hres' (p : P) (hp : p ∈ U) (y : E) (hy : y ∈ V) :
      ‖A.symm (F p a - y)‖ < (1 - ((1 / 2 : ℝ≥0) : ℝ)) * r := by
    change ‖A.symm (F p a - y)‖ < (1 - (1 / 2 : ℝ)) * r
    linarith only [hres p hp y hy, hr]
  let G : P → E → E := fun p y => QuantitativeInverse.inverse (F p) a r y
  have hspec (p : P) (hp : p ∈ U) (y : E) (hy : y ∈ V) :=
    QuantitativeInverse.inverse_spec (F p) A a hr (1 / 2) (by norm_num)
      (hfs p) (fun x hx => by simpa using hD p hp x (hsub hx)) y (hres' p hp y hy)
  have hsmall (p : P) (hp : p ∈ U) (y : E) (hy : y ∈ V) : G p y ∈ ball a (r / 2) := by
    have he := (hspec p hp y hy).2.2 a (mem_closedBall_self hr.le)
    rw [mem_ball, dist_eq_norm]
    dsimp [G]
    change ‖QuantitativeInverse.inverse (F p) a r y - a‖ ≤
      ‖A.symm (F p a - y)‖ / (1 - (1 / 2 : ℝ)) at he
    norm_num only at he
    linarith only [he, hres p hp y hy]
  have hcont : ContinuousOn (Function.uncurry G) (U ×ˢ V) := by
    apply continuousOn_inverse F A a hr (1 / 2) (by norm_num)
    · intro x hx p hp
      exact (hF (p, x) ⟨mem_univ _, hball (hsub hx)⟩).comp (f := fun q : P => (q, x))
        (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
        (fun q _ => ⟨mem_univ q, hball (hsub hx)⟩)
    · exact fun p _ => hfs p
    · intro p hp x hx
      simpa using hD p hp x (hsub hx)
    · exact hres'
  refine ⟨r, hr, U, hU, hp₀, hball, hV, hy₀, hcent, hD, G, hcont, ?_, ?_, ?_, ?_⟩
  · intro p hp y hy
    refine ⟨hsmall p hp y hy, (hspec p hp y hy).2.1, ?_⟩
    intro x hx hxy
    exact QuantitativeInverse.inverse_unique (F p) A a hr (1 / 2) (by norm_num)
      (hfs p) (fun x hx => by simpa using hD p hp x (hsub hx)) (hres' p hp y hy) hx hxy
  · intro p hp x hx hy
    exact QuantitativeInverse.inverse_unique (F p) A a hr (1 / 2) (by norm_num)
      (hfs p) (fun x hx => by simpa using hD p hp x (hsub hx))
      (hres' p hp (F p x) hy) (ball_subset_closedBall hx) rfl
  · intro p hp y hy
    exact ⟨G p y, (ball_subset_ball (by linarith : r / 2 ≤ r)) (hsmall p hp y hy),
      (hspec p hp y hy).2.1⟩
  · intro p hp x hx
    exact QuantitativeInverse.inverse_derivative_bound A (fderiv ℝ (F p) x)
      (1 / 2) (by norm_num) (by simpa using hD p hp x hx)

end ParametricInverse
