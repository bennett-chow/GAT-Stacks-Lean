import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local uniqueness for radial linear differential equations at their singular center. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem radial_zero_of_bound {f : E → F} {A : E → F →L[ℝ] F}
    {r K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x ∈ Metric.ball (0 : E) r, DifferentiableAt ℝ f x)
    (hA : ∀ x ∈ Metric.ball (0 : E) r, ‖A x‖ ≤ K * ‖x‖)
    (hrad : ∀ x ∈ Metric.ball (0 : E) r, fderiv ℝ f x x = A x (f x))
    (hf₀ : f 0 = 0) {x : E} (hx : x ∈ Metric.ball (0 : E) r) (hsmall : K * ‖x‖ < 1) :
    f x = 0 := by
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx
  let u : ℝ → F := fun t => f (t • x)
  have hu : ContinuousOn u (Icc (0 : ℝ) 1) := by
    intro t ht
    have hs : ContinuousAt (fun t : ℝ => t • x) t :=
      (continuous_id.smul continuous_const).continuousAt
    exact ((hf (t • x) (hmem t ht)).continuousAt.comp
      (f := fun r : ℝ => r • x) hs).continuousWithinAt
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hu.norm
  let M := ‖u t₀‖
  have hM : 0 ≤ M := norm_nonneg _
  have hmax' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖u t‖ ≤ M := hmax ht
  suffices hM₀ : M = 0 by
    apply norm_eq_zero.mp
    have h := hmax' 1 (by norm_num)
    exact le_antisymm (by simpa only [u, one_smul, hM₀] using h) (norm_nonneg _)
  by_cases htzero : t₀ = 0
  · simp only [M, u, htzero, zero_smul, hf₀, norm_zero]
  have htpos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm htzero)
  let v : ℝ → F := fun z => f (((1 - z) * t₀) • x)
  let v' : ℝ → F := fun z =>
    fderiv ℝ f (((1 - z) * t₀) • x) ((-t₀) • x)
  have harg (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : (1 - z) * t₀ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hz.2) ht₀.1
    · exact (mul_le_of_le_one_left ht₀.1 (by linarith [hz.1])).trans ht₀.2
  have hder (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt v (v' z) (Icc 0 1) z := by
    have hc : HasDerivAt (fun w : ℝ => ((1 - w) * t₀) • x) ((-t₀) • x) z := by
      simpa using (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).mul_const t₀).smul_const x
    exact ((hf _ (hmem _ (harg z hz))).hasFDerivAt.comp_hasDerivAt z hc).hasDerivWithinAt
  have hbound (z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) : ‖v' z‖ ≤ K * ‖x‖ * M := by
    let t := (1 - z) * t₀
    have ht : 0 < t := mul_pos (sub_pos.mpr hz.2) htpos
    have htI : t ∈ Icc (0 : ℝ) 1 := harg z (Ico_subset_Icc_self hz)
    have hp : t • v' z = (-t₀) • A (t • x) (f (t • x)) := by
      have h := hrad (t • x) (hmem t htI)
      rw [map_smul] at h
      change t • fderiv ℝ f (t • x) ((-t₀) • x) = _
      rw [map_smul, smul_comm, h]
    have hn : t * ‖v' z‖ = t₀ * ‖A (t • x) (f (t • x))‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg ht.le, norm_neg,
        Real.norm_of_nonneg ht₀.1] using congrArg norm hp
    have hcoef : ‖A (t • x)‖ ≤ K * (t * ‖x‖) := by
      simpa only [norm_smul, Real.norm_of_nonneg ht.le] using hA (t • x) (hmem t htI)
    have hval : ‖A (t • x) (f (t • x))‖ ≤ K * (t * ‖x‖) * M :=
      ((A (t • x)).le_opNorm _).trans
        (mul_le_mul hcoef (hmax' t htI) (norm_nonneg _) (mul_nonneg hK (mul_nonneg ht.le
          (norm_nonneg x))))
    have hmul : t * ‖v' z‖ ≤ t * (t₀ * (K * ‖x‖ * M)) := by
      rw [hn]
      calc
        _ ≤ t₀ * (K * (t * ‖x‖) * M) := mul_le_mul_of_nonneg_left hval ht₀.1
        _ = _ := by ring
    exact (le_of_mul_le_mul_left hmul ht).trans
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hK (norm_nonneg x)) hM) ht₀.2)
  have hest := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound 1 (by norm_num)
  have hMM : M ≤ K * ‖x‖ * M := by
    simpa only [v, sub_self, zero_mul, zero_smul, hf₀, sub_zero, one_mul,
      zero_sub, norm_neg, mul_one, M, u] using hest
  by_contra hne
  have hpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hne)
  exact (not_lt_of_ge hMM) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hpos)

/-- A C1 radial linear equation with coefficient vanishing at the center has no
nonzero C1 solution germ with zero center value. -/
theorem eventually_eq_zero_of_fderiv_radial_eq
    {f : E → F} {A : E → F →L[ℝ] F}
    (hf : ContDiffAt ℝ 1 f 0) (hA : ContDiffAt ℝ 1 A 0)
    (hf₀ : f 0 = 0) (hA₀ : A 0 = 0)
    (hrad : ∀ᶠ x in 𝓝 0, fderiv ℝ f x x = A x (f x)) :
    f =ᶠ[𝓝 0] 0 := by
  obtain ⟨K, U, hU, hLip⟩ := hA.exists_lipschitzOnWith
  have hgood : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ U ∧ DifferentiableAt ℝ f x ∧ fderiv ℝ f x x = A x (f x) := by
    filter_upwards [hU, hf.eventually (by simp), hrad] with x hx hfx hrx
    exact ⟨hx, hfx.differentiableAt (by simp), hrx⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : ∀ᶠ x in 𝓝 (0 : E), (K : ℝ) * ‖x‖ < 1 :=
    (continuous_const.mul continuous_norm).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr, hsmall] with x hx hKx
  apply radial_zero_of_bound K.coe_nonneg (fun y hy => (hball hy).2.1) _
    (fun y hy => (hball hy).2.2) hf₀ hx hKx
  intro y hy
  have hb := hLip.norm_sub_le (hball hy).1 (mem_of_mem_nhds hU)
  simpa only [hA₀, sub_zero] using hb

/-- Two C1 solutions of the same radial linear equation agree near the center
when their center values agree and the C1 coefficient vanishes there. -/
theorem eventually_eq_of_fderiv_radial_eq
    {f g : E → F} {A : E → F →L[ℝ] F}
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0)
    (hA : ContDiffAt ℝ 1 A 0) (hfg : f 0 = g 0) (hA₀ : A 0 = 0)
    (hrf : ∀ᶠ x in 𝓝 0, fderiv ℝ f x x = A x (f x))
    (hrg : ∀ᶠ x in 𝓝 0, fderiv ℝ g x x = A x (g x)) :
    f =ᶠ[𝓝 0] g := by
  have hrad : ∀ᶠ x in 𝓝 (0 : E),
      fderiv ℝ (fun y => f y - g y) x x = A x (f x - g x) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hrf, hrg]
      with x hfx hgx hrf hrg
    change fderiv ℝ (f - g) x x = _
    rw [fderiv_sub (hfx.differentiableAt (by simp)) (hgx.differentiableAt (by simp)),
      sub_apply, hrf, hrg, map_sub]
  have hz := eventually_eq_zero_of_fderiv_radial_eq (hf.sub hg) hA
    (sub_eq_zero.mpr hfg) hA₀ hrad
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

end Analysis
