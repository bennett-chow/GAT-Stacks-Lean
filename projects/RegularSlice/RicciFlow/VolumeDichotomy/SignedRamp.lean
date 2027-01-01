import RicciFlow.VolumeDichotomy.SignedScalarSwitch

/-! # A smooth convex maximum with the biased second derivative bound of §4 -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

private theorem smoothTransition_deriv_bdd : ∃ C : ℝ, 0 < C ∧
    ∀ x, deriv Real.smoothTransition x ≤ C := by
  have hd := (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.continuous
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hd).bddAbove
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x
  by_cases h : x ∈ Icc (0 : ℝ) 1
  · exact (hB ⟨x, h, rfl⟩).trans (le_max_right _ _)
  · have he : deriv Real.smoothTransition x = 0 := by
      by_cases hx : x < 0
      · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
          (gt_mem_nhds hx).mono fun t ht => Real.smoothTransition.zero_of_nonpos ht.le
        rw [e.deriv_eq, deriv_const]
      · have hx' : 1 < x := lt_of_not_ge fun h' => h ⟨le_of_not_gt hx, h'⟩
        have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
          (lt_mem_nhds hx').mono fun t ht => Real.smoothTransition.one_of_one_le ht.le
        rw [e.deriv_eq, deriv_const]
    rw [he]
    exact zero_le_one.trans (le_max_left _ _)

/-- Integrating a smooth increasing transition produces a smooth convex ramp. Translating
by its area deficit makes the right tail exactly s while keeping the left tail zero. -/
theorem exists_signed_ramp_of_slope {y : ℝ → ℝ} {r a b : ℝ} (hr : 0 < r)
    (hy : ContDiff ℝ ∞ y) (hm : Monotone y) (hleft : ∀ t ≤ 0, y t = 0)
    (hright : ∀ t ≥ r, y t = 1) (hcost : ∀ t, deriv y t ≤ a * y t + b * (1 - y t)) :
    ∃ J : ℝ → ℝ, ContDiff ℝ ∞ J ∧ ConvexOn ℝ univ J ∧
      (∀ s ≤ -r, J s = 0) ∧ (∀ s ≥ r, J s = s) ∧
      ∀ s, deriv (deriv J) s ≤ a * deriv J s + b * (1 - deriv J s) := by
  let P := fun s : ℝ => ∫ t in (0 : ℝ)..s, y t
  have hd (s : ℝ) : HasDerivAt P (y s) s := intervalIntegral.integral_hasDerivAt_right
    (hy.continuous.intervalIntegrable 0 s)
    hy.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hy.continuous.continuousAt
  have hder : deriv P = y := funext fun s => (hd s).deriv
  have hP : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun s => (hd s).differentiableAt, hder.symm ▸ hy⟩
  have hPr : 0 ≤ P r ∧ P r ≤ r := by
    constructor
    · apply intervalIntegral.integral_nonneg hr.le
      intro x hx
      simpa only [hleft 0 le_rfl] using hm hx.1
    · have hi := intervalIntegral.integral_mono_on hr.le (hy.continuous.intervalIntegrable 0 r)
          (continuous_const.intervalIntegrable 0 r (μ := volume))
          (fun x (hx : x ∈ Icc (0 : ℝ) r) => (hm hx.2).trans_eq (hright r le_rfl))
      simpa [P] using hi
  let d := r - P r
  let J := fun s : ℝ => P (s + d)
  have hd0 : 0 ≤ d := sub_nonneg.mpr hPr.2
  have hdr : d ≤ r := by dsimp [d]; linarith [hPr.1]
  have hJ : ContDiff ℝ ∞ J := hP.comp (contDiff_id.add contDiff_const)
  have hJ' (s : ℝ) : HasDerivAt J (y (s+d)) s := by
    simpa [J, Function.comp_def] using (hd (s+d)).comp s ((hasDerivAt_id s).add_const d)
  have hJder : deriv J = fun s => y (s+d) := funext fun s => (hJ' s).deriv
  refine ⟨J, hJ, Monotone.convexOn_univ_of_deriv (fun s => (hJ' s).differentiableAt)
    (hJder ▸ fun _ _ h => hm (by linarith)), ?_, ?_, ?_⟩
  · intro s hs
    have ht : s + d ≤ 0 := by linarith
    change (∫ t in (0 : ℝ)..s+d, y t) = 0
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => hleft x
      (by rw [uIcc_of_ge ht] at hx; exact hx.2)), intervalIntegral.integral_zero]
  · intro s hs
    have ht : r ≤ s+d := by linarith
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hy.continuous.intervalIntegrable (μ := volume) 0 r)
      (hy.continuous.intervalIntegrable r (s+d))
    have hrid : (∫ t in r..s+d, y t) = s+d-r := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1) (fun x hx => hright x
        (by rw [uIcc_of_le ht] at hx; exact hx.1))]
      simp
    rw [hrid] at hsum
    change P (s+d) = s
    change P r + (s+d-r) = P (s+d) at hsum
    dsimp only [d] at hsum ⊢
    linarith
  · intro s
    rw [hJder]
    have h := (hy.differentiable (by simp) (s+d)).hasDerivAt.comp s ((hasDerivAt_id s).add_const d)
    have he : deriv (fun t => y (t+d)) s = deriv y (s+d) := by
      simpa [Function.comp_def] using h.deriv
    rw [he]
    exact hcost _

-- Writing N = n² makes the two scales ρ = 1/n and δ = 1/n³ explicit.
-- Our slope is the sixth power of a standard smooth transition on [0, 1/(4n)].
private theorem sixth_slope_cost {n C A c₂ c₃ t : ℝ}
    (hn : 0 < n) (hC : 0 < C) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hA₂ : 24 * C ≤ c₂ * A) (hnA : 2 * A ≤ n) (hnC : 48 * C * A ^ 5 ≤ c₃ * n)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    24 * C * n * t ^ 5 ≤ c₂ * n ^ 2 * t ^ 6 + c₃ / n ^ 3 * (1 - t ^ 6) := by
  have hnon : 0 ≤ 1 - t ^ 6 := sub_nonneg.mpr (pow_le_one₀ ht ht')
  by_cases h : A ≤ n*t
  · have hh := mul_le_mul_of_nonneg_right
        (hA₂.trans (mul_le_mul_of_nonneg_left h hc₂.le)) (mul_nonneg hn.le (pow_nonneg ht 5))
    nlinarith only [hh, mul_nonneg (div_nonneg hc₃.le (pow_nonneg hn.le 3)) hnon]
  · have hsmall : t ≤ 1/2 := by nlinarith [lt_of_not_ge h]
    have h6 : t ^ 6 ≤ 1 / 2 := (pow_le_of_le_one ht ht' (by decide : 6 ≠ 0)).trans hsmall
    have h5 := pow_le_pow_left₀ (mul_nonneg hn.le ht) (le_of_not_ge h) 5
    have hh := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 48*C by positivity)
    have hi : 24 * C * n * t ^ 5 ≤ c₃ / n ^ 3 * (1 / 2) := by
      rw [show c₃ / n ^ 3 * (1 / 2) = c₃ / (2 * n ^ 3) by ring]
      apply (le_div_iff₀ (by positivity)).mpr
      apply le_of_mul_le_mul_right (a := n) _ hn
      nlinarith only [hh, hnC]
    exact (hi.trans <| mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0 ≤ c₃ / n^3)).trans
      (le_add_of_nonneg_left (by positivity))

/-- The biased smooth maximum of (signed-ramp), for every sufficiently large square root n
of N. Both small positive coefficients are chosen before n, as required for absorption. -/
theorem exists_biased_signed_ramp {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∀ᶠ n : ℝ in atTop, ∃ J : ℝ → ℝ, ContDiff ℝ ∞ J ∧ ConvexOn ℝ univ J ∧
      (∀ s ≤ -(1 / (4*n)), J s = 0) ∧ (∀ s ≥ 1 / (4*n), J s = s) ∧
      ∀ s, deriv (deriv J) s ≤ c₂ * n ^ 2 * deriv J s + c₃ / n ^ 3 * (1 - deriv J s) := by
  obtain ⟨C, hC, hb⟩ := smoothTransition_deriv_bdd
  let A := 24*C/c₂
  have hA : 0 < A := by dsimp [A]; positivity
  have hA₂ : 24*C ≤ c₂*A := by dsimp [A]; field_simp; rfl
  filter_upwards [eventually_ge_atTop (2*A), eventually_ge_atTop (48*C*A^5/c₃)] with n hnA hnC
  have hn : 0 < n := by linarith
  let z := fun s : ℝ => Real.smoothTransition (4*n*s)
  let y := fun s : ℝ => (z s) ^ 6
  have hz : ContDiff ℝ ∞ z := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hmono : Monotone z := fun _ _ h => Real.smoothTransition.monotone
    (mul_le_mul_of_nonneg_left h (by positivity))
  apply exists_signed_ramp_of_slope (y := y) (by positivity) (hz.pow 6)
    (fun s t h => pow_le_pow_left₀ (Real.smoothTransition.nonneg _) (hmono h) 6)
  · intro t ht
    simp [y, z, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 4*n by positivity) ht)]
  · intro t ht
    have h : 1 ≤ 4*n*t := by
      simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < 4*n)).mp ht
    simp [y, z, Real.smoothTransition.one_of_one_le h]
  · intro s
    have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (4*n*s)
    have hder := (hs.hasDerivAt.comp s ((hasDerivAt_id s).const_mul (4*n))).pow 6
    have hd : deriv y s = 6 * (z s)^5 * (deriv Real.smoothTransition (4*n*s) * (4*n)) := by
      simpa [y, z, Function.comp_def, Pi.pow_def] using hder.deriv
    rw [hd]
    have h₁ := mul_le_mul_of_nonneg_left (hb (4*n*s))
      (show 0 ≤ 24 * n * (z s)^5 from mul_nonneg (by positivity)
        (pow_nonneg (Real.smoothTransition.nonneg _) _))
    have h₂ := sixth_slope_cost hn hC hc₂ hc₃ hA₂ hnA
      (by simpa [mul_comm] using (div_le_iff₀ hc₃).mp hnC)
      (Real.smoothTransition.nonneg (4*n*s)) (Real.smoothTransition.le_one _)
    change _ ≤ c₂ * n ^ 2 * (z s)^6 + c₃ / n ^ 3 * (1 - (z s)^6)
    change 24 * C * n * (z s)^5 ≤ _ at h₂
    linarith only [h₂, h₁]

/-- Equation (signed-ramp) with the manuscript's parameter N. The construction also controls
the slope, the intercept and the error above the exact maximum throughout the switching region. -/
theorem signed_ramp_for_large_N {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∀ᶠ N : ℝ in atTop, ∃ J : ℝ → ℝ, ContDiff ℝ ∞ J ∧ ConvexOn ℝ univ J ∧
      (∀ s ≤ -(1 / (4 * Real.sqrt N)), J s = 0) ∧ (∀ s ≥ 1 / (4 * Real.sqrt N), J s = s) ∧
      ∀ s, 0 ≤ deriv J s ∧ deriv J s ≤ 1 ∧ 0 ≤ J s - s * deriv J s ∧
        J s - s * deriv J s ≤ 1 / (4 * Real.sqrt N) ∧ max s 0 ≤ J s ∧
        J s ≤ max s 0 + 1 / (4 * Real.sqrt N) ∧
        deriv (deriv J) s ≤ c₂ * N * deriv J s + c₃ / (Real.sqrt N)^3 * (1 - deriv J s) := by
  have hev := Real.tendsto_sqrt_atTop.eventually (exists_biased_signed_ramp hc₂ hc₃)
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with N hN hpos
  obtain ⟨J, hJ, hcv, hl, hr, hder⟩ := hN
  refine ⟨J, hJ, hcv, hl, hr, ?_⟩
  intro s
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := signed_ramp_bounds (by positivity) hcv
    (hJ.differentiable (by simp)) hl hr s
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, by simpa only [Real.sq_sqrt hpos.le] using hder s⟩

end RicciFlow.VolumeDichotomy
