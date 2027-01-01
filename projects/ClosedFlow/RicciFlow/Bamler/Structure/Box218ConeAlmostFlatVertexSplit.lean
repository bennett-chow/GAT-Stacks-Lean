/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218FlatOfScalarZeroSplit

/-! # Box 2.18, `hflat` child (F-2): a cone infinitesimally `ℝ⁴/Γ` at its vertex is `ℝ⁴/Γ`

`MetricConeAlmostFlatVertexStatement` (`Box218FlatOfScalarZeroSplit.lean`, frozen) is PROVED
here (`metricConeAlmostFlatVertex`), via three children, all proved in this file:

* (C-1) `ConeAlmostFlatAllScalesStatement`: on a metric cone, the dilations about the vertex
  carry an `ε`-flat chart at one small scale to an `ε`-flat chart at every scale (PROVED here);
* (C-2a) `AlmostFlatAllScalesCompactBallStatement`: in a complete space with `ε`-flat charts at
  every scale about `x₀`, closed balls about `x₀` are compact (totally bounded and closed;
  PROVED, `almostFlatAllScalesCompactBall`);
* (C-2b) `AlmostFlatAllScalesLimitStatement`: with compact closed balls about `x₀` and `ε`-flat
  charts at every scale, an ultrafilter limit of charts `π_k` (`ε_k → 0`, `R_k → ∞`) is a
  surjection `π : ℝ⁴ → X` with `d(π a, π b) = inf_γ |a - γ b|` (PROVED,
  `almostFlatAllScalesLimit`).

*Truth check against the frozen binders.* `Γ` is bound before `IsInfinitesimallyFlat4 x₀ Γ`, so
it is FIXED (it does not vary with `ε` or `ρ`); `X` is assumed complete; the conclusion reuses
the given `Γ` and its `IsFreeFiniteO4`. Surjectivity of the limit follows from the `ε R`-density
of the charts (`y` is the limit of `π_k a_k`, and `a_k` has a limit `a`). The varying-`Γ_k` toy
(cyclic `Γ_k ⊂ U(2)` of growing order) is excluded by the binder order.

*Models.* `X = ℝ⁴/Γ = C(S³/Γ)`, `x₀ = [0]`, `π` the quotient map: every child holds with
error `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-- **`X` is almost `ℝ⁴/Γ` at every scale about `x`**: for every `ε > 0` and every `R > 0` there
is an `ε`-flat chart of `X` at `x` at scale `R`, modelled on `ℝ⁴/Γ`. -/
def HasAlmostFlatChartsAllScales4 {X : Type} [MetricSpace X] (x : X)
    (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → ∃ π : 𝔼⁴ → X, IsAlmostFlatChart4 x Γ ε R π

/-! ## Children -/

/-- **Child (C-1): on a metric cone, small-scale charts at the vertex rescale to every scale.**
*Why true:* with `e : X ≃ᵢ C(Y)`, `e x₀ = tip`, put `δ_c = e⁻¹ ∘ dilate c ∘ e`; then
`d(δ_c x, δ_c y) = c d(x, y)`, `δ_c x₀ = x₀`, `δ_c ∘ δ_{c⁻¹} = id`. Given `ε`, take the chart
`π` at scale `ρ = ρ₀(ε)` and `π' a = δ_{R/ρ} (π ((ρ/R) a))`; the linear maps in `Γ` commute with
scalar multiplication, so `π'` is an `ε`-flat chart at scale `R`.
*Size:* about 70 lines (proved below, `coneAlmostFlatAllScales`). -/
def ConeAlmostFlatAllScalesStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (x₀ : X) (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)),
    IsMetricCone x₀ → IsInfinitesimallyFlat4 x₀ Γ → HasAlmostFlatChartsAllScales4 x₀ Γ

/-- **Child (C-2a): charts at every scale make closed balls about `x₀` compact** (`X` complete).
*Why true:* fix `r` and `δ > 0`; take an `η`-flat chart `π` at scale `R = r + 1` with
`η R ≤ δ / 3`. A finite `δ/3`-net `F` of `B(0, R) ⊂ ℝ⁴` maps to a `δ`-net `π(F)` of `B̄(x₀, r)`:
each `y` is within `η R` of some `π a`, and `d(π a, π f) ≤ inf_γ |a - γ f| + η R ≤ |a - f| + η R`.
So `B̄(x₀, r)` is totally bounded, and closed in a complete space, hence compact
(`TotallyBounded.isCompact_of_isClosed`). `Γ` arbitrary (only `γ ∈ Γ` isometric, `1 ∈ Γ`).
*Size:* about 40 lines (proved below, `almostFlatAllScalesCompactBall`). -/
def AlmostFlatAllScalesCompactBallStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (x₀ : X) (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)),
    HasAlmostFlatChartsAllScales4 x₀ Γ → ∀ r : ℝ, IsCompact (closedBall x₀ r)

/-- **Child (C-2b): the limit chart.** With compact closed balls about `x₀` and flat charts at
every scale, there is a surjection `π : ℝ⁴ → X` with `d(π a, π b) = inf_{γ ∈ Γ} |a - γ b|`.
*Why true:* take `π_k` an `ε_k`-flat chart at scale `R_k = k + 1` with `ε_k R_k ≤ 1/(k+1)`, and
an ultrafilter `𝒰 ≥ atTop` on `ℕ`. For each `a`, eventually `|a| < R_k` and
`d(π_k a, x₀) ≤ |a| + 1` (`inf_γ |a - γ 0| = |a|`), so `π a := 𝒰-lim π_k a` exists in the compact
`B̄(x₀, |a| + 1)` (`IsCompact.ultrafilter_le_nhds`). Continuity of `dist` gives
`d(π a, π b) = 𝒰-lim d(π_k a, π_k b) = inf_γ |a - γ b|`. For `y ∈ X`, pick `a_k ∈ B(0, R_k)` with
`d(π_k a_k, y) ≤ ε_k R_k` (eventually `y ∈ B(x₀, R_k)`); then `|a_k| ≤ d(x₀, y) + 2` eventually,
`a := 𝒰-lim a_k` exists, and
`d(y, π a) = 𝒰-lim d(π_k a_k, π_k a) ≤ 𝒰-lim (|a_k - a| + ε_k R_k) = 0`.
No dense set, extension or ray argument is needed. `Γ` arbitrary.
*Size:* about 100 lines (proved below, `almostFlatAllScalesLimit`). -/
def AlmostFlatAllScalesLimitStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (x₀ : X) (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)),
    (∀ r : ℝ, IsCompact (closedBall x₀ r)) → HasAlmostFlatChartsAllScales4 x₀ Γ →
      ∃ π : 𝔼⁴ → X, Function.Surjective π ∧
        ∀ a b, dist (π a) (π b) = ⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)

/-! ## (C-1): rescaling by the cone dilations -/

/-- The dilations of a metric cone about its vertex, transported from `EuclideanCone.dilate`. -/
theorem IsMetricCone.exists_dilation {X : Type} [MetricSpace X] {x₀ : X} (h : IsMetricCone x₀) :
    ∃ δ : ℝ≥0 → X → X, (∀ c x y, dist (δ c x) (δ c y) = c * dist x y) ∧
      (∀ c, δ c x₀ = x₀) ∧ ∀ c : ℝ≥0, c ≠ 0 → ∀ y, δ c (δ c⁻¹ y) = y := by
  obtain ⟨Y, _, e, he⟩ := h
  refine ⟨fun c x => e.symm (Metric.EuclideanCone.dilate c (e x)), ?_, ?_, ?_⟩
  · intro c x y
    rw [e.symm.dist_eq, Metric.EuclideanCone.dist_dilate, e.dist_eq]
  · intro c
    change e.symm (Metric.EuclideanCone.dilate c (e x₀)) = x₀
    rw [he, Metric.EuclideanCone.dilate_tip, ← he, e.symm_apply_apply]
  · intro c hc y
    simp only [e.apply_symm_apply, Metric.EuclideanCone.dilate_mul, mul_inv_cancel₀ hc,
      Metric.EuclideanCone.dilate_one, e.symm_apply_apply]

/-- **(C-1) PROVED.** On a metric cone, small-scale `ε`-flat charts at the vertex rescale to
`ε`-flat charts at every scale. -/
theorem coneAlmostFlatAllScales : ConeAlmostFlatAllScalesStatement := by
  intro X _ x₀ Γ hcone hflat ε hε R hR
  obtain ⟨δ, hδd, hδx, hδi⟩ := hcone.exists_dilation
  obtain ⟨ρ, hρ, hρs⟩ := hflat ε hε
  obtain ⟨π, h0, hcov, hdist⟩ := hρs ρ hρ le_rfl
  set c : ℝ≥0 := ⟨R / ρ, (div_pos hR hρ).le⟩ with hc
  have hcR : (c : ℝ) = R / ρ := rfl
  have hcpos : (0 : ℝ) < c := div_pos hR hρ
  have hcne : c ≠ 0 := (NNReal.coe_pos.mp hcpos).ne'
  have hsc : ρ / R * (R / ρ) = 1 := by field_simp
  have hcs : R / ρ * (ρ / R) = 1 := by field_simp
  have hcinv : ((c⁻¹ : ℝ≥0) : ℝ) = ρ / R := by
    rw [NNReal.coe_inv, hcR, inv_div]
  -- the rescaled source points stay in the small ball
  have hsmall : ∀ a : 𝔼⁴, a ∈ ball (0 : 𝔼⁴) R → (ρ / R) • a ∈ ball (0 : 𝔼⁴) ρ := by
    intro a ha
    rw [mem_ball_zero_iff] at ha ⊢
    rw [norm_smul, Real.norm_of_nonneg (div_pos hρ hR).le]
    calc ρ / R * ‖a‖ < ρ / R * R := mul_lt_mul_of_pos_left ha (div_pos hρ hR)
      _ = ρ := by field_simp
  refine ⟨fun a => δ c (π ((ρ / R) • a)), ?_, ?_, ?_⟩
  · change δ c (π ((ρ / R) • (0 : 𝔼⁴))) = x₀
    rw [smul_zero, h0, hδx]
  · intro y hy
    have hy' : δ c⁻¹ y ∈ ball x₀ ρ := by
      rw [mem_ball, ← hδx c⁻¹, hδd, hcinv]
      rw [mem_ball] at hy
      calc ρ / R * dist y x₀ < ρ / R * R := mul_lt_mul_of_pos_left hy (div_pos hρ hR)
        _ = ρ := by field_simp
    obtain ⟨a, ha, hda⟩ := hcov _ hy'
    refine ⟨(R / ρ) • a, ?_, ?_⟩
    · rw [mem_ball_zero_iff] at ha ⊢
      rw [norm_smul, Real.norm_of_nonneg (div_pos hR hρ).le]
      calc R / ρ * ‖a‖ < R / ρ * ρ := mul_lt_mul_of_pos_left ha (div_pos hR hρ)
        _ = R := by field_simp
    · change dist (δ c (π ((ρ / R) • (R / ρ) • a))) y ≤ ε * R
      rw [smul_smul, hsc, one_smul]
      conv_lhs => rw [← hδi c hcne y]
      rw [hδd, hcR]
      calc R / ρ * dist (π a) (δ c⁻¹ y) ≤ R / ρ * (ε * ρ) :=
            mul_le_mul_of_nonneg_left hda (div_pos hR hρ).le
        _ = ε * R := by field_simp
  · intro a ha b hb
    have key := hdist _ (hsmall a ha) _ (hsmall b hb)
    change |dist (δ c (π ((ρ / R) • a))) (δ c (π ((ρ / R) • b))) -
      ⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)| ≤ ε * R
    have hinf : (⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)) =
        (c : ℝ) * ⨅ γ : Γ, dist ((ρ / R) • a) ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) ((ρ / R) • b)) := by
      rw [Real.mul_iInf_of_nonneg hcpos.le]
      congr 1
      funext γ
      rw [LinearIsometryEquiv.map_smul, dist_smul₀, Real.norm_of_nonneg (div_pos hρ hR).le, hcR,
        ← mul_assoc, hcs, one_mul]
    rw [hδd, hinf, ← mul_sub, abs_mul, abs_of_pos hcpos, hcR]
    calc R / ρ * |dist (π ((ρ / R) • a)) (π ((ρ / R) • b)) -
          ⨅ γ : Γ, dist ((ρ / R) • a) ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) ((ρ / R) • b))|
        ≤ R / ρ * (ε * ρ) := mul_le_mul_of_nonneg_left key (div_pos hR hρ).le
      _ = ε * R := by field_simp

/-! ## (C-2a): compact closed balls -/

/-- **(C-2a) PROVED.** With `ε`-flat charts at every scale about `x₀` in a complete space, the
closed balls about `x₀` are compact: a finite `δ/3`-net of `B(0, R) ⊂ ℝ⁴` maps to a `δ`-net. -/
theorem almostFlatAllScalesCompactBall : AlmostFlatAllScalesCompactBallStatement := by
  intro X _ _ x₀ Γ hall r
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closedBall
  rw [Metric.totallyBounded_iff]
  intro δ hδ
  have hR : 0 < |r| + 1 := by positivity
  obtain ⟨π, -, hcov, hdist⟩ := hall (δ / (3 * (|r| + 1))) (by positivity) (|r| + 1) hR
  have hTB : TotallyBounded (ball (0 : 𝔼⁴) (|r| + 1)) :=
    (isCompact_closedBall (0 : 𝔼⁴) (|r| + 1)).totallyBounded.subset ball_subset_closedBall
  obtain ⟨t, hts, ht, hnet⟩ := Metric.finite_approx_of_totallyBounded hTB (δ / 3) (by positivity)
  refine ⟨π '' t, ht.image π, ?_⟩
  intro y hy
  have hy' : y ∈ ball x₀ (|r| + 1) :=
    mem_ball.mpr ((mem_closedBall.mp hy).trans_lt ((le_abs_self r).trans_lt (lt_add_one _)))
  obtain ⟨a, ha, hya⟩ := hcov y hy'
  have hε : δ / (3 * (|r| + 1)) * (|r| + 1) = δ / 3 := by field_simp
  rw [hε] at hya
  obtain ⟨f, hf, haf⟩ := Set.mem_iUnion₂.mp (hnet ha)
  have hd := hdist a ha f (hts hf)
  rw [hε] at hd
  have hbdd : BddBelow (range fun γ : Γ => dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) f)) :=
    ⟨0, by rintro _ ⟨γ, rfl⟩; exact dist_nonneg⟩
  have hinf : (⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) f)) ≤ dist a f := ciInf_le hbdd (1 : Γ)
  have hpaf : dist (π a) (π f) ≤ dist a f + δ / 3 := by
    linarith [le_abs_self (dist (π a) (π f) - ⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) f))]
  refine Set.mem_iUnion₂.mpr ⟨π f, ⟨f, hf, rfl⟩, mem_ball.mpr ?_⟩
  have haf' := mem_ball.mp haf
  calc dist y (π f) ≤ dist (π a) y + dist (π a) (π f) := by
        rw [dist_comm (π a) y]; exact dist_triangle _ _ _
    _ < δ := by linarith

/-! ## (C-2b): the limit chart -/

/-- The quotient distance `inf_γ |a - γ b|` is at most `|a - b|` (`γ = 1`). -/
theorem iInf_dist_isometry_le (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (a b : 𝔼⁴) :
    (⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)) ≤ dist a b :=
  ciInf_le ⟨0, by rintro _ ⟨γ, rfl⟩; exact dist_nonneg⟩ (1 : Γ)

/-- The quotient distance to the origin is the norm. -/
theorem iInf_dist_isometry_zero (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (a : 𝔼⁴) :
    (⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) 0)) = ‖a‖ := by
  have : Nonempty Γ := ⟨1⟩
  simp only [map_zero, dist_zero_right, ciInf_const]

/-- **(C-2b) PROVED.** With compact closed balls about `x₀` and flat charts at every scale, an
ultrafilter limit of the charts `π_k` (error `1/(k+1)` at scale `k+1`) is a surjection
`π : ℝ⁴ → X` with `d(π a, π b) = inf_γ |a - γ b|`. -/
theorem almostFlatAllScalesLimit : AlmostFlatAllScalesLimitStatement := by
  intro X _ x₀ Γ hcpt hall
  have hk : ∀ k : ℕ, ∃ π : 𝔼⁴ → X,
      IsAlmostFlatChart4 x₀ Γ (1 / ((k : ℝ) + 1) ^ 2) ((k : ℝ) + 1) π :=
    fun k => hall _ (by positivity) _ (by positivity)
  choose P hP using hk
  have hek : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
    intro k; field_simp
  have he1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hP0 : ∀ k, P k 0 = x₀ := fun k => (hP k).1
  have hPc : ∀ k : ℕ, ∀ y ∈ ball x₀ ((k : ℝ) + 1), ∃ a ∈ ball (0 : 𝔼⁴) ((k : ℝ) + 1),
      dist (P k a) y ≤ 1 / ((k : ℝ) + 1) := by
    intro k y hy
    obtain ⟨a, ha, h⟩ := (hP k).2.1 y hy
    exact ⟨a, ha, h.trans_eq (hek k)⟩
  have hPd : ∀ k : ℕ, ∀ a ∈ ball (0 : 𝔼⁴) ((k : ℝ) + 1), ∀ b ∈ ball (0 : 𝔼⁴) ((k : ℝ) + 1),
      |dist (P k a) (P k b) - ⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)| ≤ 1 / ((k : ℝ) + 1) :=
    fun k a ha b hb => ((hP k).2.2 a ha b hb).trans_eq (hek k)
  have hev : ∀ r : ℝ, ∀ᶠ k : ℕ in atTop, r < (k : ℝ) + 1 := by
    intro r
    obtain ⟨N, hN⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop N] with k hk
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hUe : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hmem : ∀ a : 𝔼⁴, ∀ᶠ k : ℕ in (U : Filter ℕ), a ∈ ball (0 : 𝔼⁴) ((k : ℝ) + 1) := fun a =>
    ((hev ‖a‖).mono fun k hk => mem_ball_zero_iff.mpr hk).filter_mono hU
  have hlimit : ∀ a : 𝔼⁴, ∃ x : X, Tendsto (fun k => P k a) (U : Filter ℕ) (𝓝 x) := by
    intro a
    have hin : ∀ᶠ k in (U : Filter ℕ), P k a ∈ closedBall x₀ (‖a‖ + 1) := by
      filter_upwards [hmem a] with k hk
      have h := hPd k a hk 0 (mem_ball_self (by positivity))
      rw [hP0 k, iInf_dist_isometry_zero] at h
      rw [mem_closedBall]
      linarith [le_abs_self (dist (P k a) x₀ - ‖a‖), he1 k]
    obtain ⟨x, -, hx⟩ := (hcpt (‖a‖ + 1)).ultrafilter_le_nhds (U.map fun k => P k a)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hin)
    refine ⟨x, ?_⟩
    rw [Ultrafilter.coe_map] at hx
    exact hx
  choose Φ hΦ using hlimit
  refine ⟨Φ, ?_, ?_⟩
  · intro y
    have hA : ∀ k : ℕ, ∃ a : 𝔼⁴, y ∈ ball x₀ ((k : ℝ) + 1) →
        a ∈ ball (0 : 𝔼⁴) ((k : ℝ) + 1) ∧ dist (P k a) y ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      by_cases hy : y ∈ ball x₀ ((k : ℝ) + 1)
      · obtain ⟨a, ha, h⟩ := hPc k y hy
        exact ⟨a, fun _ => ⟨ha, h⟩⟩
      · exact ⟨0, fun h => (hy h).elim⟩
    choose A hA using hA
    have hyU : ∀ᶠ k : ℕ in (U : Filter ℕ), y ∈ ball x₀ ((k : ℝ) + 1) :=
      ((hev (dist y x₀)).mono fun k hk => mem_ball.mpr hk).filter_mono hU
    have hAin : ∀ᶠ k in (U : Filter ℕ), A k ∈ closedBall (0 : 𝔼⁴) (dist y x₀ + 2) := by
      filter_upwards [hyU] with k hk
      obtain ⟨hAk, hdk⟩ := hA k hk
      have h := hPd k (A k) hAk 0 (mem_ball_self (by positivity))
      rw [hP0 k, iInf_dist_isometry_zero] at h
      rw [mem_closedBall, dist_zero_right]
      have htri := dist_triangle (P k (A k)) y x₀
      linarith [neg_abs_le (dist (P k (A k)) x₀ - ‖A k‖), he1 k]
    obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : 𝔼⁴) (dist y x₀ + 2)).ultrafilter_le_nhds
      (U.map A) (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hAin)
    rw [Ultrafilter.coe_map] at ha
    have ha' : Tendsto A (U : Filter ℕ) (𝓝 a) := ha
    refine ⟨a, (dist_le_zero.mp ?_).symm⟩
    have hPy : Tendsto (fun k => P k (A k)) (U : Filter ℕ) (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun k => dist_nonneg) ?_ hUe
      filter_upwards [hyU] with k hk
      exact (hA k hk).2
    have h1 := hPy.dist (hΦ a)
    have h2 : Tendsto (fun k : ℕ => dist (A k) a + 1 / ((k : ℝ) + 1)) (U : Filter ℕ) (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.mp ha').add hUe
      rwa [add_zero] at this
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hyU, hmem a] with k hk hak
    have h := hPd k (A k) (hA k hk).1 a hak
    linarith [le_abs_self (dist (P k (A k)) (P k a) -
      ⨅ γ : Γ, dist (A k) ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) a)), iInf_dist_isometry_le Γ (A k) a]
  · intro a b
    have h1 := (hΦ a).dist (hΦ b)
    have hsq : Tendsto (fun k => dist (P k a) (P k b) -
        ⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)) (U : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hUe
      filter_upwards [hmem a, hmem b] with k ha hb
      rw [Real.norm_eq_abs]
      exact hPd k a ha b hb
    have h2 := hsq.add_const (⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b))
    simp only [sub_add_cancel, zero_add] at h2
    exact tendsto_nhds_unique h1 h2

/-! ## Glue -/

/-- **(F-2) `MetricConeAlmostFlatVertexStatement`** over (C-1), (C-2a), (C-2b): the cone
dilations give flat charts at every scale, closed balls are compact, and the limit chart is the
required surjection onto `X` realizing `ℝ⁴/Γ` with the given `Γ`. -/
theorem metricConeAlmostFlatVertex_of_children (hscale : ConeAlmostFlatAllScalesStatement)
    (hcpt : AlmostFlatAllScalesCompactBallStatement) (hlim : AlmostFlatAllScalesLimitStatement) :
    MetricConeAlmostFlatVertexStatement := by
  intro X _ _ x₀ Γ hcone hΓ hflat
  have hall := hscale X x₀ Γ hcone hflat
  obtain ⟨π, hsurj, hdist⟩ := hlim X x₀ Γ (hcpt X x₀ Γ hall) hall
  exact ⟨Γ, hΓ, π, hsurj, hdist⟩

/-- **(F-2)** over the two open children (C-2a), (C-2b); (C-1) is proved. -/
theorem metricConeAlmostFlatVertex_of_openChildren
    (hcpt : AlmostFlatAllScalesCompactBallStatement) (hlim : AlmostFlatAllScalesLimitStatement) :
    MetricConeAlmostFlatVertexStatement :=
  metricConeAlmostFlatVertex_of_children coneAlmostFlatAllScales hcpt hlim

/-- **(F-2)** over its one open child (C-2b); (C-1) and (C-2a) are proved. -/
theorem metricConeAlmostFlatVertex_of_limit (hlim : AlmostFlatAllScalesLimitStatement) :
    MetricConeAlmostFlatVertexStatement :=
  metricConeAlmostFlatVertex_of_children coneAlmostFlatAllScales almostFlatAllScalesCompactBall
    hlim

/-- **(F-2) `MetricConeAlmostFlatVertexStatement` PROVED**: (C-1), (C-2a), (C-2b) are proved. -/
theorem metricConeAlmostFlatVertex : MetricConeAlmostFlatVertexStatement :=
  metricConeAlmostFlatVertex_of_limit almostFlatAllScalesLimit

end RicciFlow.Bamler.Structure
