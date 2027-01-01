/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.GridCaptureNullProof

/-! # Box 2.18, (HD-3P): sweep avoidance on a proper singular space, split over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (route J457), bound
2.16(d) for `X` (l.769, l.726). The target is (HD-3P) `ConeRadialSweepAvoidanceProperStatement`
(`ConeRadialHalfDilationSplit.lean`, frozen). Write `W = -2∇f` (`coneRadialHomothetyField`),
`F = f - c`, `T = log 2`.

The glue `coneRadialHalfDilation_of_properChildren` evaluates the flow at *every* `s ∈ [0, 1]`
(the chain lemma needs (HD-2) at each `s`), so an a.e.-`s` form would not suffice. It is not
needed: the bad-parameter set below is the set of `v` for which *some* `s` fails, and it is
null, so a generic `v` is good for every `s` at once (no Fubini step).

* (Sw-1, child) `ConeRadialSweepTubeStatement`: a family `σ_v`, `v ∈ B ⊂ ℝⁿ`, `vol B > 0`, of
  near-shortest curves (endpoints and variation as in (HD-3P)), uniformly `L`-Lipschitz into `X`,
  inside a compact `Q ⊆ ℛ_X`, with `vol{v ∈ B : σ_v(s) ∈ A} ≤ C vol_g A` for each `s`.
* (Sw-cap, child) `ConeRadialSweepCaptureStatement`: if a point of an `L`-Lipschitz curve in `ℛ_X`
  has no `W`-flow line on `[0, T]`, there is a minimal exit `(s₀, τ₀)`, `τ₀ ≤ T`, with exit point
  `z ∈ 𝒮_X`, and every `σ s` flows on `[0, t]`, `t < τ₀`, to within `L|s - s₀| + ρ(τ₀ - t)` of `z`.
* (Dn-2a, hypothesis, split by J496) `HomothetyFlowVolumeStatement`.
* (Dn-3, PROVED, J495) `gridCaptureNull`, used with `k = 2` (grid in `(s, t)`).
* (Sw-2, PROVED here over (Dn-2a), (Sw-cap)) `ConeRadialSweepBadNullStatement`.
* (Glue, PROVED here) `coneRadialSweepAvoidanceProper_of_children`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (Sw-1): a tube of near-shortest curves.** On a proper singular space with
`dim_𝓜 𝒮_X ≤ d < n - 2`, for `a, b ∈ ℛ_X` and `ε > 0` there are `B ⊂ ℝⁿ` with `vol B > 0`, a
compact `Q ⊆ ℛ_X`, `L ≥ 0`, `C < ∞` and curves `σ_v : [0, 1] → Q` (`v ∈ B`), each continuous, with
`d(a, σ_v 0), d(b, σ_v 1) < ε`, `Var(ι ∘ σ_v) ≤ d(σ_v 0, σ_v 1) + ε`, `L`-Lipschitz into `X`, and
`vol{v ∈ B : σ_v(s) ∈ A} ≤ C vol_g A` for every `s ∈ [0, 1]` and every `A` (outer measures).
*Source:* behind l.770 (route J457); clause 3 of Definition 2.15 (l.690–700).
*Why true:* clause 3 (`d = d_g` on `ℛ_X`) gives a `C¹` curve `σ₀` in `ℛ_X` from `a` to `b` with
`g`-length `≤ d(a, b) + ε/3`. The pull-back of `Tℛ_X` to `[0, 1]` is trivial; extend a frame
along `σ₀` to compactly supported smooth fields `E₁, …, Eₙ` and put
`σ_v(s) = Φ^{v·E}_1(σ₀ s)` (time-one flow of `Σ vᵢEᵢ`). At `v = 0`, `∂_v σ_v(s)` is the frame,
so for `|v| < η` (compactness of `[0, 1]`) each `v ↦ σ_v(s)` is a `C¹` embedding with Jacobian
`≥ c > 0` w.r.t. `vol_g`, whence the tube bound with `C = 1/c` (measurable hull of `A`);
`∂_s σ_v` is uniformly bounded (Lipschitz, `Var ≤ g`-length `≤ d(a, b) + ε/3 + O(η)`), and the
endpoints move by `O(η)`, so `d(σ_v 0, σ_v 1) ≥ d(a, b) - O(η)`. `Q` is the image of
`B̄(0, η) × [0, 1]`. (`n = 0`: `ℛ_X` is one point by clause 3, `σ` constant, `vol_g` of it
`> 0` by clause 4.)
*Size:* 350–500 lines (frame along a curve, parameter-dependent flow, change of variables for
`riemannianVolumeMeasure`); split next. -/
def ConeRadialSweepTubeStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] [ProperSpace X] (reg : SingularSpaceData n X) (d : ℝ),
    d < (n : ℝ) - 2 → HasMinkowskiDimLE (range reg.ι)ᶜ d →
    ∀ (a b : reg.R) (ε : ℝ), 0 < ε →
    ∃ (σ : EuclideanSpace ℝ (Fin n) → ℝ → reg.R) (B : Set (EuclideanSpace ℝ (Fin n)))
      (Q : Set reg.R) (L : ℝ) (C : ℝ≥0∞),
      volume B ≠ 0 ∧ IsCompact Q ∧ 0 ≤ L ∧ C ≠ ⊤ ∧
      (∀ v ∈ B, ContinuousOn (σ v) (Icc 0 1) ∧
        dist (reg.ι a) (reg.ι (σ v 0)) < ε ∧ dist (reg.ι b) (reg.ι (σ v 1)) < ε ∧
        eVariationOn (reg.ι ∘ σ v) (Icc 0 1) ≤
          ENNReal.ofReal (dist (reg.ι (σ v 0)) (reg.ι (σ v 1)) + ε)) ∧
      (∀ v ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, σ v s ∈ Q) ∧
      (∀ v ∈ B, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
        dist (reg.ι (σ v s₁)) (reg.ι (σ v s₂)) ≤ L * |s₁ - s₂|) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ A : Set reg.R,
        volume {v | v ∈ B ∧ σ v s ∈ A} ≤ C * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A)

/-- **Child (Sw-cap): capture of a failing sweep.** On a proper singular space, let `∇²f = g/2`,
`|∇f|² = f - c`, and `σ : [0, 1] → ℛ_X` be `L`-Lipschitz into `X` with `2√F(σ s) ≤ ρ`. If some
`σ s` has no integral curve of `W` on `[0, log 2]`, there are `s₀ ∈ [0, 1]`, `0 < τ₀ ≤ log 2` and
`z ∈ 𝒮_X` with `d(σ s₀, z) ≤ ρ τ₀` such that for all `s ∈ [0, 1]`, `t ∈ [0, τ₀)` some integral
curve `γ` of `W` from `σ s` on `[0, t]` has `d(γ t, z) ≤ L |s - s₀| + ρ (τ₀ - t)`.
*Source:* behind l.770 (route J457).
*Why true:* let `T(p) ∈ (0, ∞]` be the supremum of the `τ` with a `W`-curve from `p` on `[0, τ]`.
`T` is lower semicontinuous and positive on `ℛ_X` (openness of the flow domain), so
`τ₀ = min_{[0,1]} T ∘ σ = T(σ s₀) > 0` is attained, and `τ₀ ≤ log 2` by hypothesis. Integral
curves are unique, so the curves from `σ s₀` glue to one `γ₀` on `[0, τ₀)`; `F(γ₀ t) = e^{-2t}F`
so its speed `2√F(γ₀ t)` is `≤ ρ`, and `ι γ₀(t)` is Cauchy, converging (completeness) to `z` with
`d(ι γ₀ t, z) ≤ ρ(τ₀ - t)`. If `z = ι p`, local existence near `p` extends `γ₀` past `τ₀`,
contradicting `T(σ s₀) = τ₀`; so `z ∈ 𝒮_X`. For `t < τ₀` the time-`t` map `Φ_t` is defined on
`σ([0, 1])` and `Φ_t^* g = e^{-2t} g` (`∇²f = g/2`), so `Φ_t` is locally `e^{-t}`-Lipschitz for
`d_g = d` (clause 3) and `d(Φ_t σ s, Φ_t σ s₀) ≤ Var(ι ∘ Φ_t ∘ σ|[s, s₀]) ≤ L|s - s₀|` (chain lemma
`edist_le_half_eVariationOn_of_locally` style). The triangle inequality finishes.
*Size:* 250–400 lines (exit-time semicontinuity, gluing maximal curves, completeness limit, local
contraction of the flow); split next. Reuses (HD-1)/(HD-2)-type computations. -/
def ConeRadialSweepCaptureStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] [ProperSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ (σ : ℝ → reg.R) (L ρ : ℝ),
    (∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      dist (reg.ι (σ s₁)) (reg.ι (σ s₂)) ≤ L * |s₁ - s₂|) →
    (∀ s ∈ Icc (0 : ℝ) 1, 2 * Real.sqrt (f (σ s) - c) ≤ ρ) →
    (∃ s ∈ Icc (0 : ℝ) 1, ¬ ∃ γ : ℝ → reg.R, γ 0 = σ s ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Icc 0 (Real.log 2))) →
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ Real.log 2 ∧
      ∃ z ∈ (range reg.ι)ᶜ, dist (reg.ι (σ s₀)) z ≤ ρ * τ₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico 0 τ₀, ∃ γ : ℝ → reg.R, γ 0 = σ s ∧
        IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Icc 0 t) ∧
        dist (reg.ι (γ t)) z ≤ L * |s - s₀| + ρ * (τ₀ - t)

/-- **(Sw-2): the bad parameters are null.** For a tube as in (Sw-1), the `v ∈ B` for which some
`σ_v(s)` has no integral curve of `W` on `[0, log 2]` form a null set. Proved below from (Dn-2a),
(Sw-cap) and (Dn-3) (`coneRadialSweepBadNull_of_children`). -/
def ConeRadialSweepBadNullStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] [ProperSpace X] (reg : SingularSpaceData n X) (d : ℝ),
    d < (n : ℝ) - 2 → HasMinkowskiDimLE (range reg.ι)ᶜ d →
    ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ (σ : EuclideanSpace ℝ (Fin n) → ℝ → reg.R) (B : Set (EuclideanSpace ℝ (Fin n)))
      (Q : Set reg.R) (L : ℝ) (C : ℝ≥0∞), IsCompact Q → 0 ≤ L → C ≠ ⊤ →
      (∀ v ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, σ v s ∈ Q) →
      (∀ v ∈ B, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
        dist (reg.ι (σ v s₁)) (reg.ι (σ v s₂)) ≤ L * |s₁ - s₂|) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ A : Set reg.R,
        volume {v | v ∈ B ∧ σ v s ∈ A} ≤ C * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A) →
      volume {v | v ∈ B ∧ ∃ s ∈ Icc (0 : ℝ) 1, ¬ ∃ γ : ℝ → reg.R, γ 0 = σ v s ∧
        IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
          (Icc 0 (Real.log 2))} = 0

/-! ## Glue -/

/-- **(Sw-2) from (Dn-2a), (Sw-cap) and (Dn-3).** Grid `s_i = i δ_s`, `t_l = l δ_t` with
`δ_s = ε / (4(L + 1))`, `δ_t = ε / (4(ρ + 1))`, `ρ = max_Q 2√F`; relations
`Ψ_{N₂ i + l}(v) = Φ_{t_l}(σ_v(s_i))`; `K = B̄(ι Q, ρ log 2)`; `d' = (d + n - 2)/2`, `k = 2`. -/
theorem coneRadialSweepBadNull_of_children (hvol : HomothetyFlowVolumeStatement)
    (hcap : ConeRadialSweepCaptureStatement) : ConeRadialSweepBadNullStatement := by
  intro n X _ _ reg d hd hmink f c hhess hgrad σ B Q L C hQ hL hC hQσ hLip htube
  have hcont : Continuous fun q : reg.R => 2 * Real.sqrt (f q - c) :=
    continuous_const.mul (Real.continuous_sqrt.comp (f.2.continuous.sub continuous_const))
  obtain ⟨ρ', hρ'⟩ := hQ.bddAbove_image hcont.continuousOn
  set ρ : ℝ := max ρ' 0 with hρdef
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρQ : ∀ q ∈ Q, 2 * Real.sqrt (f q - c) ≤ ρ := fun q hq =>
    le_trans (hρ' ⟨q, hq, rfl⟩) (le_max_left _ _)
  set T : ℝ := Real.log 2 with hTdef
  have hT0 : 0 < T := Real.log_pos one_lt_two
  have hT1 : T < 1 := by have := Real.log_two_lt_d9; rw [hTdef]; linarith
  set K : Set X := cthickening (ρ * T) (reg.ι '' Q) with hK
  have hKc : IsCompact K := (hQ.image reg.singular.isOpenEmbedding.continuous).cthickening
  obtain ⟨C₁, hC₁⟩ := hmink K hKc ((d + ((n : ℝ) - 2)) / 2) (by linarith)
  obtain ⟨κ₁, κ₂, -, -, hvb⟩ := reg.singular.volume_bounds K hKc 2
  refine gridCaptureNull volume (riemannianVolumeMeasure (𝓡 n) reg.R reg.g) reg.ι
    (range reg.ι)ᶜ K _ n 2 ((d + ((n : ℝ) - 2)) / 2) C₁ ((4 * L + 5) * (4 * ρ + 5)) κ₂
    (C * ENNReal.ofReal (Real.exp (n * T))) (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
    (by linarith) hC₁ ?_ ?_
  · intro x hx r hr hr1
    have h := (hvb x hx r hr (by linarith)).2
    rw [finrank_euclideanSpace_fin] at h
    exact h.le
  intro ε hε hε1
  set δs : ℝ := ε / (4 * (L + 1)) with hδs
  set δt : ℝ := ε / (4 * (ρ + 1)) with hδt
  have hδs0 : 0 < δs := by positivity
  have hδt0 : 0 < δt := by positivity
  set N₁ : ℕ := ⌊1 / δs⌋₊ + 1 with hN₁
  set N₂ : ℕ := ⌊T / δt⌋₊ + 1 with hN₂
  have hN₂0 : 0 < N₂ := Nat.succ_pos _
  have hinv : 1 ≤ 1 / ε := one_le_one_div hε hε1
  refine ⟨N₁ * N₂, ?_, fun j v y => ∃ γ : ℝ → reg.R,
    γ 0 = σ v (((j / N₂ : ℕ) : ℝ) * δs) ∧
    IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
      (Icc 0 (((j % N₂ : ℕ) : ℝ) * δt)) ∧ γ (((j % N₂ : ℕ) : ℝ) * δt) = y, ?_, ?_⟩
  · -- the count `N₁ N₂ ≤ (4L + 5)(4ρ + 5) ε⁻²`
    have h1 : (N₁ : ℝ) ≤ (4 * L + 5) / ε := by
      have hf : (⌊1 / δs⌋₊ : ℝ) ≤ 1 / δs := Nat.floor_le (by positivity)
      have he : 1 / δs = 4 * (L + 1) / ε := by rw [hδs]; field_simp
      have he2 : (4 * L + 5) / ε = 4 * (L + 1) / ε + 1 / ε := by ring
      rw [hN₁]; push_cast; linarith
    have h2 : (N₂ : ℝ) ≤ (4 * ρ + 5) / ε := by
      have hf : (⌊T / δt⌋₊ : ℝ) ≤ T / δt := Nat.floor_le (by positivity)
      have he : T / δt = 4 * (ρ + 1) * T / ε := by rw [hδt]; field_simp
      have hle : 4 * (ρ + 1) * T / ε ≤ 4 * (ρ + 1) / ε := by
        refine div_le_div_of_nonneg_right ?_ hε.le
        have := mul_le_mul_of_nonneg_left hT1.le (by positivity : (0 : ℝ) ≤ 4 * (ρ + 1))
        linarith
      have he2 : (4 * ρ + 5) / ε = 4 * (ρ + 1) / ε + 1 / ε := by ring
      rw [hN₂]; push_cast; linarith
    rw [Real.rpow_neg hε.le, Real.rpow_two]
    push_cast
    calc (N₁ : ℝ) * N₂ ≤ (4 * L + 5) / ε * ((4 * ρ + 5) / ε) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (4 * L + 5) * (4 * ρ + 5) * (ε ^ 2)⁻¹ := by field_simp
  · -- the volume bound for each relation
    intro j hj A
    have hi : j / N₂ < N₁ := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have hl : j % N₂ < N₂ := Nat.mod_lt _ hN₂0
    have his : ((j / N₂ : ℕ) : ℝ) * δs ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have : ((j / N₂ : ℕ) : ℝ) ≤ 1 / δs :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.1 hi) (Nat.floor_le (by positivity))
      calc ((j / N₂ : ℕ) : ℝ) * δs ≤ 1 / δs * δs := by gcongr
        _ = 1 := by field_simp
    have hlT : ((j % N₂ : ℕ) : ℝ) * δt ≤ T := by
      have : ((j % N₂ : ℕ) : ℝ) ≤ T / δt :=
        le_trans (by exact_mod_cast Nat.lt_succ_iff.1 hl) (Nat.floor_le (by positivity))
      calc ((j % N₂ : ℕ) : ℝ) * δt ≤ T / δt * δt := by gcongr
        _ = T := div_mul_cancel₀ T hδt0.ne'
    calc volume {v | v ∈ {v | v ∈ B ∧ ∃ s ∈ Icc (0 : ℝ) 1, ¬ ∃ γ : ℝ → reg.R, γ 0 = σ v s ∧
            IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
              (Icc 0 (Real.log 2))} ∧ ∃ y ∈ A, ∃ γ : ℝ → reg.R,
            γ 0 = σ v (((j / N₂ : ℕ) : ℝ) * δs) ∧
            IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
              (Icc 0 (((j % N₂ : ℕ) : ℝ) * δt)) ∧ γ (((j % N₂ : ℕ) : ℝ) * δt) = y}
        ≤ volume {v | v ∈ B ∧ σ v (((j / N₂ : ℕ) : ℝ) * δs) ∈ {a | ∃ γ : ℝ → reg.R, γ 0 = a ∧
            IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
              (Icc 0 (((j % N₂ : ℕ) : ℝ) * δt)) ∧ γ (((j % N₂ : ℕ) : ℝ) * δt) ∈ A}} := by
          refine measure_mono ?_
          rintro v ⟨⟨hvB, -⟩, y, hyA, γ, hγ0, hγ, rfl⟩
          exact ⟨hvB, γ, hγ0, hγ, hyA⟩
      _ ≤ C * riemannianVolumeMeasure (𝓡 n) reg.R reg.g {a | ∃ γ : ℝ → reg.R, γ 0 = a ∧
            IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
              (Icc 0 (((j % N₂ : ℕ) : ℝ) * δt)) ∧ γ (((j % N₂ : ℕ) : ℝ) * δt) ∈ A} :=
          htube _ his _
      _ ≤ C * (ENNReal.ofReal (Real.exp (n * (((j % N₂ : ℕ) : ℝ) * δt))) *
            riemannianVolumeMeasure (𝓡 n) reg.R reg.g A) := by
          gcongr
          exact hvol reg.g f hhess _ (by positivity) A
      _ ≤ C * ENNReal.ofReal (Real.exp (n * T)) * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A := by
          rw [mul_assoc]
          gcongr
  · -- capture: every bad `v` is carried within `ε` of `𝒮_X ∩ K`
    rintro v ⟨hvB, hbad⟩
    obtain ⟨s₀, hs₀, τ₀, hτ₀, hτ₀T, z, hz, hz0, hflow⟩ :=
      hcap reg f c hhess hgrad (σ v) L ρ (hLip v hvB) (fun s hs => hρQ _ (hQσ v hvB s hs)) hbad
    set i : ℕ := ⌊s₀ / δs⌋₊ with hi
    have hiδ : (i : ℝ) * δs ≤ s₀ := by
      have := Nat.floor_le (div_nonneg hs₀.1 hδs0.le)
      rw [← hi] at this
      calc (i : ℝ) * δs ≤ s₀ / δs * δs := by gcongr
        _ = s₀ := div_mul_cancel₀ s₀ hδs0.ne'
    have hiδ' : s₀ < (i : ℝ) * δs + δs := by
      have := Nat.lt_floor_add_one (s₀ / δs)
      rw [← hi] at this
      have h' := mul_lt_mul_of_pos_right this hδs0
      rw [div_mul_cancel₀ s₀ hδs0.ne', add_mul, one_mul] at h'
      exact h'
    have hiN : i < N₁ := by
      refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
      exact div_le_div_of_nonneg_right hs₀.2 hδs0.le
    have hτδ : 0 < τ₀ / δt := div_pos hτ₀ hδt0
    have hceil : 1 ≤ ⌈τ₀ / δt⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hτδ).ne'
    set l : ℕ := ⌈τ₀ / δt⌉₊ - 1 with hl
    have hlcast : (l : ℝ) = (⌈τ₀ / δt⌉₊ : ℝ) - 1 := by
      rw [hl, Nat.cast_sub hceil, Nat.cast_one]
    have hlt : (l : ℝ) < τ₀ / δt := by
      rw [hlcast]; linarith [Nat.ceil_lt_add_one hτδ.le]
    have hge : τ₀ / δt - 1 ≤ (l : ℝ) := by
      rw [hlcast]; linarith [Nat.le_ceil (τ₀ / δt)]
    have hlδ : (l : ℝ) * δt < τ₀ := (lt_div_iff₀ hδt0).1 hlt
    have hlδ' : τ₀ - δt ≤ (l : ℝ) * δt := by
      have := mul_le_mul_of_nonneg_right hge hδt0.le
      rw [sub_mul, div_mul_cancel₀ τ₀ hδt0.ne', one_mul] at this
      exact this
    have hlN : l < N₂ := by
      have hlT : (l : ℝ) < T / δt :=
        lt_of_lt_of_le hlt (div_le_div_of_nonneg_right hτ₀T hδt0.le)
      exact Nat.lt_succ_of_le (Nat.le_floor hlT.le)
    have hjdiv : (N₂ * i + l) / N₂ = i := by
      rw [Nat.mul_add_div hN₂0, Nat.div_eq_of_lt hlN, add_zero]
    have hjmod : (N₂ * i + l) % N₂ = l := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlN]
    have hjN : N₂ * i + l < N₁ * N₂ := by
      have : N₂ * (i + 1) ≤ N₂ * N₁ := Nat.mul_le_mul_left _ hiN
      rw [mul_comm N₁]; rw [mul_add, mul_one] at this; omega
    have hiI : (i : ℝ) * δs ∈ Icc (0 : ℝ) 1 := ⟨by positivity, le_trans hiδ hs₀.2⟩
    obtain ⟨γ, hγ0, hγ, hγz⟩ := hflow _ hiI _ ⟨by positivity, hlδ⟩
    refine ⟨N₂ * i + l, hjN, γ ((l : ℝ) * δt), ?_, z, ⟨hz, ?_⟩, ?_⟩
    · change ∃ γ' : ℝ → reg.R, γ' 0 = σ v ((((N₂ * i + l) / N₂ : ℕ) : ℝ) * δs) ∧
        IsMIntegralCurveOn (I := 𝓡 n) γ' (coneRadialHomothetyField reg.g f)
          (Icc 0 ((((N₂ * i + l) % N₂ : ℕ) : ℝ) * δt)) ∧
          γ' ((((N₂ * i + l) % N₂ : ℕ) : ℝ) * δt) = γ ((l : ℝ) * δt)
      rw [hjdiv, hjmod]
      exact ⟨γ, hγ0, hγ, rfl⟩
    · refine mem_cthickening_of_dist_le z (reg.ι (σ v s₀)) (ρ * T) (reg.ι '' Q)
        (mem_image_of_mem _ (hQσ v hvB s₀ hs₀)) ?_
      rw [dist_comm]
      exact le_trans hz0 (mul_le_mul_of_nonneg_left hτ₀T hρ0)
    · have habs : |(i : ℝ) * δs - s₀| ≤ δs := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have hLδ : L * δs ≤ ε / 4 := by
        rw [hδs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hρδ : ρ * δt ≤ ε / 4 := by
        rw [hδt, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc dist (reg.ι (γ ((l : ℝ) * δt))) z
          ≤ L * |(i : ℝ) * δs - s₀| + ρ * (τ₀ - (l : ℝ) * δt) := hγz
        _ ≤ L * δs + ρ * δt := by
            gcongr
            linarith
        _ < ε := by linarith

/-- **(HD-3P) `ConeRadialSweepAvoidanceProperStatement`** over (Sw-1) and (Sw-2): the bad
parameters are null while `vol B > 0`, so some `σ_v` is good at every `s`. -/
theorem coneRadialSweepAvoidanceProper_of_children (htube : ConeRadialSweepTubeStatement)
    (hbad : ConeRadialSweepBadNullStatement) : ConeRadialSweepAvoidanceProperStatement := by
  intro n X _ _ reg d hd hmink f c hhess hgrad a b ε hε
  obtain ⟨σ, B, Q, L, C, hB, hQ, hL, hC, hgood, hQσ, hLip, htb⟩ :=
    htube reg d hd hmink a b ε hε
  have hnull := hbad reg d hd hmink f c hhess hgrad σ B Q L C hQ hL hC hQσ hLip htb
  have hex : ∃ v ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, ∃ γ : ℝ → reg.R, γ 0 = σ v s ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
        (Icc 0 (Real.log 2)) := by
    by_contra h
    apply hB
    refine measure_mono_null ?_ hnull
    intro v hv
    refine ⟨hv, ?_⟩
    by_contra h'
    exact h ⟨v, hv, fun s hs => by_contra fun h'' => h' ⟨s, hs, h''⟩⟩
  obtain ⟨v, hvB, hv⟩ := hex
  obtain ⟨h1, h2, h3, h4⟩ := hgood v hvB
  exact ⟨σ v, h1, h2, h3, h4, hv⟩

/-- **(HD-3P)** over its leaves (Sw-1), (Dn-2a) and (Sw-cap). -/
theorem coneRadialSweepAvoidanceProper_of_leaves (htube : ConeRadialSweepTubeStatement)
    (hvol : HomothetyFlowVolumeStatement) (hcap : ConeRadialSweepCaptureStatement) :
    ConeRadialSweepAvoidanceProperStatement :=
  coneRadialSweepAvoidanceProper_of_children htube (coneRadialSweepBadNull_of_children hvol hcap)

/-- **(HD) `ConeRadialHalfDilationStatement`** over (HD-1), (HD-2), (Db-1) and the leaves of
(HD-3P). -/
theorem coneRadialHalfDilation_of_sweepLeaves (hHD1 : ConeRadialFlowDisplacementStatement)
    (hHD2 : ConeRadialFlowLocalHalfStatement) (hproper : SingularSpaceProperStatement)
    (htube : ConeRadialSweepTubeStatement) (hvol : HomothetyFlowVolumeStatement)
    (hcap : ConeRadialSweepCaptureStatement) : ConeRadialHalfDilationStatement :=
  coneRadialHalfDilation_of_properChildren hHD1 hHD2 hproper
    (coneRadialSweepAvoidanceProper_of_leaves htube hvol hcap)

end RicciFlow.Bamler.Structure
