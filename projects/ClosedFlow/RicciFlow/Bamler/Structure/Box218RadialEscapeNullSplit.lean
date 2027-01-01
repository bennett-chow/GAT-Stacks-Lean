/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeRadialHalfDilationSplit

/-! # Box 2.18, (Db-2b): the escaping starting points are null, over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770,
with `dim_𝓜 𝒮_X ≤ n - 4` from 2.16(d) for `X` (l.769). The target is (Db-2b)
`Box218RadialEscapeNullStatement'` (`Box218RadialIntegralCurveDenseSplit.lean`). Write
`r = 2√(f - c)`, `V = -∇r` (`radialUnitField`) and `W = -2∇f` (`coneRadialHomothetyField`).

* (Dn-1, PROVED here: `box218RadialEscapeNull'_of_band`) band localisation: `ℛ_X` is
  σ-compact, so the escape set is a countable union of *band* escape sets
  (`Box218RadialEscapesBand`: start in a compact `Q`, `r(a') ≤ ρ`, limit value `r(a') - t₀ ≥ η`).
* (Dn-2a, child, generic Riemannian) `HomothetyFlowVolumeStatement`: for `∇²f = g/2` the
  time-`τ` map of `W` has `Φ_τ^* g = e^{-2τ} g`, so `vol{a : Φ_τ a ∈ A} ≤ e^{nτ} vol A`.
* (Dn-2b, child) `Box218RadialEscapeCaptureStatement`: a band escape curve of `V`, reparametrised
  as a curve of `W`, lives on `[0, τ₀)`, `τ₀ ≤ log(ρ/η)`, and approaches its limit `s ∈ 𝒮_X`
  at rate `d(γ τ, s) ≤ ρ (τ₀ - τ)`.
* (Dn-3, child, generic measure theory) `GridCaptureNullStatement`: the reusable tube count. If
  every point of `P` is carried, by one of `≲ ε^{-k}` volume-controlled relations, to within `ε`
  of `S ∩ K` with `dim_𝓜 (S ∩ K) < n - k` and `|B(x, r)| ≲ rⁿ` on `K`, then `P` is null. Stated
  for (HD-3P) as well (`k = 2`, parameters `(s, t)`).
* (Dn-4, PROVED inline) the upper ball volume bound is clause 4 (`volume_bounds`).
* (Glue, PROVED here: `box218RadialEscapeBandNull_of_children`) grid `τ_j = j ε / (2ρ)`,
  `K = B̄(ι Q, ρ)` (compact by properness), `d' = n - 3/2`, `k = 1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Definitions -/

/-- **A band escaping starting point** `a'`: `a' ∈ Q`, `r(a') ≤ ρ`, and an integral curve of
`V = -∇r` from `a'` on `[0, t₀)`, `0 < t₀ ≤ r(a') - η`, converges in `X` to a singular point. -/
def Box218RadialEscapesBand {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ) (Q : Set reg.R) (ρ η : ℝ) (a' : reg.R) : Prop :=
  a' ∈ Q ∧ 2 * Real.sqrt (f a' - c) ≤ ρ ∧
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 2 * Real.sqrt (f a' - c) - η ∧
      ∃ γ : ℝ → reg.R, γ 0 = a' ∧
        IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField reg.g f c) (Ico 0 t₀) ∧
        ∃ s ∈ (range reg.ι)ᶜ, Tendsto (fun t => reg.ι (γ t)) (𝓝[<] t₀) (𝓝 s)

/-! ## Children -/

/-- **(Dn-B): band escape sets are null.** As (Db-2b), for the band escape set of a compact
`Q ⊆ ℛ_X` and `ρ, η > 0`. Proved from (Dn-2a), (Dn-2b), (Dn-3) below
(`box218RadialEscapeBandNull_of_children`). -/
def Box218RadialEscapeBandNullStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] [ProperSpace X] (reg : SingularSpaceData n X),
    HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
    ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ Q : Set reg.R, IsCompact Q → ∀ ρ η : ℝ, 0 < ρ → 0 < η →
      riemannianVolumeMeasure (𝓡 n) reg.R reg.g
        {a' | Box218RadialEscapesBand reg f c Q ρ η a'} = 0

/-- **Child (Dn-2a): volume scaling of the homothety flow.** Generic Riemannian. If
`∇²f = g/2`, the time-`τ` map `Φ_τ` of `W = -2∇f` (defined on the open set `D_τ` of starting
points whose integral curve exists on `[0, τ]`) satisfies
`vol{a : Φ_τ a ∈ A} ≤ e^{nτ} vol A` (outer measure).
*Source:* behind l.770 (`∇²f = g/2`, l.767).
*Why true:* `∇W = -2∇²f = -Id`, so `𝓛_W g = -2g` and `Φ_τ^* g = e^{-2τ} g` on `D_τ`;
integral curves of the smooth `W` are unique, so `Φ_τ : D_τ → M` is a well-defined smooth
injective local diffeomorphism with Jacobian `e^{-nτ}`, i.e. `vol(Φ_τ B) = e^{-nτ} vol B` for
Borel `B ⊆ D_τ`. With `B = D_τ ∩ Φ_τ⁻¹(Â)`, `Â ⊇ A` a measurable hull, the set on the left has
volume `≤ e^{nτ} vol(Â) = e^{nτ} vol A`.
*Size:* 250–400 lines (flow domain openness and smoothness, Lie derivative of `g`, change of
variables for `riemannianVolumeMeasure`); split next. -/
def HomothetyFlowVolumeStatement : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    (∀ (y : M) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) g f y v w = (1 / 2) * g.inner y v w) →
    ∀ τ : ℝ, 0 ≤ τ → ∀ A : Set M,
      riemannianVolumeMeasure (𝓡 n) M g {a | ∃ γ : ℝ → M, γ 0 = a ∧
          IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField g f) (Icc 0 τ) ∧
          γ τ ∈ A} ≤
        ENNReal.ofReal (Real.exp (n * τ)) * riemannianVolumeMeasure (𝓡 n) M g A

/-- **Child (Dn-2b): capture by the homothety flow.** A band escaping `a'` (with `η > 0`) has an
integral curve `γ` of `W = -2∇f` from `a'` on `[0, τ₀)`, `0 < τ₀ ≤ log(ρ/η)`, and a singular
point `s` with `d(ι a', s) ≤ ρ` and `d(ι γ(τ), s) ≤ ρ (τ₀ - τ)` on `[0, τ₀)`.
*Source:* behind l.770.
*Why true:* let `β` be the `V`-curve on `[0, t₀)` and `r = r(a')`. By (D-2a)'s computation
(`|∇f|² = f - c`, `F(a') > 0` since `r ≥ t₀ + η > 0`) `r(β t) = r - t` and `β` is unit speed,
so `d(ι β t₁, ι β t₂) ≤ t₂ - t₁` (clause 3) and in the limit `d(ι β t, s) ≤ t₀ - t`.
Put `γ(τ) = β(r(1 - e^{-τ}))` and `τ₀ = log(r / (r - t₀)) ∈ (0, log(ρ/η)]`; then
`γ' = r e^{-τ} V = r(γ τ) V = -2∇f` (chain rule) and
`d(ι γ τ, s) ≤ r(e^{-τ} - e^{-τ₀}) ≤ r(τ₀ - τ) ≤ ρ(τ₀ - τ)`, `d(ι a', s) ≤ t₀ ≤ ρ`.
*Size:* 120–200 lines (reuse (D-2a), J474; chain rule for `HasMFDerivWithinAt`). -/
def Box218RadialEscapeCaptureStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ (Q : Set reg.R) (ρ η : ℝ), 0 < η → ∀ a' : reg.R, Box218RadialEscapesBand reg f c Q ρ η a' →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ Real.log (ρ / η) ∧ ∃ s ∈ (range reg.ι)ᶜ, dist (reg.ι a') s ≤ ρ ∧
        ∃ γ : ℝ → reg.R, γ 0 = a' ∧
          IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Ico 0 τ₀) ∧
          ∀ τ ∈ Ico 0 τ₀, dist (reg.ι (γ τ)) s ≤ ρ * (τ₀ - τ)

/-- **Child (Dn-3): grid capture count (generic tube count).** Let `μ` on `Ω` and `ν` on `M` be
measures, `ι : M → X`, `S, K ⊆ X`, `P ⊆ Ω`. Suppose `S ∩ K` is covered by `≤ C₁ r^{-d'}` balls of
radius `r ∈ (0, 1]`, balls centred in `K` have `ν(ι⁻¹ B(x, r)) ≤ κ rⁿ` for `r ∈ (0, 1]`, and for
each `ε ∈ (0, 1]` there are `N ≤ C₂ ε^{-k}` relations `Ψ_j ⊆ Ω × M` with
`μ{a ∈ P : ∃ y ∈ A, Ψ_j a y} ≤ C ν A` such that every `a ∈ P` is carried by some `Ψ_j` to a
`y` with `ι y` within `ε` of `S ∩ K`. If `d' + k < n`, then `μ P = 0`.
*Why true:* re-centre the cover at points `z_x ∈ S ∩ K` (radius `2ε`); then
`P ⊆ ⋃_{j, x} {a ∈ P : ∃ y ∈ ι⁻¹ B(z_x, 3ε), Ψ_j a y}`, so for `ε ≤ 1/3`,
`μ P ≤ C₂ ε^{-k} · C₁ ε^{-d'} · C κ 3ⁿ εⁿ → 0`.
*Reuse:* (Db-2b) with `Ω = M = ℛ_X`, `k = 1`, `Ψ_j` = time-`τ_j` map of `W`; (HD-3P) with
`Ω` the perturbation ball, `k = 2`, `Ψ_{(s,t)}(v) = Φ_t(σ_v(s))`.
*Size:* 80–130 lines (`measure_biUnion_finset_le`, `Finset.sum_le_card_nsmul`, limit of
`ε^{n - d' - k}`). -/
def GridCaptureNullStatement : Prop :=
  ∀ {Ω M X : Type} {_ : MeasurableSpace Ω} {_ : MeasurableSpace M} [MetricSpace X]
    (μ : Measure Ω) (ν : Measure M) (ι : M → X) (S K : Set X) (P : Set Ω)
    (n : ℕ) (k d' C₁ C₂ κ : ℝ) (C : ℝ≥0∞), C ≠ ⊤ → d' + k < n →
    (∀ r : ℝ, 0 < r → r ≤ 1 → ∃ F : Finset X, (F.card : ℝ) ≤ C₁ * r ^ (-d') ∧
      S ∩ K ⊆ ⋃ x ∈ F, ball x r) →
    (∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 → ν (ι ⁻¹' ball x r) ≤ ENNReal.ofReal (κ * r ^ n)) →
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N : ℕ, (N : ℝ) ≤ C₂ * ε ^ (-k) ∧
      ∃ Ψ : ℕ → Ω → M → Prop,
        (∀ j < N, ∀ A : Set M, μ {a | a ∈ P ∧ ∃ y ∈ A, Ψ j a y} ≤ C * ν A) ∧
        ∀ a ∈ P, ∃ j < N, ∃ y, Ψ j a y ∧ ∃ s ∈ S ∩ K, dist (ι y) s < ε) →
    μ P = 0

/-! ## Glue -/

/-- **(Dn-1) Band localisation.** The escape set is the countable union of the band escape sets
of `compactCovering ℛ_X k`, `ρ = m + 1`, `η = 1 / (m + 1)`. -/
theorem box218RadialEscapeNull'_of_band (hband : Box218RadialEscapeBandNullStatement) :
    Box218RadialEscapeNullStatement' := by
  intro n X _ _ reg hmink f c hhess hgrad
  refine measure_mono_null (t := ⋃ k : ℕ, ⋃ m : ℕ,
      {a' | Box218RadialEscapesBand reg f c (compactCovering reg.R k) ((m : ℝ) + 1)
        (1 / ((m : ℝ) + 1)) a'}) ?_
    (measure_iUnion_null fun k => measure_iUnion_null fun m =>
      hband reg hmink f c hhess hgrad _ (isCompact_compactCovering reg.R k) _ _
        (by positivity) (by positivity))
  rintro a' ⟨t₀, ht₀, ht₀r, γ, hγ0, hγ, s, hs, hlim⟩
  obtain ⟨k, hk⟩ := exists_mem_compactCovering a'
  set r := 2 * Real.sqrt (f a' - c)
  have hrt : 0 < r - t₀ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max r (1 / (r - t₀)))
  have hm1 : r < (m : ℝ) + 1 := by linarith [le_max_left r (1 / (r - t₀))]
  have hm2 : 1 / (r - t₀) < (m : ℝ) + 1 := by linarith [le_max_right r (1 / (r - t₀))]
  have hm3 : 1 / ((m : ℝ) + 1) < r - t₀ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hrt] at hm2
    linarith
  simp only [mem_iUnion, mem_ofPred_eq, Box218RadialEscapesBand]
  exact ⟨k, m, hk, hm1.le, t₀, ht₀, by linarith, γ, hγ0, hγ, s, hs, hlim⟩

/-- **(Dn-B) from its children.** Grid `τ_j = j δ`, `δ = ε / (2ρ)`, `j < ⌊max T 0 / δ⌋₊ + 1`,
`T = log(ρ/η)`; `K = B̄(ι Q, ρ)`; `d' = n - 3/2`, `k = 1`; ball volumes from clause 4. -/
theorem box218RadialEscapeBandNull_of_children (hvol : HomothetyFlowVolumeStatement)
    (hcap : Box218RadialEscapeCaptureStatement) (hgrid : GridCaptureNullStatement) :
    Box218RadialEscapeBandNullStatement := by
  intro n X _ _ reg hmink f c hhess hgrad Q hQ ρ η hρ hη
  set T : ℝ := max (Real.log (ρ / η)) 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  set K : Set X := cthickening ρ (reg.ι '' Q) with hK
  have hKc : IsCompact K :=
    (hQ.image reg.singular.isOpenEmbedding.continuous).cthickening
  obtain ⟨C₁, hC₁⟩ := hmink K hKc ((n : ℝ) - 3 / 2) (by linarith)
  obtain ⟨κ₁, κ₂, -, -, hvb⟩ := reg.singular.volume_bounds K hKc 2
  refine hgrid (riemannianVolumeMeasure (𝓡 n) reg.R reg.g)
    (riemannianVolumeMeasure (𝓡 n) reg.R reg.g) reg.ι (range reg.ι)ᶜ K _ n 1
    ((n : ℝ) - 3 / 2) C₁ (2 * ρ * T + 1) κ₂ (ENNReal.ofReal (Real.exp (n * T)))
    ENNReal.ofReal_ne_top (by linarith) hC₁ ?_ ?_
  · intro x hx r hr hr1
    have h := (hvb x hx r hr (by linarith)).2
    rw [finrank_euclideanSpace_fin] at h
    exact h.le
  intro ε hε hε1
  set δ : ℝ := ε / (2 * ρ) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨⌊T / δ⌋₊ + 1, ?_, fun j a y => ∃ γ : ℝ → reg.R, γ 0 = a ∧
    IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Icc 0 (j * δ)) ∧
    γ (j * δ) = y, ?_, ?_⟩
  · have hfl : (⌊T / δ⌋₊ : ℝ) ≤ T / δ := Nat.floor_le (by positivity)
    have hTd : T / δ = 2 * ρ * T / ε := by rw [hδ]; field_simp
    rw [Real.rpow_neg_one]
    push_cast
    have h1 : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
    have h2 : 2 * ρ * T / ε = 2 * ρ * T * ε⁻¹ := div_eq_mul_inv _ _
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hρ.le) hT0) (inv_pos.2 hε).le]
  · intro j hj A
    have hjT : (j : ℝ) * δ ≤ T := by
      have hj' : j ≤ ⌊T / δ⌋₊ := Nat.lt_succ_iff.1 hj
      have : (j : ℝ) ≤ T / δ :=
        le_trans (by exact_mod_cast hj') (Nat.floor_le (by positivity))
      calc (j : ℝ) * δ ≤ T / δ * δ := by gcongr
        _ = T := div_mul_cancel₀ T hδ0.ne'
    calc riemannianVolumeMeasure (𝓡 n) reg.R reg.g
          {a | a ∈ {a' | Box218RadialEscapesBand reg f c Q ρ η a'} ∧ ∃ y ∈ A,
            ∃ γ : ℝ → reg.R, γ 0 = a ∧ IsMIntegralCurveOn (I := 𝓡 n) γ
              (coneRadialHomothetyField reg.g f) (Icc 0 (j * δ)) ∧ γ (j * δ) = y}
        ≤ riemannianVolumeMeasure (𝓡 n) reg.R reg.g {a | ∃ γ : ℝ → reg.R, γ 0 = a ∧
            IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f)
              (Icc 0 (j * δ)) ∧ γ (j * δ) ∈ A} := by
          refine measure_mono ?_
          rintro a ⟨-, y, hyA, γ, hγ0, hγ, rfl⟩
          exact ⟨γ, hγ0, hγ, hyA⟩
      _ ≤ ENNReal.ofReal (Real.exp (n * (j * δ))) *
            riemannianVolumeMeasure (𝓡 n) reg.R reg.g A :=
          hvol reg.g f hhess (j * δ) (by positivity) A
      _ ≤ ENNReal.ofReal (Real.exp (n * T)) * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A := by
          gcongr
  · intro a ha
    obtain ⟨τ₀, hτ₀, hτ₀T, s, hs, has, γ, hγ0, hγ, hγs⟩ := hcap reg f c hgrad Q ρ η hη a ha
    have hτδ : 0 < τ₀ / δ := div_pos hτ₀ hδ0
    have hceil : 1 ≤ ⌈τ₀ / δ⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hτδ).ne'
    set j : ℕ := ⌈τ₀ / δ⌉₊ - 1 with hj
    have hjcast : (j : ℝ) = (⌈τ₀ / δ⌉₊ : ℝ) - 1 := by
      rw [hj, Nat.cast_sub hceil, Nat.cast_one]
    have hlt : (j : ℝ) < τ₀ / δ := by
      rw [hjcast]; linarith [Nat.ceil_lt_add_one hτδ.le]
    have hge : τ₀ / δ - 1 ≤ (j : ℝ) := by
      rw [hjcast]; linarith [Nat.le_ceil (τ₀ / δ)]
    have hjδ : (j : ℝ) * δ < τ₀ := (lt_div_iff₀ hδ0).1 hlt
    have hjδ' : τ₀ - δ ≤ (j : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_right hge hδ0.le
      rw [sub_mul, div_mul_cancel₀ τ₀ hδ0.ne', one_mul] at this
      exact this
    have hj0 : (0 : ℝ) ≤ j * δ := by positivity
    refine ⟨j, ?_, γ (j * δ), ⟨γ, hγ0, hγ.mono (Icc_subset_Ico_right hjδ), rfl⟩, s,
      ⟨hs, ?_⟩, ?_⟩
    · have hjT : (j : ℝ) < T / δ := lt_of_lt_of_le hlt
        (div_le_div_of_nonneg_right (le_trans hτ₀T (le_max_left _ _)) hδ0.le)
      exact Nat.lt_succ_of_le (Nat.le_floor hjT.le)
    · exact mem_cthickening_of_dist_le s (reg.ι a) ρ (reg.ι '' Q) (mem_image_of_mem _ ha.1)
        (by rw [dist_comm]; exact has)
    · calc dist (reg.ι (γ (j * δ))) s ≤ ρ * (τ₀ - j * δ) := hγs _ ⟨hj0, hjδ⟩
        _ ≤ ρ * δ := by gcongr; linarith
        _ = ε / 2 := by rw [hδ]; field_simp
        _ < ε := by linarith

/-- **(Db-2b) from its children** (Dn-2a), (Dn-2b), (Dn-3), through (Dn-1) and (Dn-B). -/
theorem box218RadialEscapeNull'_of_children (hvol : HomothetyFlowVolumeStatement)
    (hcap : Box218RadialEscapeCaptureStatement) (hgrid : GridCaptureNullStatement) :
    Box218RadialEscapeNullStatement' :=
  box218RadialEscapeNull'_of_band (box218RadialEscapeBandNull_of_children hvol hcap hgrid)

end RicciFlow.Bamler.Structure
