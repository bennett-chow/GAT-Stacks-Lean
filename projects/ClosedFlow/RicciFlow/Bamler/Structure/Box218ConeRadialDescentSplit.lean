/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218SingularCodimCheck
import RicciFlow.Bamler.Structure.GradNormSqrtLipschitzProof

/-! # Box 2.18, (C5-3′): descent to the zero set of `r`, over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.769–770. Write
`F = f' - c ≥ 0`, `r = 2√F` and `Z = {x : ∀ ε > 0, ∃ b ∈ ℛ_X, d(x, b) < ε ∧ F(b) < ε}`.
(C5-3′) `Box218ConeRadialDescentStatement'` (`Box218SingularCodimCheck.lean`) asks, for every
`a ∈ ℛ_X`, for `x ∈ Z` with `d(x, a) ≤ r(a)`.

*Route (J434, J456).* On `{F > 0}` the field `V = -∇f' / √F = -∇r` has `|V| = 1` and
`dr(V) = -1` (from `|∇f'|² = F`).

* (D-1, proved: `box218RadialDescentCurve_limit`) If a curve `γ` from `a` has
  `d(γ s, γ t) ≤ t - s` and `r(γ t) ≤ r(a) - t` on `[0, r(a))` (a *descent curve*), then in the
  complete `X` it converges as `t → r(a)` to some `x ∈ Z` with `d(x, a) ≤ r(a)`.
* (D-2a, child `Box218RadialIntegralCurveDescentStatement`, generic manifold) an integral
  curve of `V` on `[0, r(a))` from `a` is a descent curve for `d_g`.
* (D-2b, child `Box218RadialIntegralCurveDenseStatement'`, soliton binders and the codimension
  bound) points `a'` with an integral curve of `V` on `[0, r(a'))` are dense in `ℛ_X`.
* (D-3, proved: `box218ConeRadialApproxDescent'_of_children`) density, (D-1) and (C5-2)
  (`gradNormSqrtLipschitz`) give, for every `a` and `η > 0`, `x ∈ Z` with `d(x, a) ≤ r(a) + η`.
* (D-4, proved: `box218ConeRadialDescent'_of_approx`) the approximate form and (C5-4′)
  `Box218ConeRadialZeroUniqueStatement'` (`Z` has at most one point) give (C5-3′).

*Why (C5-4′) enters (J456 finding).* "Density + 1-Lipschitz + closedness of `Z`" does not give
the exact bound `d(x, a) ≤ r(a)` from completeness alone: it yields `x_k ∈ Z` with
`d(x_k, a) ≤ r(a) + 1/k`, and without properness of `X` (not a binder) or uniqueness of `Z` the
`x_k` need not converge. In the slit plane (`Box218ConeRadialPotentialSplit.lean`) the points
`a_k → a = (2, 0)` above and below the axis descend to `0⁺` and `0⁻` respectively. With (C5-4′)
all `x_k` coincide. (C5-4′) is an existing sibling child of (R5); its sketched proof (midpoint
convexity of `r²/2` along `ℛ_X`-geodesics) does not use (C5-3′), so there is no cycle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Definitions -/

/-- The unit radial field `V = -(√(f - c))⁻¹ ∇f = -∇r` of `r = 2√(f - c)` (junk `0` where
`f = c`). -/
def radialUnitField {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (c : ℝ) (y : M) : TangentSpace (𝓡 n) y :=
  -(Real.sqrt (f y - c))⁻¹ • gradientFun (I := 𝓡 n) g f y

/-- **A descent curve from `a`** for `r = 2√(f - c)` in `(X, d)`: `γ(0) = a`, `ι ∘ γ` is
`1`-Lipschitz on `[0, r(a))`, and `r(γ t) ≤ r(a) - t` there. -/
def Box218RadialDescentCurve {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : reg.R → ℝ) (c : ℝ) (a : reg.R) : Prop :=
  ∃ γ : ℝ → reg.R, γ 0 = a ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t < 2 * Real.sqrt (f a - c) →
      dist (reg.ι (γ s)) (reg.ι (γ t)) ≤ t - s) ∧
    ∀ t : ℝ, 0 ≤ t → t < 2 * Real.sqrt (f a - c) →
      2 * Real.sqrt (f (γ t) - c) ≤ 2 * Real.sqrt (f a - c) - t

/-! ## Children -/

/-- **Child (D-2a): integral curves of `-∇r` are unit-speed descent curves.** On a Riemannian
`n`-manifold with `|∇f|² = f - c`, an integral curve `γ` of `V = -(√(f - c))⁻¹ ∇f` on
`[0, r(a))`, `r = 2√(f - c)`, `γ(0) = a`, has `d_g(γ s, γ t) ≤ t - s` and `r(γ t) = r(a) - t`.
*Source:* behind l.770 (`|∇r| = 1`).
*Why true:* where `F = f - c > 0`, `(F ∘ γ)' = dF(V) = -|∇f|² / √F = -√F`, so
`(r ∘ γ)' = -1`; starting from `F(a) > 0` this keeps `F ∘ γ = (r(a) - t)² / 4 > 0` on
`[0, r(a))` (continuity), and `|V|² = |∇f|² / F = 1`, so the length of `γ|[s, t]` is `t - s`.
If `r(a) = 0` both clauses are vacuous. *Size:* 120–200 lines (chain rule along
`HasMFDerivWithinAt`, the ODE comparison on `Ico`, length bound for `riemannianEDistOf`). -/
def Box218RadialIntegralCurveDescentStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (c : ℝ),
    (∀ y : M,
      g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) = f y - c) →
    ∀ (a : M) (γ : ℝ → M), γ 0 = a →
      IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField g f c)
        (Ico 0 (2 * Real.sqrt (f a - c))) →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t < 2 * Real.sqrt (f a - c) →
        riemannianEDistOf (I := 𝓡 n) g (γ s) (γ t) ≤ ENNReal.ofReal (t - s)) ∧
      ∀ t : ℝ, 0 ≤ t → t < 2 * Real.sqrt (f a - c) →
        2 * Real.sqrt (f (γ t) - c) = 2 * Real.sqrt (f a - c) - t

/-- **Child (D-2b): integral curves of `-∇r` that stay regular start from a dense set.** Under
the hypothesis of Theorem 2.18, with 2.18(b), (c) and `dim_𝓜 𝒮_X ≤ n - 4`: if
`∇²f' = g_X / 2` and `|∇f'|² = f' - c` on `ℛ_X`, then every `a ∈ ℛ_X` is approximated by
`a' ∈ ℛ_X` having an integral curve of `-∇r` in `ℛ_X` on all of `[0, r(a'))`.
*Source:* behind l.770; l.769 (2.16(d) for `X`).
*Why true:* a maximal integral curve of the smooth field `V` on `{F > 0}` from `a'` is unit
speed with `r` decreasing at rate `1` (D-2a), so in the complete `X` it either lives on
`[0, r(a'))` or converges at a time `t₀ < r(a')` to a point of `𝒮_X` (a limit in `ℛ_X` with
`F > 0` would extend it). The flow of `-r∇r` is a homothety (`∇²(r²/2) = g_X`), so the
set of `a'` in a compact set with `r ∈ [s, T]` whose curve hits `𝒮_X` is covered, for each
`ε`, by `≲ ε^{-d'}` tubes of volume `≲ ε^{n-1}` around the lines through an `ε`-cover of the
hit points (`d' < n - 1`), hence is null; null sets have dense complement.
*Caveat (J456):* `HasMinkowskiDimLE` only covers `𝒮_X ∩ K` for compact `K`; the argument needs
the hit points from a small compact set of starting points to lie in a compact set, which
holds if `X` is proper (not a binder; check against the source or localize first).
*Size:* 300–500 lines; split next (maximal integral curves and escape, homothety, null exit
set from the Minkowski bound, null ⇒ dense complement). -/
def Box218RadialIntegralCurveDenseStatement' : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
        (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
      ∀ (a : reg.R) (δ : ℝ), 0 < δ → ∃ a' : reg.R, dist (reg.ι a) (reg.ι a') < δ ∧
        ∃ γ : ℝ → reg.R, γ 0 = a' ∧
          IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField reg.g f c)
            (Ico 0 (2 * Real.sqrt (f a' - c)))

/-- **(D-3) approximate descent.** As (C5-3′) with `d(x, a) ≤ r(a) + η` for a given `η > 0`.
Proved from (D-2a), (D-2b) (`box218ConeRadialApproxDescent'_of_children`). -/
def Box218ConeRadialApproxDescentStatement' : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
        (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
      ∀ (a : reg.R) (η : ℝ), 0 < η → ∃ x : X, dist x (reg.ι a) ≤ 2 * Real.sqrt (f a - c) + η ∧
        ∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε

/-! ## (D-1): a descent curve converges to the zero set -/

/-- **(D-1)** In the complete `X`, a descent curve from `a` converges as `t → r(a)` to a point
`x` of the zero set with `d(x, a) ≤ r(a)`. -/
theorem box218RadialDescentCurve_limit {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) (f : reg.R → ℝ) (c : ℝ) (a : reg.R)
    (h : Box218RadialDescentCurve reg f c a) :
    ∃ x : X, dist x (reg.ι a) ≤ 2 * Real.sqrt (f a - c) ∧
      ∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε := by
  have : CompleteSpace X := reg.singular.complete
  obtain ⟨γ, hγ0, hlip, hr⟩ := h
  set ρ : ℝ := 2 * Real.sqrt (f a - c) with hρ
  rcases (show 0 ≤ ρ by positivity).eq_or_lt with h0 | hpos
  · refine ⟨reg.ι a, by simp [← h0], fun ε hε => ⟨a, by simpa using hε, ?_⟩⟩
    have : Real.sqrt (f a - c) = 0 := by linarith
    have := Real.sqrt_eq_zero'.1 this
    linarith
  set t : ℕ → ℝ := fun k => ρ - ρ / ((k : ℝ) + 2) with ht
  have hk2 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 2 := fun k => by positivity
  have ht0 : ∀ k, 0 ≤ t k := fun k => by
    have : ρ / ((k : ℝ) + 2) ≤ ρ := div_le_self hpos.le (by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
    simp only [ht]; linarith
  have htlt : ∀ k, t k < ρ := fun k => by
    have : 0 < ρ / ((k : ℝ) + 2) := div_pos hpos (hk2 k)
    simp only [ht]; linarith
  have hmono : ∀ N k : ℕ, N ≤ k → ρ - ρ / ((N : ℝ) + 2) ≤ t k := fun N k hNk => by
    have : ρ / ((k : ℝ) + 2) ≤ ρ / ((N : ℝ) + 2) :=
      div_le_div_of_nonneg_left hpos.le (hk2 N) (by exact_mod_cast (by omega : N + 2 ≤ k + 2))
    simp only [ht]; linarith
  have hdist : ∀ j k : ℕ, dist (reg.ι (γ (t j))) (reg.ι (γ (t k))) ≤ |t j - t k| := by
    intro j k
    rcases le_total (t j) (t k) with hjk | hjk
    · rw [abs_of_nonpos (by linarith)]
      have := hlip (t j) (t k) (ht0 j) hjk (htlt k)
      linarith
    · rw [abs_of_nonneg (by linarith), dist_comm]
      exact hlip (t k) (t j) (ht0 k) hjk (htlt j)
  have hb : Tendsto (fun N : ℕ => ρ / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ρ).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
  have hcauchy : CauchySeq fun k => reg.ι (γ (t k)) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => ρ / ((N : ℝ) + 2)) (fun j k N hj hk => ?_) hb
    refine (hdist j k).trans ?_
    rw [abs_le]
    constructor <;> linarith [hmono N j hj, hmono N k hk, htlt j, htlt k]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, ?_, fun ε hε => ?_⟩
  · have hle : ∀ k, dist (reg.ι (γ (t k))) (reg.ι a) ≤ ρ := fun k => by
      have := hlip 0 (t k) le_rfl (ht0 k) (htlt k)
      rw [hγ0, dist_comm] at this
      linarith [htlt k]
    exact le_of_tendsto (hx.dist tendsto_const_nhds) (Eventually.of_forall hle)
  · have hε' : 0 < 2 * Real.sqrt ε := by positivity
    obtain ⟨k, hk1, hk2'⟩ := ((hx.eventually (ball_mem_nhds x hε)).and
      (hb.eventually (gt_mem_nhds hε'))).exists
    refine ⟨γ (t k), by rw [dist_comm]; exact hk1, ?_⟩
    have hrk := hr (t k) (ht0 k) (htlt k)
    have hsq : Real.sqrt (f (γ (t k)) - c) < Real.sqrt ε := by
      simp only [ht] at hrk
      linarith
    rcases lt_or_ge (f (γ (t k)) - c) 0 with hneg | hnn
    · linarith
    · exact (Real.sqrt_lt_sqrt_iff hnn).1 hsq

/-! ## Glue -/

/-- **Descent curves from integral curves.** (D-2a) turns the integral curves of (D-2b) into
descent curves in `(X, d)` (clause 3 of Definition 2.15: `d|_{ℛ_X} = d_g`). -/
theorem box218RadialDescentCurve_of_integralCurve
    (hcurve : Box218RadialIntegralCurveDescentStatement) {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ)
    (hc : ∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c)
    (a : reg.R) (γ : ℝ → reg.R) (hγ0 : γ 0 = a)
    (hγ : IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField reg.g f c)
      (Ico 0 (2 * Real.sqrt (f a - c)))) :
    Box218RadialDescentCurve reg f c a := by
  obtain ⟨hlen, hr⟩ := hcurve reg.R reg.g f c hc a γ hγ0 hγ
  refine ⟨γ, hγ0, fun s t hs hst ht => ?_, fun t h0 ht => (hr t h0 ht).le⟩
  have h := hlen s t hs hst ht
  rw [← reg.singular.edist_eq] at h
  exact (edist_le_ofReal (by linarith)).1 h

/-- **(D-3)** the approximate descent from (D-2a), (D-2b), (D-1) and (C5-2). -/
theorem box218ConeRadialApproxDescent'_of_children
    (hcurve : Box218RadialIntegralCurveDescentStatement)
    (hdense : Box218RadialIntegralCurveDenseStatement') :
    Box218ConeRadialApproxDescentStatement' := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet hcodim f c hhess hc a η hη
  obtain ⟨a', ha', γ, hγ0, hγ⟩ :=
    hdense L W hW hI X Sm reg hiff hmet hcodim f c hhess hc a (η / 2) (by positivity)
  obtain ⟨x, hxa', hx⟩ := box218RadialDescentCurve_limit reg f c a'
    (box218RadialDescentCurve_of_integralCurve hcurve reg f c hc a' γ hγ0 hγ)
  refine ⟨x, ?_, hx⟩
  have hab := gradNormSqrtLipschitz reg.R reg.g f c hc a' a
  rw [← reg.singular.edist_eq a' a, edist_dist,
    ← ENNReal.ofReal_add (by positivity) dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hab
  have htri := dist_triangle x (reg.ι a') (reg.ι a)
  rw [dist_comm (reg.ι a') (reg.ι a)] at hab htri
  linarith

/-- **(D-4) (C5-3′)** from the approximate descent and (C5-4′): the points `x_η ∈ Z` with
`d(x_η, a) ≤ r(a) + η` all coincide. -/
theorem box218ConeRadialDescent'_of_approx (happrox : Box218ConeRadialApproxDescentStatement')
    (huniq : Box218ConeRadialZeroUniqueStatement') : Box218ConeRadialDescentStatement' := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet hcodim f c hhess hc a
  obtain ⟨x, -, hx⟩ :=
    happrox L W hW hI X Sm reg hiff hmet hcodim f c hhess hc a 1 one_pos
  refine ⟨x, le_of_forall_pos_le_add fun η hη => ?_, hx⟩
  obtain ⟨y, hya, hy⟩ := happrox L W hW hI X Sm reg hiff hmet hcodim f c hhess hc a η hη
  obtain rfl : y = x := huniq L W hW hI X Sm reg hiff hmet hcodim f c hhess hc y x hy hx
  exact hya

/-- **(C5-3′) `Box218ConeRadialDescentStatement'`** over (D-2a), (D-2b) and (C5-4′). -/
theorem box218ConeRadialDescent'_of_children
    (hcurve : Box218RadialIntegralCurveDescentStatement)
    (hdense : Box218RadialIntegralCurveDenseStatement')
    (huniq : Box218ConeRadialZeroUniqueStatement') : Box218ConeRadialDescentStatement' :=
  box218ConeRadialDescent'_of_approx
    (box218ConeRadialApproxDescent'_of_children hcurve hdense) huniq

end RicciFlow.Bamler.Structure
