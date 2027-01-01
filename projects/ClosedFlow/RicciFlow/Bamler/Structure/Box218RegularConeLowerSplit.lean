/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RegularConeCosineLawSplit
import RicciFlow.Bamler.Structure.ConeRadialSweepTubeSplit

/-! # Box 2.18, (Cl-3a) `Box218RegularConeLowerStatement`, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, behind l.770; the target (Cl-3a) is frozen in
`Box218RegularConeCosineLawSplit.lean`: for `y, z ∈ Σ = S ∩ ℛ_X` and `t > 0`,
`1 + t² - 2 t cos θ(y, z) ≤ d(y, δ_t z)²`, `θ = min(π, d_Σ)` (`regularSphereAngle`).

Write `ρ = d(x₀, ·)` and `π q = δ_{1/ρ(q)} q` (the radial projection to `S`).

* (Lw-1, child, Riemannian) `Box218RegularLocalWarpedStatement`: near each `p ∈ ℛ_X \ {x₀}`,
  `(1 - η)((ρ q - ρ q')² + ρ q ρ q' d(π q, π q')²) ≤ d(q, q')²` (`ConeLocalWarpedBound`), the metric
  form of `g = dρ² + ρ² g_Σ`.
* (Lw-2, PROVED here) `polarChain_sqrt_le`: the planar polar-chain bound (Euclidean, via `ℂ`);
  helpers `coneDilation_proj_spec`, `coneDilation_dist_le` for (Lw-4), also proved.
* (Lw-4, child, metric) `ConeLowerOfLocalWarpedStatement`: (Lw-1) gives the lower bound for the
  variation of any continuous curve in `range ι \ {x₀}` from `y` to `δ_t z`.
* (Lw-3, glue, PROVED here) `box218RegularConeLower_of_children`: a near-shortest curve in `ℛ_X`
  (clause 3, `regularNearShortestCurve`); through `x₀` its variation is `≥ 1 + t`, otherwise
  (Lw-4) applies; let `ε → 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## (Lw-2) The planar polar chain (proved) -/

/-- **(Lw-2) The planar polar-chain bound.** For radii `ρ i ≥ 0` and angles `ψ i`, the planar points
`w i = ρ i e^{i ψ i}` satisfy `|w i - w (i+1)|² ≤ (ρ i - ρ (i+1))² + ρ i ρ (i+1) (ψ (i+1) - ψ i)²`
(as `2(1 - cos x) ≤ x²`), so by the triangle inequality
`√(ρ₀² + ρ_N² - 2 ρ₀ ρ_N cos(ψ_N - ψ₀)) = |w 0 - w N|` is at most the chain sum. -/
theorem polarChain_sqrt_le (N : ℕ) (ρ ψ : ℕ → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    Real.sqrt (ρ 0 ^ 2 + ρ N ^ 2 - 2 * ρ 0 * ρ N * Real.cos (ψ N - ψ 0)) ≤
      ∑ i ∈ Finset.range N,
        Real.sqrt ((ρ i - ρ (i + 1)) ^ 2 + ρ i * ρ (i + 1) * (ψ (i + 1) - ψ i) ^ 2) := by
  let w : ℕ → ℂ := fun i => (ρ i : ℂ) * Complex.exp ((ψ i : ℂ) * Complex.I)
  have hw : ∀ i j, dist (w i) (w j) =
      Real.sqrt (ρ i ^ 2 + ρ j ^ 2 - 2 * ρ i * ρ j * Real.cos (ψ j - ψ i)) := by
    intro i j
    rw [Complex.dist_eq, ← Real.sqrt_sq (norm_nonneg (w i - w j))]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    rw [Real.cos_sub]
    linear_combination ρ i ^ 2 * Real.sin_sq_add_cos_sq (ψ i) +
      ρ j ^ 2 * Real.sin_sq_add_cos_sq (ψ j)
  calc Real.sqrt (ρ 0 ^ 2 + ρ N ^ 2 - 2 * ρ 0 * ρ N * Real.cos (ψ N - ψ 0))
      = dist (w 0) (w N) := (hw 0 N).symm
    _ ≤ ∑ i ∈ Finset.range N, dist (w i) (w (i + 1)) := dist_le_range_sum_dist w N
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hw]
      apply Real.sqrt_le_sqrt
      have hc := Real.one_sub_sq_div_two_le_cos (x := ψ (i + 1) - ψ i)
      have hp := mul_nonneg (hρ i) (hρ (i + 1))
      nlinarith [mul_le_mul_of_nonneg_left hc hp]

/-! ## Children -/

/-- **The local warped-product bound** on `range ι \ {x₀}`: for `p ∈ range ι`, `p ≠ x₀` and
`η > 0` there is `r > 0` with
`(1 - η)((ρ q - ρ q')² + ρ q ρ q' d(π q, π q')²) ≤ d(q, q')²` for `q, q' ∈ range ι ∩ B(p, r)`,
where `ρ = d(x₀, ·)` and `π q = δ_{1/ρ(q)} q`. In a Euclidean cone this is an identity
(`|q - q'|² = (ρ - ρ')² + ρ ρ' |π q - π q'|²`). -/
def ConeLocalWarpedBound {X R : Type} [MetricSpace X] (ι : R → X) (x₀ : X) (δ : ℝ → X → X) :
    Prop :=
  ∀ p ∈ range ι, p ≠ x₀ → ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
    ∀ q ∈ range ι, ∀ q' ∈ range ι, dist p q < r → dist p q' < r →
      (1 - η) * ((dist x₀ q - dist x₀ q') ^ 2 +
        dist x₀ q * dist x₀ q' * dist (δ (dist x₀ q)⁻¹ q) (δ (dist x₀ q')⁻¹ q') ^ 2) ≤
        dist q q' ^ 2

/-- **Child (Lw-1): the local warped-product bound on `ℛ_X`.** Under the hypotheses of (Cl-3a)
(those of (Co-3a), with (Cl-1) and (Cl-2)): `ConeLocalWarpedBound reg.ι x₀ δ`.
*Why true:* fix `p = ι a`, `ρ(p) > 0`. By (Cl-1) `|∇ρ| = 1` near `a`; by (Cl-2) the curves
`λ ↦ δ_λ σ` are (reparametrised) flow lines of `W = -2∇f = -ρ∇ρ`, so `∂_λ(δ_λ σ) = ∇ρ`; by (Hv-2)
`HomothetyFlowConformalStatement` (`Φ_τ^* g = e^{-2τ} g`) each `δ_λ` is a `λ`-homothety of `g`
on `ℛ_X` (for `λ > 1` as the inverse of `δ_{1/λ}`). Hence `(ρ, σ) ↦ δ_ρ σ`, `σ ∈ Σ = S ∩ ℛ_X`
near `π p`, is a local diffeomorphism onto a neighbourhood of `a` with pullback metric
`dρ² + ρ² g_Σ` (Gauss lemma: `∇ρ ⊥ T Σ`). In the product chart `(ρ, x_Σ)` both sides are, up to
factors `1 ± o(1)` as `r → 0`, the quadratic form `Δρ² + ρ(p)² |Δx_Σ|²_{g_Σ(π p)}`: the lower bound
`d_g(q, q') ≥ (1 - o(1)) |Δx|_{g(a)}` for nearby points (clause 3: `d = d_g` on `ℛ_X`), the upper
bound `d(π q, π q') ≤ (1 + o(1)) |Δx_Σ|_{g_Σ(π p)}` from the chart segment in `Σ`, and
`ρ q ρ q' ≤ (1 + o(1)) ρ(p)²`. (Consistency: the cosine law (Co-3a) gives the bound with
`η = 0` and any `r`.) *Size:* 250–400 lines; split next into the product chart (Gauss lemma +
homothety) and the first-order chart comparison. -/
def Box218RegularLocalWarpedStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type) [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ) (δ : ℝ → X → X),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
    IsConeDilationFamily reg.ι x₀ δ →
    (∀ a : reg.R, reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) = f a - c) →
    (∀ (a : reg.R) (τ : ℝ), 0 ≤ τ →
      a ∈ homothetyFlowDomain reg.g f τ ∧
        reg.ι (homothetyFlowMap reg.g f τ a) = δ (Real.exp (-τ)) (reg.ι a)) →
    ConeLocalWarpedBound reg.ι x₀ δ

/-- **Child (Lw-4): the chain argument (metric).** Let `δ` be a dilation family about `x₀`
preserving `range ι` with the local warped-product bound. If `κ : [0, 1] → X` is continuous with
values in `range ι \ {x₀}`, from `y` to `δ_t z` (`y, z ∈ range ι`, `ρ(y) = ρ(z) = 1`, `t > 0`),
then `√(1 + t² - 2 t cos θ(y, z)) ≤ Var(κ)`.
*Why true:* `σ = π ∘ κ` is continuous (`(λ, x) ↦ δ_λ x` is jointly continuous,
`coneDilation_dist_le`, and `ρ ∘ κ > 0`), in `range ι` at distance `1` from `x₀`
(`coneDilation_proj_spec`), from `y` to `z` (clauses 3, 4), so `θ ≤ V := min(π, Var σ)`.
Fix `η ∈ (0, 1)`, `ε > 0`. Choose a partition with `Σ d(σ_i, σ_{i+1}) ≥ V - ε` and refine
it (sums only grow) below a Lebesgue number of the cover of the compact `κ([0, 1])` by the
balls of (Lw-1). With `φ_i` the partial sums, `Φ = φ_N`,
`Φ' = min(Φ, π)` and the scaled angles `ψ_i = φ_i Φ'/Φ` (increments `≤ d(σ_i, σ_{i+1})`),
(Lw-1) and `polarChain_sqrt_le` (`ρ_0 = 1`, `ρ_N = t`) give
`√(1 - η) √(1 + t² - 2 t cos Φ') ≤ Σ d(κ_i, κ_{i+1}) ≤ Var κ`, and `Φ' ≥ max(θ - ε, 0)` with
`cos` decreasing on `[0, π]`; let `η, ε → 0`.
*Size:* 200–300 lines; split next into (Lw-4a) `σ` continuous in `Σ`, (Lw-4b) the fine
partition, (Lw-4c) the scaled angles and limits. -/
def ConeLowerOfLocalWarpedStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (R : Type) (ι : R → X) (x₀ : X) (δ : ℝ → X → X),
    IsConeDilationFamily ι x₀ δ → ConeLocalWarpedBound ι x₀ δ →
    ∀ y ∈ range ι, ∀ z ∈ range ι, dist x₀ y = 1 → dist x₀ z = 1 → ∀ t : ℝ, 0 < t →
    ∀ κ : ℝ → X, ContinuousOn κ (Icc 0 1) → κ 0 = y → κ 1 = δ t z →
      (∀ s ∈ Icc (0 : ℝ) 1, κ s ∈ range ι ∧ κ s ≠ x₀) →
      ENNReal.ofReal (Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (regularSphereAngle ι x₀ y z))) ≤
        eVariationOn κ (Icc 0 1)

/-! ## Helpers for (Lw-4) (proved) -/

/-- **The radial projection** `π q = δ_{1/ρ(q)} q` of `q ∈ range ι \ {x₀}` lies in `range ι`, at
distance `1` from `x₀`, and `δ_{ρ(q)} (π q) = q`. -/
theorem coneDilation_proj_spec {X R : Type} [MetricSpace X] {ι : R → X} {x₀ : X}
    {δ : ℝ → X → X} (hδ : IsConeDilationFamily ι x₀ δ) {q : X} (hq : q ∈ range ι)
    (hq0 : q ≠ x₀) :
    δ (dist x₀ q)⁻¹ q ∈ range ι ∧ dist x₀ (δ (dist x₀ q)⁻¹ q) = 1 ∧
      δ (dist x₀ q) (δ (dist x₀ q)⁻¹ q) = q := by
  have hρ : 0 < dist x₀ q := dist_pos.2 (Ne.symm hq0)
  have hρi : 0 < (dist x₀ q)⁻¹ := inv_pos.2 hρ
  obtain ⟨a, rfl⟩ := hq
  refine ⟨hδ.2.2.2.2.1 _ hρi a, ?_, ?_⟩
  · calc dist x₀ (δ (dist x₀ (ι a))⁻¹ (ι a))
        = dist (δ (dist x₀ (ι a))⁻¹ x₀) (δ (dist x₀ (ι a))⁻¹ (ι a)) := by rw [hδ.2.1 _ hρi]
      _ = (dist x₀ (ι a))⁻¹ * dist x₀ (ι a) := hδ.1 _ hρi _ _
      _ = 1 := inv_mul_cancel₀ hρ.ne'
  · rw [hδ.2.2.2.1 _ _ hρ hρi, mul_inv_cancel₀ hρ.ne', hδ.2.2.1]

/-- **Joint continuity of the dilations**, quantitatively (clauses 1 and 6):
`d(δ_λ x, δ_μ x') ≤ λ d(x, x') + |λ - μ| d(x₀, x')`. -/
theorem coneDilation_dist_le {X R : Type} [MetricSpace X] {ι : R → X} {x₀ : X}
    {δ : ℝ → X → X} (hδ : IsConeDilationFamily ι x₀ δ) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x x' : X) :
    dist (δ lam x) (δ mu x') ≤ lam * dist x x' + |lam - mu| * dist x₀ x' :=
  (dist_triangle _ (δ lam x') _).trans_eq
    (by rw [hδ.1 lam hlam, hδ.2.2.2.2.2 lam mu hlam hmu])

/-! ## (Lw-3) Glue -/

/-- **(Cl-3a) `Box218RegularConeLowerStatement`** over (Lw-1) and (Lw-4). Clause 3 gives a curve
`γ` in `ℛ_X` from `y` to `δ_t z` with `Var(ι ∘ γ) ≤ d(y, δ_t z) + ε` (`regularNearShortestCurve`).
If it meets `x₀`, `Var ≥ d(y, x₀) + d(x₀, δ_t z) = 1 + t ≥ √(1 + t² - 2 t cos θ)`; otherwise
(Lw-4) bounds `Var` below by the same root. Let `ε → 0` and square. -/
theorem box218RegularConeLower_of_children (hloc : Box218RegularLocalWarpedStatement)
    (hmet : ConeLowerOfLocalWarpedStatement) : Box218RegularConeLowerStatement := by
  intro n _ X _ reg f x₀ c δ hhess hf hδ heik hray y hy z hz hy1 hz1 t ht
  have hL := hloc X reg f x₀ c δ hhess hf hδ heik hray
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨z₀, rfl⟩ := hz
  obtain ⟨b, hb⟩ := hδ.2.2.2.2.1 t ht z₀
  have hcos1 := Real.cos_le_one (regularSphereAngle reg.ι x₀ (reg.ι a) (reg.ι z₀))
  have hcos2 := Real.neg_one_le_cos (regularSphereAngle reg.ι x₀ (reg.ι a) (reg.ι z₀))
  have hQ0 : 0 ≤ 1 + t ^ 2 - 2 * t *
      Real.cos (regularSphereAngle reg.ι x₀ (reg.ι a) (reg.ι z₀)) := by
    nlinarith [sq_nonneg (1 - t), mul_nonneg ht.le (sub_nonneg.2 hcos1)]
  have hQt : Real.sqrt (1 + t ^ 2 - 2 * t *
      Real.cos (regularSphereAngle reg.ι x₀ (reg.ι a) (reg.ι z₀))) ≤ 1 + t := by
    refine (Real.sqrt_le_left (by linarith)).2 ?_
    nlinarith [mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ 1 + Real.cos
      (regularSphereAngle reg.ι x₀ (reg.ι a) (reg.ι z₀)))]
  refine (Real.sqrt_le_left dist_nonneg).1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨γ, hγ0, hγ1, hγc, hγv⟩ := regularNearShortestCurve reg a b ε hε
  rw [hb] at hγv
  have hιc : Continuous reg.ι := reg.singular.isOpenEmbedding.continuous
  have hκc : ContinuousOn (reg.ι ∘ γ) (Icc 0 1) := hιc.comp_continuousOn hγc
  have hDε : 0 ≤ dist (reg.ι a) (δ t (reg.ι z₀)) + ε := by positivity
  by_cases hx : ∃ s ∈ Icc (0 : ℝ) 1, reg.ι (γ s) = x₀
  · obtain ⟨s, hs, hsx⟩ := hx
    have hsplit := eVariationOn.Icc_add_Icc (reg.ι ∘ γ) (s := univ) hs.1 hs.2 (mem_univ s)
    simp only [univ_inter] at hsplit
    have e1 := eVariationOn.edist_le (reg.ι ∘ γ) (s := Icc 0 s) (left_mem_Icc.2 hs.1)
      (right_mem_Icc.2 hs.1)
    have e2 := eVariationOn.edist_le (reg.ι ∘ γ) (s := Icc s 1) (left_mem_Icc.2 hs.2)
      (right_mem_Icc.2 hs.2)
    simp only [Function.comp_apply, hγ0, hγ1, hsx, hb] at e1 e2
    have hsum := (add_le_add e1 e2).trans (hsplit.le.trans hγv)
    have hd1 : dist (reg.ι a) x₀ = 1 := by rw [dist_comm]; exact hy1
    have hd2 : dist x₀ (δ t (reg.ι z₀)) = t := by
      calc dist x₀ (δ t (reg.ι z₀)) = dist (δ t x₀) (δ t (reg.ι z₀)) := by rw [hδ.2.1 t ht]
        _ = t * dist x₀ (reg.ι z₀) := hδ.1 t ht _ _
        _ = t := by rw [hz1, mul_one]
    rw [edist_dist, edist_dist, hd1, hd2, ← ENNReal.ofReal_add zero_le_one ht.le] at hsum
    have h1t := (ENNReal.ofReal_le_ofReal_iff hDε).1 hsum
    linarith
  · push Not at hx
    have hm := hmet X reg.R reg.ι x₀ δ hδ hL (reg.ι a) ⟨a, rfl⟩ (reg.ι z₀) ⟨z₀, rfl⟩ hy1 hz1 t ht
      (reg.ι ∘ γ) hκc (by simp [hγ0]) (by simp [hγ1, hb]) fun s hs => ⟨⟨γ s, rfl⟩, hx s hs⟩
    exact (ENNReal.ofReal_le_ofReal_iff hDε).1 (hm.trans hγv)

end RicciFlow.Bamler.Structure
