/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitAtAgeProof
import RicciFlow.Bamler.Structure.ConeLimitRadialTranslationFlow
import RicciFlow.Analysis.Manifold.CommutingFlowActionProof
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # The split radial cone structure (the cone theorem with a `0`-dimensional link)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5762–5776) and its proof (lines 5838–5850), with `k = n - 1`.

`splitRadialConeStructure_of_children` proves the frozen `SplitRadialConeStructureStatement n`
(every `n`) over the generic commuting-flow action `CommutingFlowActionStatement` and three
named children of Riemannian geometry and measure theory
(`splitRadialConeStructure_of_flowPreserves` replaces the first by its open child
`FlowPreservesFieldStatement`):

* `GradientBracketVanishingStatement`: `[∇f, ∇h] = 0` when `∇²h = 0` and `∇²f(·, ∇h) = 0`;
* `GradientPairingDerivStatement`: `d⟨∇f, ∇h⟩(v) = ∇²f(v, ∇h) + ∇²h(v, ∇f)`;
* `ConeBranchVolumeStatement`: an injective map of the half space `{s > 0} ⊆ ℝ × ℝᵏ` into an
  `(k + 1)`-manifold pulling `g` back to `ds² + |dy|²` has open image, and pushes Lebesgue
  measure to the Riemannian volume on it.

Proof (assembly). On `U = {q > 0}` the fields `∇q`, `∇y_j` commute (first child) and are
complete in `U`: `q = q₀ e^{4t}` along `∇q`; along `∇y_j` the pairing `⟨∇q, ∇y_j⟩` is constant
(second child, `∇²q(·, ∇y_j) = 0`, `∇²y_j = 0`), so `q = q₀ + ⟨∇q, ∇y_j⟩ t ≥ 0` forces
`⟨∇q, ∇y_j⟩ = 0`. The action `Ψ` gives `q ∘ Ψ_a = e^{4 a₀} q` and `y ∘ Ψ_a = y + a'`. On the link
`{q = 1, y = 0}` the cone map is `(s, w) ↦ Ψ_b(½ log s, w)`, with differential
`v ↦ (v₁ / 2s) ∇q + Σ v₂ⱼ ∇y_j`, an isometry for `ds² + |dw|²` since `|∇q|² = 4 s²`. Injectivity
reads off `(s, w)` from `(√q, y)` and inverts the action; surjectivity flows back to the link.
Each branch carries the weighted volume `∫_{s > 0} e^{-c(s² + |w|²)} > 0` on disjoint open
images (third child), so the link is finite; it is nonempty since `∇²q ≠ 0` forces `q ≢ 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-! ## The children -/

/-- **Child (gradient fields commute; `Thm_limit_from_almost_cone`, proof, line 5838).** On a
Riemannian manifold, if `∇²h = 0` and `∇²f(v, ∇h) = 0` for all `v`, then `[∇f, ∇h] = 0`.
Bamler III, `RF-30-arxiv-2.tex`, lines 5762–5776 and 5838–5850: used for the commuting frame
`∇q∞, ∇y∞_j`.

Why true. The Levi-Civita connection is torsion free, so
`[∇f, ∇h] = ∇_{∇f} ∇h - ∇_{∇h} ∇f`, and `⟨∇_X ∇u, Y⟩ = ∇²u(X, Y)`. Hence
`⟨[∇f, ∇h], Y⟩ = ∇²h(∇f, Y) - ∇²f(∇h, Y) = 0 - 0` by the symmetry of `∇²f`. -/
def GradientBracketVanishingStatement : Prop :=
  ∀ (n : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (𝔼 n) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space N] [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 n) N) (f h : N → ℝ),
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h →
    (∀ z, hessTensorAt g h z = 0) →
    (∀ z (v : TangentSpace (𝓡 n) z), hessTensorAt g f z (vec2 v (gradientFun g h z)) = 0) →
    ∀ x, VectorField.mlieBracket (𝓡 n) (gradientFun g f) (gradientFun g h) x = 0

/-- **Child (metric compatibility for gradient pairings; `Thm_limit_from_almost_cone`, proof,
line 5838).** On a Riemannian manifold, for smooth `f`, `h` the function `⟨∇f, ∇h⟩` is
differentiable with `d⟨∇f, ∇h⟩(v) = ∇²f(v, ∇h) + ∇²h(v, ∇f)`. Bamler III, `RF-30-arxiv-2.tex`,
lines 5762–5776 and 5838–5850: used to show `⟨∇q∞, ∇y∞_j⟩` is locally constant.

Why true. `⟨∇f, ∇h⟩` is smooth (smooth metric, smooth gradients), and the Levi-Civita
connection is metric: `v⟨∇f, ∇h⟩ = ⟨∇_v ∇f, ∇h⟩ + ⟨∇f, ∇_v ∇h⟩ = ∇²f(v, ∇h) + ∇²h(v, ∇f)`. -/
def GradientPairingDerivStatement : Prop :=
  ∀ (n : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (𝔼 n) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space N] [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 n) N) (f h : N → ℝ),
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h → ∀ x,
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => g.inner z (gradientFun g f z) (gradientFun g h z))
      x ∧
    ∀ v : TangentSpace (𝓡 n) x,
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z => g.inner z (gradientFun g f z) (gradientFun g h z)) x v =
        hessTensorAt g f x (vec2 v (gradientFun g h x)) +
          hessTensorAt g h x (vec2 v (gradientFun g f x))

/-- **Child (volume of an isometric branch; `Thm_limit_from_almost_cone`, proof, lines
5838–5850).** Let `F : ℝ × ℝᵏ → N` be smooth and injective on the half space `{s > 0}`, with
`F^* g = ds² + |dy|²` there, where `N` is a Hausdorff σ-compact `(k + 1)`-manifold. Then
`F({s > 0})` is open and, for every continuous `h ≥ 0`,
`∫_{F({s > 0})} h dvol_g = ∫_{s > 0} h ∘ F ds dy`. Bamler III, `RF-30-arxiv-2.tex`, lines
5762–5776 and 5838–5850: used to show that the link is finite.

Why true. `dF` is an isometry onto the `(k + 1)`-dimensional tangent spaces, so `F` is a local
diffeomorphism (inverse function theorem), hence an open map; being injective, it is a
diffeomorphism of `{s > 0}` onto the open set `F({s > 0})`. In the charts of `N` the
Riemannian density is `√det g`, and the change of variables formula for `F` with
`det(dFᵀ g dF) = 1` gives the equality of measures. -/
def ConeBranchVolumeStatement : Prop :=
  ∀ (n k : ℕ), k + 1 = n →
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (𝔼 n) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space N] [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 n) N)
    (F : ConeHalfModel k → N),
    ContMDiffOn 𝓘(ℝ, ConeHalfModel k) (𝓡 n) ∞ F {z | 0 < z.1} →
    InjOn F {z | 0 < z.1} →
    (∀ z : ConeHalfModel k, 0 < z.1 → ∀ v w : ConeHalfModel k,
      g.inner (F z) (mfderiv 𝓘(ℝ, ConeHalfModel k) (𝓡 n) F z v)
        (mfderiv 𝓘(ℝ, ConeHalfModel k) (𝓡 n) F z w) = coneEuclideanMetricCoord k (z, v, w)) →
    IsOpen (F '' {z | 0 < z.1}) ∧
    ∀ h : N → ℝ≥0∞, Continuous h →
      ∫⁻ x in F '' {z | 0 < z.1}, h x
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g =
        ∫⁻ z in {z : ConeHalfModel k | 0 < z.1}, h (F z)

/-! ## Calculus helpers -/

namespace SplitRadialCone

/-- The chain rule along an integral curve in an `n`-manifold. -/
theorem hasDerivAt_comp_of_smulRight {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (𝔼 n) M] {c : ℝ → M} {τ : ℝ} {w : TangentSpace (𝓡 n) (c τ)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) c τ ((1 : ℝ →L[ℝ] ℝ).smulRight w)) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (c τ)) :
    HasDerivAt (f ∘ c) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (c τ) w) τ := by
  have h := hf.hasMFDerivAt.comp τ hc
  have h'' : HasFDerivAt (f ∘ c) (ContinuousLinearMap.toSpanSingleton ℝ
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (c τ) w : ℝ)) τ := by
    refine (hasMFDerivAt_iff_hasFDerivAt.mp h).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (c τ) ((1 : ℝ) • w) =
      (1 : ℝ) • (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (c τ) w : ℝ)
    rw [one_smul, one_smul]
  exact h''

/-- The chain rule along an integral curve of a field `W`: `(f ∘ γ)' = df(W)`. -/
theorem hasDerivAt_comp_of_isMIntegralCurve {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (𝔼 n) M] {γ : ℝ → M} {W : (x : M) → TangentSpace (𝓡 n) x}
    (hγ : IsMIntegralCurve γ W) (τ : ℝ) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (γ τ)) :
    HasDerivAt (f ∘ γ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ τ) (W (γ τ))) τ := by
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ τ ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ τ))) := hγ τ
  exact hasDerivAt_comp_of_smulRight hc hf

end SplitRadialCone

open SplitRadialCone

/-! ## The assembly -/

/-- **The split radial cone structure, over the commuting-flow action and three children.**
Bamler III, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone` (lines 5762–5776) and its proof
(lines 5838–5850), with `k = n - 1`. -/
theorem splitRadialConeStructure_of_children {n : ℕ}
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u})
    (hB : GradientBracketVanishingStatement.{u}) (hP : GradientPairingDerivStatement.{u})
    (hV : ConeBranchVolumeStatement.{u}) :
    SplitRadialConeStructureStatement.{u} n := by
  intro hn N _ _ _ _ _ g yinf q hys hqs hON hHy hGq hHq hcomp c hc hvol hne
  have hk : codimTwoSplitDim n + 1 = n := by simp only [codimTwoSplitDim]; omega
  generalize codimTwoSplitDim n = k at *
  -- the differential through the gradient
  have hd : ∀ (f : N → ℝ) (z : N) (v : TangentSpace (𝓡 n) z),
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f z v = g.inner z (gradientFun g f z) v :=
    fun f z v => (inner_gradientFun g f z v).symm
  have hq0 : ∀ z, 0 ≤ q z := fun z => by
    have h := metric_inner_self_nonneg g z (gradientFun g q z)
    rw [hGq] at h
    linarith
  let U : Set N := {z | 0 < q z}
  have hUo : IsOpen U := isOpen_lt continuous_const hqs.continuous
  -- `∇²q(·, ∇y_j) = 0`
  have hHqy : ∀ j z (v : TangentSpace (𝓡 n) z),
      hessTensorAt g q z (vec2 v (gradientFun g (yinf j) z)) = 0 := by
    intro j z v
    rw [hHq]
    have hs : ∑ i, g.inner z (gradientFun g (yinf i) z) v *
        g.inner z (gradientFun g (yinf i) z) (gradientFun g (yinf j) z) =
        g.inner z (gradientFun g (yinf j) z) v := by
      simp only [hON, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hs, g.symm z v]
    ring
  have hHy0 : ∀ j z (v w : TangentSpace (𝓡 n) z), hessTensorAt g (yinf j) z (vec2 v w) = 0 := by
    intro j z v w
    rw [hHy j z]
    rfl
  -- along a `∇y_j` curve, `⟨∇q, ∇y_j⟩ = 0` and `q` is constant
  have hcurve : ∀ z ∈ U, ∀ j, ∀ γ : ℝ → N, γ 0 = z →
      IsMIntegralCurve γ (gradientFun g (yinf j)) →
      g.inner z (gradientFun g q z) (gradientFun g (yinf j) z) = 0 ∧ ∀ t, q (γ t) = q z := by
    intro z hz j γ hγ0 hγ
    have hφ : ∀ t, g.inner (γ t) (gradientFun g q (γ t)) (gradientFun g (yinf j) (γ t)) =
        g.inner z (gradientFun g q z) (gradientFun g (yinf j) z) := by
      intro t
      have h := eq_add_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
        (g := fun τ => g.inner (γ τ) (gradientFun g q (γ τ)) (gradientFun g (yinf j) (γ τ)))
        (d := 0) (fun τ _ => by
          obtain ⟨hmd, hval⟩ := hP n N g q (yinf j) hqs (hys j) (γ τ)
          have h1 := hasDerivAt_comp_of_isMIntegralCurve hγ τ hmd
          rw [hval, hHqy, hHy0, add_zero] at h1
          exact h1) t (mem_univ t)
      simp only [zero_mul, add_zero] at h
      rw [hγ0] at h
      exact h
    have hlin : ∀ t, q (γ t) = q z +
        g.inner z (gradientFun g q z) (gradientFun g (yinf j) z) * t := by
      intro t
      have h := eq_add_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
        (g := fun τ => q (γ τ))
        (d := g.inner z (gradientFun g q z) (gradientFun g (yinf j) z)) (fun τ _ => by
          have h1 := hasDerivAt_comp_of_isMIntegralCurve hγ τ
            ((hqs (γ τ)).mdifferentiableAt (by simp))
          rw [hd, hφ] at h1
          exact h1) t (mem_univ t)
      simp only [hγ0] at h
      exact h
    have h0 : g.inner z (gradientFun g q z) (gradientFun g (yinf j) z) = 0 := by
      by_contra hne0
      have h := hlin (-(q z + 1) / g.inner z (gradientFun g q z) (gradientFun g (yinf j) z))
      rw [mul_div_cancel₀ _ hne0] at h
      linarith [hq0 (γ (-(q z + 1) / g.inner z (gradientFun g q z)
        (gradientFun g (yinf j) z)))]
    refine ⟨h0, fun t => ?_⟩
    rw [hlin t, h0, zero_mul, add_zero]
  have horth : ∀ z ∈ U, ∀ j, g.inner z (gradientFun g q z) (gradientFun g (yinf j) z) = 0 := by
    intro z hz j
    obtain ⟨γ, hγ0, hγ⟩ := (hcomp z hz).2 j
    exact (hcurve z hz j γ hγ0 hγ).1
  -- the fields
  let V : Option (Fin k) → (x : N) → TangentSpace (𝓡 n) x := fun o =>
    Option.elim o (gradientFun g q) fun j => gradientFun g (yinf j)
  have hVs : ∀ o, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, V o x⟩ : TangentBundle (𝓡 n) N) := by
    rintro (_ | j)
    · exact gradientFun_smooth g hqs
    · exact gradientFun_smooth g (hys j)
  have hbr : ∀ o o', ∀ x ∈ U, VectorField.mlieBracket (𝓡 n) (V o) (V o') x = 0 := by
    have hqy : ∀ j x, VectorField.mlieBracket (𝓡 n) (gradientFun g q)
        (gradientFun g (yinf j)) x = 0 :=
      fun j => hB n N g q (yinf j) hqs (hys j) (hHy j) (hHqy j)
    rintro (_ | i) (_ | j) x _
    · simp [V]
    · exact hqy j x
    · change VectorField.mlieBracket (𝓡 n) (gradientFun g (yinf i)) (gradientFun g q) x = 0
      rw [VectorField.mlieBracket_swap_apply, hqy i x, neg_zero]
    · exact hB n N g (yinf i) (yinf j) (hys i) (hys j) (hHy j) (fun z v => hHy0 i z _ _) x
  have hcpl : ∀ o, ∀ x ∈ U, ∃ γ : ℝ → N, γ 0 = x ∧ IsMIntegralCurve γ (V o) ∧
      ∀ t, γ t ∈ U := by
    rintro (_ | j) x hx
    · obtain ⟨γ, hγ0, hγ⟩ := (hcomp x hx).1
      refine ⟨γ, hγ0, hγ, fun t => ?_⟩
      have h := eq_exp_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
        (g := fun τ => q (γ τ)) (c := 4) (fun τ _ => by
          have h1 := hasDerivAt_comp_of_isMIntegralCurve hγ τ
            ((hqs (γ τ)).mdifferentiableAt (by simp))
          rw [hd, hGq] at h1
          exact h1) t (mem_univ t)
      change 0 < q (γ t)
      simp only [hγ0] at h
      rw [h]
      exact mul_pos (Real.exp_pos _) hx
    · obtain ⟨γ, hγ0, hγ⟩ := (hcomp x hx).2 j
      refine ⟨γ, hγ0, hγ, fun t => ?_⟩
      change 0 < q (γ t)
      rw [(hcurve x hx j γ hγ0 hγ).2 t]
      exact hx
  obtain ⟨Ψ, hΨ0, hΨU, hΨadd, hΨs, hΨd⟩ := hG (𝔼 n) (𝔼 n) (𝓡 n) N (Option (Fin k)) V U hUo
    hVs hbr hcpl
  -- the action is differentiable
  have hΨmd : ∀ x ∈ U, ∀ a, MDifferentiableAt 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 n) (Ψ x) a := by
    intro x hx a
    have h1 : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, Option (Fin k) → ℝ)) (𝓡 n) ∞
        (fun p : N × (Option (Fin k) → ℝ) => Ψ p.1 p.2) (x, a) :=
      hΨs.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
    have h2 : ContMDiffAt 𝓘(ℝ, Option (Fin k) → ℝ) ((𝓡 n).prod 𝓘(ℝ, Option (Fin k) → ℝ)) ∞
        (fun a' => (x, a')) a := contMDiffAt_const.prodMk contMDiffAt_id
    exact (h1.comp a h2).mdifferentiableAt (by simp)
  have hfd : ∀ x ∈ U, ∀ f : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ a,
      HasFDerivAt (fun a' => f (Ψ x a'))
        ((mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Ψ x a)).comp
          (mfderiv 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 n) (Ψ x) a)) a := by
    intro x hx f hf a
    exact hasMFDerivAt_iff_hasFDerivAt.mp
      (((hf (Ψ x a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
        (hΨmd x hx a).hasMFDerivAt)
  have hfv : ∀ x ∈ U, ∀ (f : N → ℝ) a (b : Option (Fin k) → ℝ),
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Ψ x a) (mfderiv 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 n) (Ψ x) a b) =
        b none * g.inner (Ψ x a) (gradientFun g f (Ψ x a)) (gradientFun g q (Ψ x a)) +
        ∑ j, b (some j) *
          g.inner (Ψ x a) (gradientFun g f (Ψ x a)) (gradientFun g (yinf j) (Ψ x a)) := by
    intro x hx f a b
    rw [hΨd x hx a b, map_sum, Fintype.sum_option]
    simp only [map_smul, hd, smul_eq_mul]
    rfl
  -- the rates of `q` and `y` along the action
  have hqΨ : ∀ x ∈ U, ∀ a : Option (Fin k) → ℝ, q (Ψ x a) = Real.exp (4 * a none) * q x := by
    intro x hx a
    have h := eq_exp_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
      (g := fun τ : ℝ => q (Ψ x (τ • a))) (c := 4 * a none) (fun τ _ => by
        have hU' := hΨU x hx (τ • a)
        have h1 := HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => y • a) τ
          (hfd x hx q hqs (τ • a)) ((hasDerivAt_id' τ).smul_const a)
        have hv := hfv x hx q (τ • a) a
        rw [hGq] at hv
        simp only [horth _ hU', mul_zero, Finset.sum_const_zero, add_zero] at hv
        refine h1.congr_deriv ?_
        rw [one_smul]
        exact hv.trans (by rw [mul_left_comm, ← mul_assoc])) 1 (mem_univ 1)
    simp only [one_smul, zero_smul, mul_one, hΨ0 x hx] at h
    exact h
  have hyΨ : ∀ x ∈ U, ∀ (a : Option (Fin k) → ℝ) i,
      yinf i (Ψ x a) = yinf i x + a (some i) := by
    intro x hx a i
    have h := eq_add_mul_of_hasDerivAt isOpen_univ isPreconnected_univ (mem_univ 0)
      (g := fun τ : ℝ => yinf i (Ψ x (τ • a))) (d := a (some i)) (fun τ _ => by
        have hU' := hΨU x hx (τ • a)
        have hs : g.inner (Ψ x (τ • a)) (gradientFun g (yinf i) (Ψ x (τ • a)))
            (gradientFun g q (Ψ x (τ • a))) = 0 := by
          rw [g.symm]
          exact horth _ hU' i
        have h1 := HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => y • a) τ
          (hfd x hx (yinf i) (hys i) (τ • a)) ((hasDerivAt_id' τ).smul_const a)
        have hv := hfv x hx (yinf i) (τ • a) a
        simp only [hs, hON, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true] at hv
        refine h1.congr_deriv ?_
        rw [one_smul]
        exact hv) 1 (mem_univ 1)
    simp only [one_smul, zero_smul, mul_one, hΨ0 x hx] at h
    exact h
  have hinv : ∀ x ∈ U, ∀ a, Ψ (Ψ x a) (-a) = x := fun x hx a => by
    rw [hΨadd x hx, add_neg_cancel, hΨ0 x hx]
  -- the link and the cone map
  let A : ConeHalfModel k → (Option (Fin k) → ℝ) := fun z o =>
    Option.elim o (2⁻¹ * Real.log z.1) fun j => z.2 j
  let cone : N → ConeHalfModel k → N := fun b z => Ψ b (A z)
  let Lk : Set N := {b | q b = 1 ∧ ∀ j, yinf j b = 0}
  have hLU : ∀ b ∈ Lk, b ∈ U := fun b hb => by
    change 0 < q b
    rw [hb.1]
    exact one_pos
  have hqc : ∀ b ∈ Lk, ∀ z : ConeHalfModel k, 0 < z.1 → q (cone b z) = z.1 ^ 2 := by
    intro b hb z hz
    change q (Ψ b (A z)) = _
    rw [hqΨ b (hLU b hb), hb.1, mul_one]
    change Real.exp (4 * (2⁻¹ * Real.log z.1)) = _
    rw [show 4 * (2⁻¹ * Real.log z.1) = Real.log z.1 + Real.log z.1 by ring, Real.exp_add,
      Real.exp_log hz, sq]
  have hyc : ∀ b ∈ Lk, ∀ (z : ConeHalfModel k) j, yinf j (cone b z) = z.2 j := by
    intro b hb z j
    change yinf j (Ψ b (A z)) = _
    rw [hyΨ b (hLU b hb), hb.2 j, zero_add]
    rfl
  have hinj : ∀ b ∈ Lk, ∀ b' ∈ Lk, ∀ z z' : ConeHalfModel k, 0 < z.1 → 0 < z'.1 →
      cone b z = cone b' z' → b = b' ∧ z = z' := by
    intro b hb b' hb' z z' hz hz' heq
    have h1 : z.1 = z'.1 := by
      have h := congrArg q heq
      rw [hqc b hb z hz, hqc b' hb' z' hz'] at h
      exact (pow_left_inj₀ hz.le hz'.le two_ne_zero).mp h
    have h2 : z.2 = z'.2 := by
      refine PiLp.ext fun j => ?_
      have h := congrArg (yinf j) heq
      rwa [hyc b hb, hyc b' hb'] at h
    have hzz : z = z' := Prod.ext h1 h2
    subst hzz
    refine ⟨?_, rfl⟩
    have h := congrArg (fun x => Ψ x (-A z)) heq
    change Ψ (Ψ b (A z)) (-A z) = Ψ (Ψ b' (A z)) (-A z) at h
    rwa [hinv b (hLU b hb), hinv b' (hLU b' hb')] at h
  have hsurj : ∀ x, 0 < q x → ∃ b ∈ Lk, ∃ w : ConeHalfModel k, 0 < w.1 ∧ cone b w = x := by
    intro x hx
    let a : Option (Fin k) → ℝ := fun o =>
      Option.elim o (-(4⁻¹ * Real.log (q x))) fun j => -yinf j x
    let w : ConeHalfModel k := (Real.sqrt (q x), WithLp.toLp 2 fun j => yinf j x)
    refine ⟨Ψ x a, ⟨?_, fun j => ?_⟩, w, Real.sqrt_pos.mpr hx, ?_⟩
    · rw [hqΨ x hx]
      change Real.exp (4 * -(4⁻¹ * Real.log (q x))) * q x = 1
      rw [show 4 * -(4⁻¹ * Real.log (q x)) = -Real.log (q x) by ring, Real.exp_neg,
        Real.exp_log hx, inv_mul_cancel₀ hx.ne']
    · rw [hyΨ x hx]
      change yinf j x + -yinf j x = 0
      ring
    · change Ψ (Ψ x a) (A w) = x
      rw [hΨadd x hx]
      have hsum : a + A w = 0 := by
        funext o
        cases o with
        | none =>
          change -(4⁻¹ * Real.log (q x)) + 2⁻¹ * Real.log (Real.sqrt (q x)) = 0
          rw [Real.log_sqrt hx.le]
          ring
        | some j =>
          change -yinf j x + yinf j x = 0
          ring
      rw [hsum, hΨ0 x hx]
  -- smoothness and the differential of the cone map
  have hAs : ContMDiffOn 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, Option (Fin k) → ℝ) ∞ A
      {z | 0 < z.1} := by
    rw [contMDiffOn_iff_contDiffOn]
    refine contDiffOn_pi.2 fun o => ?_
    cases o with
    | none =>
      exact contDiffOn_const.mul (Real.contDiffOn_log.comp contDiff_fst.contDiffOn
        fun z (hz : 0 < z.1) => hz.ne')
    | some j =>
      exact ((EuclideanSpace.proj j : 𝔼 k →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  have hcs : ∀ b ∈ Lk, ContMDiffOn 𝓘(ℝ, ConeHalfModel k) (𝓡 n) ∞ (cone b) {z | 0 < z.1} := by
    intro b hb
    have hmap : ContMDiffOn 𝓘(ℝ, ConeHalfModel k) ((𝓡 n).prod 𝓘(ℝ, Option (Fin k) → ℝ)) ∞
        (fun z => (b, A z)) {z | 0 < z.1} := contMDiffOn_const.prodMk hAs
    exact hΨs.comp hmap fun z _ => ⟨hLU b hb, mem_univ _⟩
  let D : ConeHalfModel k → (ConeHalfModel k →L[ℝ] (Option (Fin k) → ℝ)) := fun z =>
    ContinuousLinearMap.pi fun o => Option.elim o
      ((2⁻¹ : ℝ) • (z.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ (𝔼 k)))
      fun j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 k))
  have hAd : ∀ z : ConeHalfModel k, 0 < z.1 → HasFDerivAt A (D z) z := by
    intro z hz
    refine hasFDerivAt_pi'.2 fun o => ?_
    simp only [D, ContinuousLinearMap.proj_pi]
    cases o with
    | none => exact (hasFDerivAt_fst.log hz.ne').const_mul (2⁻¹ : ℝ)
    | some j =>
      exact (EuclideanSpace.proj j : 𝔼 k →L[ℝ] ℝ).hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
  have hmf : ∀ b ∈ Lk, ∀ z : ConeHalfModel k, 0 < z.1 → ∀ v : ConeHalfModel k,
      mfderiv 𝓘(ℝ, ConeHalfModel k) (𝓡 n) (cone b) z v =
        (2⁻¹ * (z.1⁻¹ * v.1)) • gradientFun g q (cone b z) +
          ∑ j, v.2 j • gradientFun g (yinf j) (cone b z) := by
    intro b hb z hz v
    have h : HasMFDerivAt 𝓘(ℝ, ConeHalfModel k) (𝓡 n) (cone b) z
        ((mfderiv 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 n) (Ψ b) (A z)).comp (D z)) :=
      (hΨmd b (hLU b hb) (A z)).hasMFDerivAt.comp z
        (hasMFDerivAt_iff_hasFDerivAt.mpr (hAd z hz))
    rw [h.mfderiv]
    change mfderiv 𝓘(ℝ, Option (Fin k) → ℝ) (𝓡 n) (Ψ b) (A z) (D z v) = _
    rw [hΨd b (hLU b hb) (A z) (D z v), Fintype.sum_option]
    rfl
  have hiso : ∀ b ∈ Lk, ∀ z : ConeHalfModel k, 0 < z.1 → ∀ v w : ConeHalfModel k,
      g.inner (cone b z) (mfderiv 𝓘(ℝ, ConeHalfModel k) (𝓡 n) (cone b) z v)
        (mfderiv 𝓘(ℝ, ConeHalfModel k) (𝓡 n) (cone b) z w) =
        coneEuclideanMetricCoord k (z, v, w) := by
    intro b hb z hz v w
    have hx : cone b z ∈ U := hΨU b (hLU b hb) (A z)
    have hqy := horth _ hx
    have hyq : ∀ j, g.inner (cone b z) (gradientFun g (yinf j) (cone b z))
        (gradientFun g q (cone b z)) = 0 := fun j => by
      rw [g.symm]
      exact hqy j
    rw [hmf b hb z hz v, hmf b hb z hz w]
    simp only [map_add, map_smul, map_sum, add_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, hGq, hqy, hyq, hON, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hqc b hb z hz]
    simp only [coneEuclideanMetricCoord, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    field_simp
    ring
  -- the link is nonempty: `∇²q ≠ 0` forces `q ≢ 0`
  have hpos : ∃ x, 0 < q x := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    obtain ⟨z⟩ := hne
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) z) :=
      inferInstanceAs (FiniteDimensional ℝ (𝔼 n))
    let Λ : TangentSpace (𝓡 n) z →ₗ[ℝ] (Fin k → ℝ) :=
      LinearMap.pi fun j => (g.inner z (gradientFun g (yinf j) z)).toLinearMap
    have hrk : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (TangentSpace (𝓡 n) z) := by
      rw [Module.finrank_fin_fun]
      change k < Module.finrank ℝ (𝔼 n)
      rw [finrank_euclideanSpace_fin]
      omega
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt hrk)
    have hwj : ∀ j, g.inner z (gradientFun g (yinf j) z) w = 0 := fun j =>
      congrFun (LinearMap.mem_ker (f := Λ).mp hw) j
    have h1 := hHq z w w
    simp only [hwj, mul_zero, Finset.sum_const_zero, sub_zero] at h1
    have hq00 : q = 0 := funext fun x => le_antisymm (hcon x) (hq0 x)
    have hzero : hessFun g (0 : N → ℝ) z = 0 := by
      simpa using congrFun (hessFun_smul g 0 (fun _ : N => (1 : ℝ))) z
    rw [hessTensorAt_apply, hq00, hzero] at h1
    have h3 := g.pos z w hw0
    simp only [LinearMap.zero_apply] at h1
    linarith
  -- the link is finite: each branch carries the same positive weighted volume
  let _ : MeasurableSpace N := borel N
  have _ : BorelSpace N := ⟨rfl⟩
  let F : N → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(c * (q x + ∑ j, yinf j x ^ 2))))
  have hFc : Continuous F :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
      (hqs.continuous.add (continuous_finsetSum _ fun j _ => (hys j).continuous.pow 2))).neg))
  let S : Set (ConeHalfModel k) := {z | 0 < z.1}
  have hSo : IsOpen S := isOpen_lt continuous_const continuous_fst
  let G : ConeHalfModel k → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-(c * (z.1 ^ 2 + ∑ j, z.2 j ^ 2))))
  have hGc : Continuous G :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
      ((continuous_fst.pow 2).add (continuous_finsetSum _ fun j _ =>
        (((EuclideanSpace.proj j : 𝔼 k →L[ℝ] ℝ).continuous.comp continuous_snd).pow 2)))).neg))
  have hbranch : ∀ b ∈ Lk, IsOpen (cone b '' S) ∧
      ∫⁻ x in cone b '' S, F x
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g =
        ∫⁻ z in S, G z := by
    intro b hb
    obtain ⟨ho, hint⟩ := hV n k hk N g (cone b) (hcs b hb)
      (fun z hz z' hz' h => (hinj b hb b hb z z' hz hz' h).2) (hiso b hb)
    refine ⟨ho, ?_⟩
    rw [hint F hFc]
    refine setLIntegral_congr_fun hSo.measurableSet fun z hz => ?_
    change ENNReal.ofReal (Real.exp (-(c * (q (cone b z) + ∑ j, yinf j (cone b z) ^ 2)))) = G z
    simp only [hqc b hb z hz, hyc b hb z]
    rfl
  have hIpos : (∫⁻ z in S, G z) ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff hGc.measurable, Filter.EventuallyEq, ae_iff] at h0
    have hGne : ∀ z, ¬ G z = 0 := fun z => by
      simp only [G, ENNReal.ofReal_eq_zero, not_le]
      exact Real.exp_pos _
    simp only [Pi.zero_apply, hGne, not_false_eq_true, Set.ofPred_true,
      Measure.restrict_apply_univ] at h0
    exact hSo.measure_ne_zero volume ⟨(1, 0), by change (0 : ℝ) < 1; exact one_pos⟩ h0
  have hLfin : Lk.Finite := by
    by_contra hinf
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt hIpos hvol
    obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf m
    have hdisj : Set.PairwiseDisjoint (↑t) (fun b => cone b '' S) := by
      intro b hb b' hb' hne'
      change Disjoint (cone b '' S) (cone b' '' S)
      refine Set.disjoint_left.2 ?_
      rintro x ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
      exact hne' (hinj b' (hts hb') b (hts hb) z' z hz' hz heq).1.symm
    have hle : ∑ b ∈ t, ∫⁻ x in cone b '' S, F x
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g ≤
        ∫⁻ x, F x ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g := by
      rw [← lintegral_biUnion_finset hdisj
        (fun b hb => (hbranch b (hts hb)).1.measurableSet) F]
      exact setLIntegral_le_lintegral _ _
    rw [Finset.sum_congr rfl fun b hb => (hbranch b (hts hb)).2, Finset.sum_const, htc,
      nsmul_eq_mul] at hle
    exact absurd hle (not_le.mpr hm)
  -- transport the link to a type in `Type`
  have _ : Finite Lk := hLfin.to_subtype
  let e := Finite.equivFin Lk
  obtain ⟨x0, hx0⟩ := hpos
  obtain ⟨b0, hb0, -⟩ := hsurj x0 hx0
  refine ⟨Fin (Nat.card Lk), inferInstance, ⟨e ⟨b0, hb0⟩⟩, fun i => cone (e.symm i).1,
    fun i => hcs _ (e.symm i).2, ?_, fun i => hiso _ (e.symm i).2,
    fun i z hz => hqc _ (e.symm i).2 z hz, fun i z _ j => hyc _ (e.symm i).2 z j, ?_⟩
  · rintro ⟨i, z⟩ ⟨-, hz⟩ ⟨i', z'⟩ ⟨-, hz'⟩ heq
    obtain ⟨h1, h2⟩ := hinj _ (e.symm i).2 _ (e.symm i').2 z z' hz hz' heq
    have hii : i = i' := e.symm.injective (Subtype.ext h1)
    rw [hii, h2]
  · intro x hx
    obtain ⟨b, hb, w, hw, hbw⟩ := hsurj x hx
    refine ⟨e ⟨b, hb⟩, w, hw, ?_⟩
    change cone (e.symm (e ⟨b, hb⟩)).1 w = x
    rw [Equiv.symm_apply_apply]
    exact hbw

/-- **The split radial cone structure over `FlowPreservesFieldStatement` and the three
children**, through `commutingFlowAction`. -/
theorem splitRadialConeStructure_of_flowPreserves {n : ℕ}
    (hF : RicciFlow.Analysis.Manifold.FlowPreservesFieldStatement.{u})
    (hB : GradientBracketVanishingStatement.{u}) (hP : GradientPairingDerivStatement.{u})
    (hV : ConeBranchVolumeStatement.{u}) :
    SplitRadialConeStructureStatement.{u} n :=
  splitRadialConeStructure_of_children
    (RicciFlow.Analysis.Manifold.CommutingFlowActionProof.commutingFlowAction hF) hB hP hV

end RicciFlow.Bamler.Structure
