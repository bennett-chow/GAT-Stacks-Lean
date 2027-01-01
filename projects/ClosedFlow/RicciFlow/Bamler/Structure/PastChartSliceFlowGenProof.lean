/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastSliceActionContinuityGenProof

/-! # (b-i-1-Gen): the chart slice fields have a jointly continuous local flow

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The frozen child (b-i-1-Gen) `PastChartSliceFlowStatementGen'`
(`PastSliceActionContinuityGenProof.lean:346`, job J110) is closed here by
`pastChartSliceFlowGen'_of_children` over two children:

* (F1) `ParametricLinearFieldFlowStatement`, generic (no metric-flow vocabulary): on a
  boundaryless smooth manifold modelled on `ℝᵈ`, a family of fields `X^τ_w = Σₐ wₐ Y^τ_a`,
  linear in `w ∈ ℝᵏ`, whose coordinate representations in the chart at `b₀` are jointly `C¹`
  in `(τ, x)` near `(τ₀, b₀)`, has a jointly continuous local flow `Φ` with `Φ(τ, 0, b) = b`
  and `s ↦ Φ(τ, s w, b)` an integral curve of `X^τ_w` on `{s | |s w| < ε}`.
* (F2) `PastChartSliceGradientChartC1StatementGen'`: the coordinate representations of the
  chart slice gradients `Y^τ_a = ∇^{g_τ}(y∞ₐ ∘ c_τ)` are jointly `C¹` in `(τ, x)` near an open
  time `τ₀ < -1/2`.

The slice field `pastChartSliceFieldGen … hτ w` is `Σₐ wₐ Y^τ_a`
(`pastChartSliceFieldGen_eq_sum`), with `Y` extended by `0` off the chart times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Manifold
open DifferentialGeometry.Geometry.Operator (gradientFun)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (F1): local flows of a linear family of jointly `C¹` fields** (generic ODE on a
manifold; Picard–Lindelöf with parameters). On a boundaryless smooth manifold `M` modelled on
`ℝᵈ`, let `Y^τ_a` (`τ ∈ ℝ`, `a : Fin k`) be fields whose coordinate representations
`(τ, x) ↦ D(χ ∘ χ_p⁻¹) (Y^τ_a(p))`, `p = χ⁻¹(x)`, in the chart `χ = extChartAt b₀` are `C¹` at
`(τ₀, χ b₀)`. Then for an open `J₀ ∋ τ₀` there are `ε > 0`, open `U ∋ b₀`, open `J ∋ τ₀` inside
`J₀`, and `Φ` jointly continuous on `J × B(0, ε) × U`, with `Φ(τ, 0, b) = b` and
`s ↦ Φ(τ, s w, b)` an integral curve of `X^τ_w = Σₐ wₐ Y^τ_a` on `{s | |s w| < ε}`.

*Why true.* Augment the state by the parameters: `z = (τ, w, x)` with
`ż = (0, 0, Σₐ wₐ Yc_a(τ, x))`, a `C¹` field at `(τ₀, 0, χ b₀)`, hence Lipschitz on a closed
ball, and of size `O(|w|)`. By
Picard–Lindelöf with Lipschitz dependence on the initial point
(`IsPicardLindelof`, `exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith`) the
solutions `α_z(t)`, `|t| ≤ T`, exist inside the chart target and depend continuously on `z`.
Put `Φ(τ, w, b) = χ⁻¹(α_{(τ, w / T, χ b)}(T))`. By linearity in `w` and uniqueness (Gronwall),
`α_{(τ, s w/T, x)}(T) = α_{(τ, s₀ w/T, x)}(T s/s₀)` for `s` near `s₀ ≠ 0`, so `s ↦ Φ(τ, s w, b)`
is differentiable with chart derivative `Σₐ wₐ Yc_a`; transport to the manifold derivative by
`tangentCoordChange`, as in `exists_isMIntegralCurveAt_of_contMDiffAt`. At `w = 0` the solution
is constant. *Check.* `k = 0`: `B(0, ε) = {0}`, `Φ(τ, w, b) = b`, the field is `0`. `d = 0`: the
tangent spaces are `0` and every curve into a point is integral. -/
def ParametricLinearFieldFlowStatement : Prop :=
  ∀ (d k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (Y : ℝ → Fin k → (p : M) → TangentSpace (𝓡 d) p) (J₀ : Set ℝ) (τ₀ : ℝ) (b₀ : M),
    IsOpen J₀ → τ₀ ∈ J₀ →
    (∀ a, ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      tangentCoordChange (𝓡 d) ((extChartAt (𝓡 d) b₀).symm q.2) b₀
        ((extChartAt (𝓡 d) b₀).symm q.2) (Y q.1 a ((extChartAt (𝓡 d) b₀).symm q.2)))
      (τ₀, extChartAt (𝓡 d) b₀ b₀)) →
    ∃ (ε : ℝ) (U : Set M) (J : Set ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin k) → M → M),
      0 < ε ∧ IsOpen U ∧ b₀ ∈ U ∧ IsOpen J ∧ τ₀ ∈ J ∧ J ⊆ J₀ ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin k) × M => Φ p.1 p.2.1 p.2.2)
        (J ×ˢ ball 0 ε ×ˢ U) ∧
      ∀ τ ∈ J, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε, ∀ b ∈ U, Φ τ 0 b = b ∧
        IsMIntegralCurveOn (fun s : ℝ => Φ τ (s • w) b) (fun p => ∑ a, w a • Y τ a p)
          {s : ℝ | s • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε}

section Vocabulary

variable {I : Set ℝ}

/-- **The chart slice gradient `∇^{g_τ}(y∞ₐ ∘ c_τ)`**, extended by `0` off the chart times. -/
def pastChartSliceGradGen (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ)
    (c : F.RegularChart) (τ : ℝ) (a : Fin k) (p : c.Carrier) : TangentSpace (𝓡 c.dim) p :=
  open scoped Classical in
  if hτ : τ ∈ c.times then
    gradientFun (c.metric τ) (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ⟩))) p
  else 0

/-- The chart slice field is the `w`-combination of the chart slice gradients. -/
theorem pastChartSliceFieldGen_eq_sum (F : MetricFlow.{u} I) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ) (c : F.RegularChart) {τ : ℝ} (hτ : τ ∈ c.times)
    (w : EuclideanSpace ℝ (Fin k)) :
    pastChartSliceFieldGen F yinf c hτ w =
      fun p => ∑ a, w a • pastChartSliceGradGen F yinf c τ a p := by
  funext p
  simp only [pastChartSliceFieldGen, pastChartSliceGradGen, dite_eq_left hτ]

end Vocabulary

/-- **Child (F2): the chart slice gradients are jointly `C¹` in coordinates** (Bamler III
Theorem 15.50, line 5343; line 7131). With the binders of (b-i-1-Gen): in a regular chart `c`,
near an open time `τ₀ < -1/2` and `b₀`, the coordinate representation in the chart at `b₀` of
`(τ, p) ↦ ∇^{g_τ}(y∞ₐ ∘ c_τ)(p)` is `C¹` at `(τ₀, b₀)`.

*Why true.* `τ₀` is interior to the chart times (`R.times = Iic 0`, `τ₀ < 0`). By the
`HasDerivAt … 0` clause of `PastChartIdentitiesGen'` at every time of the open interval
`interior c.times ∩ (-∞, -1/2) ∋ τ₀`, `y∞ₐ ∘ c_τ = y∞ₐ ∘ c_{τ₀} =: f` there, and `f` is smooth
(third clause). By `locallySmooth` of `c.isRicciFlowOn` on a slab `[τ₀ - δ, τ₀ + δ]` of interior
times, the Gram matrix `G(τ, x)` of `g_τ` in the chart is jointly smooth near `(τ₀, χ b₀)` and
invertible; the coordinate gradient is `G⁻¹ ∂f`, jointly smooth (`gradientFun` is the Riesz
representative, `inner_gradientFun`). *Check.* `k = 0`: vacuous (`a : Fin 0`). -/
def PastChartSliceGradientChartC1StatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf →
    ∀ (c : R.flow.RegularChart) (τ₀ : ℝ), τ₀ ∈ c.openTimes → τ₀ < -1 / 2 →
    ∀ (b₀ : c.Carrier) (a : Fin k), ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      tangentCoordChange (𝓡 c.dim) ((extChartAt (𝓡 c.dim) b₀).symm q.2) b₀
        ((extChartAt (𝓡 c.dim) b₀).symm q.2)
        (pastChartSliceGradGen R.flow yinf c q.1 a ((extChartAt (𝓡 c.dim) b₀).symm q.2)))
      (τ₀, extChartAt (𝓡 c.dim) b₀ b₀)

/-- **(b-i-1-Gen) over (F1) and (F2)**: apply the generic parametric flow to the chart slice
gradients on the open times `interior c.times ∩ (-∞, -1/2)`. -/
theorem pastChartSliceFlowGen'_of_children (hF : ParametricLinearFieldFlowStatement.{u})
    (hR : PastChartSliceGradientChartC1StatementGen'.{u}) :
    PastChartSliceFlowStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids c τ₀ hτ₀ hlt b₀
  set J₀ : Set ℝ := interior c.times ∩ Iio (-1 / 2) with hJ₀def
  have hJ₀ : IsOpen J₀ := isOpen_interior.inter isOpen_Iio
  have hnhds : 𝓝[R.times] τ₀ = 𝓝 τ₀ := by
    rw [htimes]
    exact nhdsWithin_eq_nhds.2 (Iic_mem_nhds (by linarith))
  have hτJ₀ : τ₀ ∈ J₀ := by
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, hlt⟩
    rw [← hnhds]
    exact hτ₀.2
  have hJ₀sub : J₀ ⊆ c.openTimes ∩ Iio (-1 / 2) := by
    rintro t ⟨ht, htl⟩
    exact ⟨⟨interior_subset ht, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 ht)⟩, htl⟩
  obtain ⟨ε, U, J, Φ, hε, hU, hb₀, hJ, hτJ, hJsub, hΦc, hΦ⟩ :=
    hF c.dim k c.Carrier (pastChartSliceGradGen R.flow yinf c) J₀ τ₀ b₀ hJ₀ hτJ₀
      (hR k R hconc htimes yinf hids c τ₀ hτ₀ hlt b₀)
  refine ⟨ε, U, J, Φ, hε, hU, hb₀, hJ, hτJ, hJsub.trans hJ₀sub, hΦc, ?_⟩
  intro τ hτ hτJ' w hw b hb
  obtain ⟨h0, hcurve⟩ := hΦ τ hτJ' w hw b hb
  refine ⟨h0, ?_⟩
  rw [pastChartSliceFieldGen_eq_sum R.flow yinf c hτ w]
  exact hcurve

/-- **(S3′-b-Gen) over (F1), (F2) and (b-i-2-Gen)**. -/
theorem pastSliceActionContinuityGen'_of_flowChildren
    (hF : ParametricLinearFieldFlowStatement.{u})
    (hR : PastChartSliceGradientChartC1StatementGen'.{u})
    (hI : PastSliceActionChartCurveStatementGen'.{u}) :
    PastSliceActionContinuityStatementGen'.{u} :=
  pastSliceActionContinuityGen'_of_children (pastChartSliceFlowGen'_of_children hF hR) hI

/-- **(S3′-b) at `n = 4` over (F1), (F2) and (b-i-2-Gen)**. -/
theorem pastSliceActionContinuity'_of_flowChildren
    (hF : ParametricLinearFieldFlowStatement.{u})
    (hR : PastChartSliceGradientChartC1StatementGen'.{u})
    (hI : PastSliceActionChartCurveStatementGen'.{u}) :
    PastSliceActionContinuityStatement'.{u} :=
  pastSliceActionContinuity'_of_genChildren (pastChartSliceFlowGen'_of_children hF hR) hI

end RicciFlow.Bamler.Structure
