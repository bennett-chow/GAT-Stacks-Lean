/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceContinuityChildren
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSplittingActionProof

/-! # Time independence of the chart gradients of `y∞`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50, `eq_y_infty_identities`
(lines 5336–5338) and the spacetime clause (line 5343): `[∂_𝔱, ∇y∞_l] = 0`.

* `pastChartSliceFunction_eq`: on a regular chart, `y∞ ∘ c_τ` is the same function of the
  carrier at all open times `τ < -1/2` (from `pastChartTimeConst'`).
* `pastChartGradientTimeIndependent'_of_child`: `PastChartGradientTimeIndependentStatement'`,
  the chart gradient `∇^{g_τ}(y∞ₗ ∘ c_τ)` does not depend on the open time `τ < -1/2`, over
  the generic geometric child `RicciFlowParallelGradientConstStatement`.

## The child `RicciFlowParallelGradientConstStatement` (open; checked by hand)

For a smooth Ricci flow `g` on an open interval `J` and a smooth `f` with `∇²_{g_σ} f = 0` for
all `σ ∈ J`, the gradient `∇^{g_σ} f(p)` does not depend on `σ`. True: `∇f` is `g_σ`-parallel,
so `R_σ(X, Y)∇f = 0` and `Ric_σ(∇^{g_σ} f, ·) = 0` (Ricci identity for the one-form `df`). At a
fixed `p`, `ℓ(σ) = g_σ(W₀, ·)` with `W₀ = ∇^{g_{σ₀}} f(p)` satisfies
`ℓ' = -2 Ric_σ(W₀, ·) = -2 Ric_σ(W₀ - ∇^{g_σ} f, ·) = -2 Ric_σ(♯_σ(ℓ - df_p), ·)`, a linear ODE
for `ℓ - df_p` with continuous coefficients (`IsRicciFlowOn.hasDerivAt` for `∂_σ g`) and value
`0` at `σ₀`; so `ℓ ≡ df_p` (Gronwall), i.e. `∇^{g_σ} f(p) = W₀`. Library support found: the
pointwise metric derivative (`IsRicciFlowOn.hasDerivAt`), `gradientPairing_time`, the one-form
Ricci identity (`DifferentialGeometry.Geometry.Connection.RicciIdentity.OneForm`); not found:
`∇²f = 0 → Ric(∇f, ·) = 0` as a lemma.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child: parallel gradients are constant along a Ricci flow** (`[∂_t, ∇f] = 0` when
`∇²f = 0`; Theorem 15.50, line 5343). For a smooth Ricci flow `g` on an open interval `J` of a
boundaryless `n`-manifold and a smooth `f` with vanishing `g_σ`-Hessian for every `σ ∈ J`, the
gradient `∇^{g_σ} f` does not depend on `σ ∈ J`. See the module docstring for the route. -/
def RicciFlowParallelGradientConstStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (J : Set ℝ),
    IsOpen J → J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J →
    ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
    (∀ σ ∈ J, ∀ p, hessTensorAt (g σ) f p = 0) →
    ∀ σ ∈ J, ∀ σ' ∈ J, ∀ p, gradientFun (g σ) f p = gradientFun (g σ') f p

/-- **The chart gradients of `y∞` are time independent** at open chart times `< -1/2`. -/
def PastChartGradientTimeIndependentStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ, PastChartIdentities' R.flow yinf →
    ∀ (c : R.flow.RegularChart) (τ τ' : ℝ) (hτ : τ ∈ c.openTimes) (hτ' : τ' ∈ c.openTimes),
      τ < -1 / 2 → τ' < -1 / 2 → ∀ (l : Fin 2) (p : c.Carrier),
        gradientFun (c.metric τ) (fun q => yinf l (c.toSpaceTime (q, ⟨τ, hτ.1⟩))) p =
          gradientFun (c.metric τ') (fun q => yinf l (c.toSpaceTime (q, ⟨τ', hτ'.1⟩))) p

/-- `y∞ ∘ c_τ` is the same function of the carrier at all open chart times `< -1/2`. -/
theorem pastChartSliceFunction_eq {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (htimes : R.times = Iic 0) {yinf : Fin 2 → R.flow.SpaceTime → ℝ}
    (hids : PastChartIdentities' R.flow yinf) (c : R.flow.RegularChart) {τ τ' : ℝ}
    (hτ : τ ∈ c.openTimes) (hτ' : τ' ∈ c.openTimes) (hτl : τ < -1 / 2) (hτ'l : τ' < -1 / 2)
    (l : Fin 2) :
    (fun q => yinf l (c.toSpaceTime (q, ⟨τ, hτ.1⟩))) =
      fun q => yinf l (c.toSpaceTime (q, ⟨τ', hτ'.1⟩)) :=
  funext fun q => pastChartTimeConst' R htimes yinf hids c q ⟨τ, hτ.1⟩ ⟨τ', hτ'.1⟩ hτ hτ' hτl
    hτ'l l

/-- The open chart times `< -1/2` form an open set of `ℝ`. -/
theorem isOpen_openTimes_inter_Iio {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (htimes : R.times = Iic 0) (c : R.flow.RegularChart) :
    IsOpen (c.openTimes ∩ Iio (-1 / 2)) := by
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  have h₁ : c.openTimes ∈ 𝓝[R.times] t := c.openTimes_mem_nhdsWithin t ht.1
  obtain ⟨u, hu, htu, hsub⟩ := mem_nhdsWithin.1 h₁
  have hsub' : u ∩ Iic 0 ⊆ c.openTimes := fun x hx => hsub ⟨hx.1, by rw [htimes]; exact hx.2⟩
  have ht0 : t < 0 := by linarith [mem_Iio.1 ht.2]
  exact inter_mem (mem_of_superset (inter_mem (hu.mem_nhds htu) (Iic_mem_nhds ht0)) hsub')
    (Iio_mem_nhds (mem_Iio.1 ht.2))

/-- **The chart gradients of `y∞` are time independent** over the geometric child. -/
theorem pastChartGradientTimeIndependent'_of_child
    (hG : RicciFlowParallelGradientConstStatement.{u}) :
    PastChartGradientTimeIndependentStatement'.{u} := by
  intro R htimes yinf hids c τ τ' hτ hτ' hτl hτ'l l p
  set J := c.openTimes ∩ Iio (-1 / 2)
  have hJo : IsOpen J := isOpen_openTimes_inter_Iio htimes c
  have hJ : J.OrdConnected := c.ordConnected_openTimes.inter ordConnected_Iio
  have hRF : RicciFlow.Geometry.IsRicciFlowOn c.metric J :=
    c.isRicciFlowOn.mono fun _ h => h.1.1
  set f := fun q => yinf l (c.toSpaceTime (q, ⟨τ, hτ.1⟩))
  have hf : ∀ σ (hσ : σ ∈ J), (fun q => yinf l (c.toSpaceTime (q, ⟨σ, hσ.1.1⟩))) = f :=
    fun σ hσ => pastChartSliceFunction_eq htimes hids c hσ.1 hτ hσ.2 hτl l
  have hsm : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ f := hids.2.2 c τ hτ.1 hτl l
  have hhess : ∀ σ ∈ J, ∀ q, hessTensorAt (c.metric σ) f q = 0 := by
    intro σ hσ q
    rw [← hf σ hσ]
    exact (hids.1 c σ hσ.1.1 hσ.2).2 l q
  have h := hG c.dim c.Carrier c.metric J hJo hJ hRF f hsm hhess τ ⟨hτ, hτl⟩ τ' ⟨hτ', hτ'l⟩ p
  rw [hf τ' ⟨hτ', hτ'l⟩]
  exact h

end RicciFlow.Bamler.Structure
