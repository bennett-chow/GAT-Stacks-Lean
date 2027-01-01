/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PerelmanJetReplacementProof
import RicciFlow.Bamler.Structure.PerelmanBracketChartImmersionJetProof
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! # (n2a) proved: naturality of `Δ` under a local diffeomorphism, pointwise

Child (n2a) `LaplacianLocalPullAtStatement` of `perelmanJetLaplacian_of_children`
(`PerelmanBracketJetChildrenProof.lean`), generic Riemannian geometry.

`laplacianLocalPullAt`: near `x` the local diffeomorphism `Ψ` agrees with a partial
diffeomorphism `Φ`, which is an isometry from `Ψ^* g` to `g` near `x`. DifferentialGeometry's
`laplacian_eq_of_partialDiffeomorph_inner` (two models, `f` only `C²` at `Φ x`, no
σ-compactness) gives `Δ_{Ψ^* g}(f ∘ Φ)(x) = Δ_g f(Φ x)`, and `f ∘ Ψ = f ∘ Φ` near `x`.

`perelmanBracketJetNaturality`: (c1) `PerelmanBracketJetNaturalityStatement`, from J662's
`perelmanBracketJetNaturality_of_n2a`; then (c12) `PerelmanBracketChartC2TendstoStatement`
(`perelmanBracketChartC2Tendsto`, with (c0) and (c2) of
`PerelmanBracketChartImmersionJetProof.lean`) and (Sc-i-c) `Thm1569ChartSliceBracketStatement`
over (c3) alone (`thm1569ChartSliceBracket_of_c3`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
universe u uE

namespace RicciFlow.Bamler.Structure

/-- **(n2a) proved.** `Δ_{Ψ^* g}(f ∘ Ψ)(x) = Δ_g f(Ψ x)` for a local diffeomorphism `Ψ` and `f`
smooth at `Ψ x`. -/
theorem laplacianLocalPullAt.{u₁, u₂, v, w} : LaplacianLocalPullAtStatement.{u₁, u₂, v, w} := by
  intro V _ _ _ E _ _ _ X _ _ _ _ M _ _ _ _ g Ψ hΨ f x hf
  obtain ⟨Φ, hxΦ, hEq⟩ := hΨ x
  have hsrc : Φ.source ∈ 𝓝 x := Φ.open_source.mem_nhds hxΦ
  have hΨΦ : Ψ =ᶠ[𝓝 x] Φ := Filter.eventually_of_mem hsrc fun y hy => hEq hy
  have hΦx : Φ x = Ψ x := (hEq hxΦ).symm
  have hΦsm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Φ x := Φ.contMDiffOn_toFun.contMDiffAt hsrc
  have hfΦx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (Φ x) := by rw [hΦx]; exact hf
  have hfΦ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (f ∘ Φ) x := hfΦx.comp x hΦsm
  have hfΨ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (f ∘ Ψ) x :=
    hfΦ.congr_of_eventuallyEq (hΨΦ.fun_comp f)
  have hinnerΦ : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace 𝓘(ℝ, V) y,
      (localPullMetric g Ψ hΨ).inner y v w =
        g.inner (Φ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Φ y v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Φ y w) := by
    filter_upwards [hsrc] with y hyΦ
    intro v w
    have hev : Ψ =ᶠ[𝓝 y] Φ :=
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hyΦ) fun z hz => hEq hz
    rw [localPullMetric_inner, hev.mfderiv_eq, hEq hyΦ]
    rfl
  rw [laplacian_congr_of_eventuallyEq _ _ hfΨ hfΦ (hΨΦ.fun_comp f), ← hΦx]
  exact laplacian_eq_of_partialDiffeomorph_inner _ g Φ hxΦ hinnerΦ (hfΦx.of_le (by decide))

/-- **(c1) proved.** `PerelmanBracketJetNaturalityStatement`, from (n2a) and J662's
`perelmanBracketJetNaturality_of_n2a`. -/
theorem perelmanBracketJetNaturality.{v, w} : PerelmanBracketJetNaturalityStatement.{v, w} :=
  perelmanBracketJetNaturality_of_n2a laplacianLocalPullAt

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(c12) proved.** `PerelmanBracketChartC2TendstoStatement`, from (c0), (c1) and (c2). -/
theorem perelmanBracketChartC2Tendsto : PerelmanBracketChartC2TendstoStatement.{u} E :=
  perelmanBracketChartC2Tendsto_of_children perelmanBracketChartLocalImmersion
    perelmanBracketJetNaturality perelmanBracketJetNaturality perelmanBracketChartJetTendsto

/-- **(Sc-i-c) over (c3) alone.** `Thm1569ChartSliceBracketStatement` from (c12) proved and
(c3) `Thm1569ChartSlicePotentialC2Statement`. -/
theorem thm1569ChartSliceBracket_of_c3 (hP : Thm1569ChartSlicePotentialC2Statement.{u} E) :
    Thm1569ChartSliceBracketStatement.{u} E :=
  thm1569ChartSliceBracket_of_children perelmanBracketChartC2Tendsto hP

end RicciFlow.Bamler.Structure
