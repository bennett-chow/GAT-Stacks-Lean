/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic

/-!
# Maps between Ricci flow spacetimes

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1:
journal Definition 9.7 (time-preserving maps), Definition 9.8 (time slices of a map) and
Definition 9.9 (`∂_𝔱`-preserving maps), for maps `φ : U → 𝓜'` from a subset `U` of a Ricci flow
spacetime `𝓜` over `I` to a Ricci flow spacetime `𝓜'` over `I'` (`RicciFlowSpacetime`).

A map defined on `U` is a function `φ : 𝓜 → 𝓜'` whose values off `U` are irrelevant.

## Smoothness and `∂_𝔱`-preservation

- `SpacetimeChart.HasContMDiffRepAt ψ ψ' n φ p`: near the chart point `p` of `ψ`, `φ ∘ ψ = ψ' ∘ F`
  for a map `F : M_ψ × ℝ → M_ψ' × ℝ` that is `C^n` within `M_ψ × I'_ψ` at `p`. Product charts are
  `C^∞`-compatible, so this should not depend on the charts; that independence is not
  formalized. `IsContMDiffOn 𝓢 𝓢' n φ U`: `U` is open and `φ` has such a representative at every
  chart point over `U`, read in the charts of the two atlases.
- `IsDtPreservingOn 𝓢 𝓢' φ U` (Definition 9.9): `φ` is `C¹` on the open set `U` (the paper's
  "differentiable map defined on a sufficiently regular domain") and `φ_* ∂_𝔱 = ∂'_𝔱`, encoded
  in integrated form: `φ` maps every integral curve of `∂_𝔱` in `U` over an interval to an
  integral curve of `∂'_𝔱`, shifted in time by a constant. For a `C¹` map on an open set the two
  are equivalent (argued here, not formalized): by the chain rule `φ ∘ γ` is an integral curve of
  `φ_* ∂_𝔱`, and conversely differentiating along the integral curve through each point of `U`
  (which exists for a short time since `U` is open) gives `dφ(∂_𝔱) = ∂'_𝔱`. Integral curves of
  `∂_𝔱` are the curves `IsWorldlineOn` (locally `s ↦ ψ(y, s)` in a chart).
- For a time-preserving map the shift is `0` (`IsDtPreservingOn.isWorldlineOn_comp`), and such a
  map commutes with survival: `φ(x(t')) = φ(x)(t')` (`IsDtPreservingOn.survivesTo_comp`).
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry

universe u v

variable {I I' : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓜' : Type v} [TopologicalSpace 𝓜']

namespace SpacetimeChart

variable {τ : 𝓜 → ℝ} {τ' : 𝓜' → ℝ}

/-- **A `C^n` local representative** of `φ : 𝓜 → 𝓜'` at the chart point `p` of `ψ`, in the chart
`ψ'`: a map `F : M_ψ × ℝ → M_ψ' × ℝ`, `C^n` within `M_ψ × I'_ψ` at `p`, with `φ(ψ(q)) = ψ'(F(q))`
for `q` near `p` in `M_ψ × I'_ψ`. Independence of the charts is not formalized. -/
def HasContMDiffRepAt (ψ : SpacetimeChart I 𝓜 τ) (ψ' : SpacetimeChart I' 𝓜' τ')
    (n : WithTop ℕ∞) (φ : 𝓜 → 𝓜') (p : ψ.Carrier × ψ.times) : Prop :=
  ∃ F : ψ.Carrier × ℝ → ψ'.Carrier × ℝ,
    ContMDiffWithinAt ((𝓡 ψ.dim).prod 𝓘(ℝ, ℝ)) ((𝓡 ψ'.dim).prod 𝓘(ℝ, ℝ)) n F
      (univ ×ˢ ψ.times) (p.1, (p.2 : ℝ)) ∧
    ∀ᶠ q in 𝓝[univ ×ˢ ψ.times] (p.1, (p.2 : ℝ)), ∃ (hq : q.2 ∈ ψ.times)
      (hF : (F q).2 ∈ ψ'.times), φ (ψ (q.1, ⟨q.2, hq⟩)) = ψ' ((F q).1, ⟨(F q).2, hF⟩)

end SpacetimeChart

namespace RicciFlowSpacetime

variable (𝓢 : RicciFlowSpacetime I 𝓜) (𝓢' : RicciFlowSpacetime I' 𝓜')

/-- **Journal Definition 9.7: time-preserving maps.** `φ : U → 𝓜'` is time-preserving if
`𝔱'(φ(x)) = 𝔱(x)` for all `x ∈ U`. -/
def IsTimePreserving (φ : 𝓜 → 𝓜') (U : Set 𝓜) : Prop :=
  ∀ x ∈ U, 𝓢'.time (φ x) = 𝓢.time x

/-- **Journal Definition 9.8: the time-`t` slice of a time-preserving map**
`φ_t := φ|_{U_t} : U_t → 𝓜'_t`. -/
def timeSlice {φ : 𝓜 → 𝓜'} {U : Set 𝓜} (h : 𝓢.IsTimePreserving 𝓢' φ U) (t : ℝ) :
    ↥(U ∩ 𝓢.slice t) → ↥(𝓢'.slice t) :=
  fun x => ⟨φ x, (h x x.2.1).trans x.2.2⟩

@[simp] theorem coe_timeSlice {φ : 𝓜 → 𝓜'} {U : Set 𝓜} (h : 𝓢.IsTimePreserving 𝓢' φ U)
    (t : ℝ) (x : ↥(U ∩ 𝓢.slice t)) : (𝓢.timeSlice 𝓢' h t x : 𝓜') = φ x :=
  rfl

/-- **`φ` is `C^n` on the open set `U`**, read in product charts: at every chart point over `U`
it has a `C^n` local representative in some chart of `𝓜'`. The notion is read in the given
atlases; its independence of compatible charts is not formalized. -/
def IsContMDiffOn (n : WithTop ℕ∞) (φ : 𝓜 → 𝓜') (U : Set 𝓜) : Prop :=
  IsOpen U ∧ ∀ ψ ∈ 𝓢.atlas, ∀ p, ψ p ∈ U → ∃ ψ' ∈ 𝓢'.atlas, ψ.HasContMDiffRepAt ψ' n φ p

/-- **Journal Definition 9.9: `∂_𝔱`-preserving maps.** `φ` is `C¹` on the open set `U` and
`φ_* ∂_𝔱 = ∂'_𝔱`, in integrated form: every integral curve `γ` of `∂_𝔱` in `U` over an interval
`T` is mapped to an integral curve `r ↦ φ(γ(r - c))` of `∂'_𝔱` over `T + c` for some constant
`c`. -/
def IsDtPreservingOn (φ : 𝓜 → 𝓜') (U : Set 𝓜) : Prop :=
  𝓢.IsContMDiffOn 𝓢' 1 φ U ∧
    ∀ (γ : ℝ → 𝓜) (T : Set ℝ), T.OrdConnected → 𝓢.IsWorldlineOn γ T → MapsTo γ T U →
      ∃ c : ℝ, 𝓢'.IsWorldlineOn (fun r => φ (γ (r - c))) ((· + c) '' T)

variable {𝓢 𝓢'}

/-- A time-preserving, `∂_𝔱`-preserving map sends integral curves of `∂_𝔱` in `U` to integral
curves of `∂'_𝔱`, without time shift. -/
theorem IsDtPreservingOn.isWorldlineOn_comp {φ : 𝓜 → 𝓜'} {U : Set 𝓜}
    (hφ : 𝓢.IsDtPreservingOn 𝓢' φ U) (htime : 𝓢.IsTimePreserving 𝓢' φ U) {γ : ℝ → 𝓜}
    {T : Set ℝ} (hT : T.OrdConnected) (hγ : 𝓢.IsWorldlineOn γ T) (hγU : MapsTo γ T U) :
    𝓢'.IsWorldlineOn (φ ∘ γ) T := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · intro s hs
    exact absurd hs (notMem_empty s)
  obtain ⟨c, hc⟩ := hφ.2 γ T hT hγ hγU
  have hsc : s + c ∈ (· + c) '' T := ⟨s, hs, rfl⟩
  have h1 := hc.time_eq hsc
  simp only [add_sub_cancel_right] at h1
  rw [htime _ (hγU hs), hγ.time_eq hs] at h1
  have hc0 : c = 0 := by linarith
  subst hc0
  simpa [Function.comp_def] using hc

/-- **Time-preserving, `∂_𝔱`-preserving maps commute with survival**: if `x` survives until `t'`
along an integral curve in `U`, then `φ(x)` survives until `t'` with `φ(x)(t') = φ(x(t'))`. -/
theorem IsDtPreservingOn.survivesTo_comp {φ : 𝓜 → 𝓜'} {U : Set 𝓜}
    (hφ : 𝓢.IsDtPreservingOn 𝓢' φ U) (htime : 𝓢.IsTimePreserving 𝓢' φ U) {γ : ℝ → 𝓜}
    {x : 𝓜} {t' : ℝ} (hγ : 𝓢.IsWorldlineOn γ (uIcc (𝓢.time x) t'))
    (hγU : MapsTo γ (uIcc (𝓢.time x) t') U) (hx : γ (𝓢.time x) = x) :
    𝓢.SurvivesTo x t' (γ t') ∧ 𝓢'.SurvivesTo (φ x) t' (φ (γ t')) := by
  refine ⟨⟨γ, hγ, hx, rfl⟩, φ ∘ γ, ?_, ?_, rfl⟩
  · have hxU : x ∈ U := hx ▸ hγU left_mem_uIcc
    rw [htime x hxU]
    exact hφ.isWorldlineOn_comp htime ordConnected_uIcc hγ hγU
  · have hxU : x ∈ U := hx ▸ hγU left_mem_uIcc
    simp only [Function.comp_apply, htime x hxU, hx]

section Identity

variable (𝓢)

/-- The identity map is time-preserving. -/
theorem isTimePreserving_id (U : Set 𝓜) : 𝓢.IsTimePreserving 𝓢 id U :=
  fun _ _ => rfl

/-- The identity map is `C^n` on every open set. -/
theorem isContMDiffOn_id {U : Set 𝓜} (hU : IsOpen U) (n : WithTop ℕ∞) :
    𝓢.IsContMDiffOn 𝓢 n id U := by
  refine ⟨hU, fun ψ hψ p _ => ⟨ψ, hψ, id, contMDiffWithinAt_id, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact ⟨hq.2, hq.2, rfl⟩

/-- The identity map is `∂_𝔱`-preserving on every open set. -/
theorem isDtPreservingOn_id {U : Set 𝓜} (hU : IsOpen U) : 𝓢.IsDtPreservingOn 𝓢 id U :=
  ⟨𝓢.isContMDiffOn_id hU 1, fun γ T _ hγ _ => ⟨0, by simpa using hγ⟩⟩

end Identity

end RicciFlowSpacetime

end RicciFlow.Geometry

end
