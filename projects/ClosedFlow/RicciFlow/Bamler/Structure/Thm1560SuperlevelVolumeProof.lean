/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusSuperlevelProof
import RicciFlow.Bamler.Structure.Thm1560RowNashFloorProof
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessPStarContainment

/-! # The volume inputs of `Lem_tdrrm` (h), over two named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4867.

`thm1560SlabRadiusSuperlevelVolume_of_children` proves
`Thm1560SlabRadiusSuperlevelVolumeStatement` with `U = P*(x₀; A + θ/2, -m) ∩ ℛ`:

* **containment (proved):** `B(q, θ/2) ⊆ P*(x₀; A + θ/2, -m)` for `q ∈ P*(x₀; A, -m)`
  (`regularPartSpacetime_sliceBall_subset_parabolicNeighborhood`);
* **the Nash floor (proved):** the row points converging to any `q ∈ ℛ ∩ P*(x₀; A, -m)` have
  `𝒩(τ) ≥ -Y'` for `τ ∈ (0, m + 1]`, with `Y'` uniform (`thm1560RowNashFloorPStar`,
  `Prop_NN_variation_bound`);
* **child `Thm1560NashFloorBallVolumeStatement`:** a uniform Nash floor along the converging
  rows and `r̃(q) > θ` give `|B(q, θ/2)| ≥ c(Y', T̄, θ)` (Bamler I `HKThmNLC` on the rows, passed
  to the limit);
* **child `Thm1560PStarSliceVolumeFiniteStatement`:** `|P*(x₀; A', -m) ∩ ℛ_t| < ∞`
  (`Lem_limit_HK_bound` (b)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child: finite slice volume of `P* ∩ ℛ_t`** (Bamler III, `Lem_limit_HK_bound` (b), as used
at l.4862–4867). For `x₀` at time `0`, `A, m ≥ 0` and `t ∈ [-m, 0)`, the regular points of the
time-`t` slice of `P*(x₀; A, -m)` have finite volume.

*Why true.* On `ℛ_t` the conjugate kernel of the singleton pole `x₀` is `dν_t = K dg_t`, and
`K(x₀; ·) ≥ c(Y, A, m) > 0` on `P*(x₀; A, -m) ∩ ℛ_t` (`Lem_limit_HK_bound` (b): the lower heat
kernel bound of Bamler I on the rows, passed to the limit); since `ν_t` is a probability
measure, the volume is at most `1/c`. (Equivalently: the P-star volume bound
`volume_parabolicNeighborhood_slice_le_of_ricciFlowOn` on the rows, with the buffer below
`-m`, passed to the limit on `ℛ = ℛ*`.) -/
def Thm1560PStarSliceVolumeFiniteStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A m : ℝ≥0)
        (hb : (x₀.time : ℝ) - (m : ℝ) ∈ R.times) (t : ℝ), (x₀.time : ℝ) - (m : ℝ) ≤ t →
          t < 0 →
          (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
            (((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
              R.flow.parabolicNeighborhood x₀ A m 0 hb) ≠ (∞ : ℝ≥0∞)

variable (E) in
/-- **Child: noncollapsing of half-radius balls under a uniform row Nash floor** (Bamler III,
l.4862–4864: `Prop_NN_variation_bound` and Bamler I `HKThmNLC`). For `t < 0`, `θ, T̄ > 0` and a
floor `Y'`, there is `c > 0` such that every `q ∈ ℛ_t` with `r̃(q) > θ`, along whose converging
row points `aₖ → q` eventually `𝒩_{aₖ}(τ) ≥ -Y'` for all `τ ∈ (0, T̄]`, has
`|B(q, θ/2)| ≥ c`.

*Why true.* Take `r' = min(θ/2, √T̄)/2`. A window family `xₖ → q` of `φ ∘ ψ` has eventually
`r_Rm(xₖ) > θ` (`Thm1560IsSlabWindowRadius`), and, interleaved with any `φ`-family converging
to `q`, it is a `φ`-family, so `𝒩_{xₖ}(r'²) ≥ -Y'`; with `|Rm| ≤ θ⁻²` on `B(xₖ, θ)`, Bamler I
Theorem 6.1 gives `|B(xₖ, r')| ≥ κ(n, Y') r'ⁿ`. The convergence is smooth on the unscathed
neighbourhood `P°(q; θ, …) ⊆ ℛ` (`Lem_tdrrm` (g), Theorem 9.24), so the floor passes to
`|B(q, 2r')| ≥ 2⁻ⁿ κ r'ⁿ` (as in `ParabolicStage.le_regularBallVolume_uniform_of_eventually_lower`),
and `B(q, 2r') ⊆ B(q, θ/2)`. The constant depends only on `n, Y', T̄, θ`. -/
def Thm1560NashFloorBallVolumeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (t : ℝ), t < 0 → ∀ (θ : ℝ), 0 < θ → ∀ (Y' Tb : ℝ), 0 < Tb →
        ∃ c : ℝ≥0∞, 0 < c ∧
          ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
            ENNReal.ofReal θ < Rad q.val →
            (∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
              LimitRowPointConverges C (q : R.flow.SpaceTime) a →
              ∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) Tb,
                -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ) →
            c ≤ (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q (θ / 2))

/-! ## The assembly -/

/-- **`Thm1560SlabRadiusSuperlevelVolumeStatement` over the two children** (Bamler III,
l.4862–4867). `U = P*(x₀; A + θ/2, -m) ∩ ℛ`; the floor `c` is the noncollapsing child at the
uniform Nash floor of `thm1560RowNashFloorPStar` on `(0, m + 1]`. -/
theorem thm1560SlabRadiusSuperlevelVolume_of_children
    (hF : Thm1560PStarSliceVolumeFiniteStatement.{u} E)
    (hV : Thm1560NashFloorBallVolumeStatement.{u} E) :
    Thm1560SlabRadiusSuperlevelVolumeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x₀ hx₀ A m θ hθ hb t ht ht0
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  obtain ⟨Y', hY'⟩ := thm1560RowNashFloorPStar Y Z hlim φ R C hZ x₀ hx₀ A m hb
  obtain ⟨c, hc, hcV⟩ := hV Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad t ht0 θ hθ' Y'
    ((m : ℝ) + 1) (by positivity)
  have hhalf : ((θ / 2 : ℝ≥0) : ℝ) = (θ : ℝ) / 2 := by push_cast; ring
  refine ⟨((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
      R.flow.parabolicNeighborhood x₀ (A + θ / 2) m 0 hb, c, hc,
    hF Y Z hlim φ R C hZ hI hIn hcompat x₀ hx₀ (A + θ / 2) m hb t ht ht0,
    fun q hq hRq hqP => ⟨hcV q hq hRq (fun a ha => hY' q hqP a ha), ?_⟩⟩
  have hsub := R.flow.regularPartSpacetime_sliceBall_subset_parabolicNeighborhood hI hIn hcompat
    x₀ q A m 0 (θ / 2) hb hqP
  rw [hhalf] at hsub
  exact hsub

end RicciFlow.Bamler.Structure
