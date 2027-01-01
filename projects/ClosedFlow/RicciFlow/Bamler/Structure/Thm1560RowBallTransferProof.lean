/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560NashBallKidsProof

/-! # Row ball volumes pass to the limit on `ℛ`, over a sharp transfer child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864,
with `Lem_tdrrm` (a), (g), `Cl_rrm_RRstar_conv` (a), and Bamler II, Theorem 9.31 (journal
Theorem 9.21).

* child `Thm1560RowBallSharpTransferStatement`: under `ℛ ⊆ ℛ*`
  (`LimitRowRegularStarStatement`), for `q ∈ ℛ_t`, `t < 0`, row points `aₖ → q` within `C`
  with eventually `r_Rm(aₖ) > θ`, and `0 < ρ ≤ θ/4`, `ρ < ρ' ≤ θ/2`: for every `ε > 0`,
  eventually `|B_{g_{𝔱aₖ}}(aₖ, ρ)| ≤ (1 + ε) |B(q, ρ')|` in `ℛ_t`. This is the sharp
  (`limsup`) form of the transfer; the uniform `ParabolicStage` lemma only gives the factor
  `2^{-⌊H/4⌋}`.
* `thm1560RowBallVolumeLimitEventual_of_sharp` (**proved over the child and `ℛ ⊆ ℛ*`**):
  `Thm1560RowBallVolumeLimitEventualStatement`, with `ρ' = θ/2` and `ε = 1`.
* `thm1560RowBallVolumeLimit_of_sharp`: `Thm1560RowBallVolumeLimitStatement` over the same two
  inputs, through `thm1560RowBallVolumeLimit_of_eventual`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: sharp transfer of row ball volumes to `ℛ`** (Bamler III, l.4862–4864, with
`Lem_tdrrm` (a), (g), `Cl_rrm_RRstar_conv` (a) and Bamler II, Theorem 9.31). Assume `ℛ ⊆ ℛ*`
(`LimitRowRegularStarStatement`). For `q ∈ ℛ_t`, `t < 0`, row points `aₖ → q` within `C` with
eventually `r_Rm(aₖ) > θ` on the slab, `0 < ρ ≤ θ/4` and `ρ < ρ' ≤ θ/2`: for every `ε > 0`,
eventually `|B_{g_{𝔱aₖ}}(aₖ, ρ)|_{g_{𝔱aₖ}} ≤ (1 + ε) |B(q, ρ')|_{g_t}` in `ℛ_t`.

*Why true.* If `|B(q, ρ')| = ∞` there is nothing to prove. By `Lem_tdrrm` (a) the limit radius
at `q` is `≥ θ`, so (`Lem_tdrrm` (g)) the closed intrinsic ball `K = B̄(q, ρ'')`,
`ρ'' = (ρ + ρ')/2 < θ/2`, is a compact subset of `ℛ_t` with an unscathed space-time product
neighbourhood `U ⊆ ℛ` on which `|Rm| ≤ 4θ⁻²`. By `ℛ ⊆ ℛ*` and Theorem 9.31 there are
time-preserving diffeomorphisms `ψₖ` from `U` onto open sets of the rows with
`ψₖ^* gₖ → g` in `C^∞` on `U` (including the time derivative), and `aₖ = ψₖ(yₖ)` with
`yₖ → q` in `U` (Theorem 9.21 (c)), so `𝔱aₖ = 𝔱yₖ → t`. A minimizing `g_{𝔱aₖ}`-geodesic of the
row from `aₖ` of length `< ρ` pulls back under `ψₖ` (continuity argument: its pulled-back
length is `≤ (1 + o(1)) ρ < ρ''`, so it never reaches `∂U`), hence
`B(aₖ, ρ) ⊆ ψₖ(B_{g_{𝔱aₖ}}(yₖ, (1 + o(1)) ρ))`, and the latter ball lies in
`B_{g_t}(q, ρ'')` eventually by the uniform convergence `g_{𝔱yₖ} → g_t` on `K` and `yₖ → q`.
The volume distortion of `ψₖ` and of `g_{𝔱yₖ}` against `g_t` on `K` tends to `1`, so
`|B(aₖ, ρ)| ≤ (1 + o(1)) |B(q, ρ'')|_{g_t} ≤ (1 + o(1)) |B(q, ρ')|`. The chart volume
`sliceVolume` of the open ball `B(q, ρ')` is its Riemannian volume (inner regularity). The
proof uses no continuity of kernels in time. -/
def Thm1560RowBallSharpTransferStatement : Prop :=
  LimitRowRegularStarStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (t : ℝ), t < 0 → ∀ (θ : ℝ), 0 < θ →
      ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C q.val a →
      ∀ (ρ ρ' : ℝ), 0 < ρ → ρ ≤ θ / 4 → ρ < ρ' → ρ' ≤ θ / 2 →
        (∀ᶠ k in atTop,
          ENNReal.ofReal θ < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          sliceVolume (Z (φ k)).shiftMetric (a k).time
            (riemannianBallOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val ρ) ≤
          ENNReal.ofReal (1 + ε) * (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
            ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q ρ')

/-- **`Thm1560RowBallVolumeLimitEventualStatement` over `ℛ ⊆ ℛ*` and the sharp transfer.**
If `α ≤ 0` the floor is `0`. Otherwise take `ρ' = θ/2` and `ε = 1`: at a common large `k`,
`α ≤ |B(aₖ, ρ)| ≤ 2 |B(q, θ/2)|`. -/
theorem thm1560RowBallVolumeLimitEventual_of_sharp
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hsharp : Thm1560RowBallSharpTransferStatement.{u} E) :
    Thm1560RowBallVolumeLimitEventualStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ α hρ hρθ hev
  rcases le_or_gt α 0 with hα | hα
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  have hs := hsharp hstar Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ (θ / 2) hρ hρθ
    (by linarith) le_rfl (hev.mono fun _ hk => hk.1) 1 one_pos
  obtain ⟨k, hk, hk'⟩ := (hev.and hs).exists
  have h2 : ENNReal.ofReal α ≤ ENNReal.ofReal 2 *
      (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
        ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q (θ / 2)) := by
    have h11 : ENNReal.ofReal (1 + 1) = ENNReal.ofReal 2 := by norm_num
    rw [← h11]
    exact hk.2.trans hk'
  rw [ENNReal.ofReal_div_of_pos two_pos]
  exact ENNReal.div_le_of_le_mul (by rwa [mul_comm] at h2)

/-- **`Thm1560RowBallVolumeLimitStatement` over `ℛ ⊆ ℛ*` and the sharp transfer**, through its
eventual form (`thm1560RowBallVolumeLimit_of_eventual`). -/
theorem thm1560RowBallVolumeLimit_of_sharp (hstar : LimitRowRegularStarStatement.{u} E)
    (hsharp : Thm1560RowBallSharpTransferStatement.{u} E) :
    Thm1560RowBallVolumeLimitStatement.{u} E :=
  thm1560RowBallVolumeLimit_of_eventual (thm1560RowBallVolumeLimitEventual_of_sharp hstar hsharp)

end RicciFlow.Bamler.Structure
