/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusVolumeProof
import RicciFlow.Bamler.Structure.Thm1560SuperlevelVolumeProof

/-! # P-star slice volumes on `ℛ`, over Lemma 15.9(b) on the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_limit_HK_bound`(b) (l.4639–4648).

Both frozen children `Thm1560PStarCellSliceVolumeStatement` (Lemma 15.9(b) at scales `r ≤ 1`)
and `Thm1560PStarSliceVolumeFiniteStatement` (finiteness of `|P*(x₀; A, -m) ∩ ℛ_t|`) are proved
here from `ℛ ⊆ ℛ*` in its hypothesis form `LimitRowRegularStarStatement` and one child,
`Thm1560LimitPStarVolumeStatement`: Lemma 15.9(b) as printed, at every scale, on `ℛ`, under
`ℛ ⊆ ℛ*`.

* `thm1560PStarCellSliceVolume_of_children`: enlarge the base time to `-(Tm + 1)`
  (`parabolicNeighborhood_mono`); for `q ∈ P*(x₀; A, -Tm)` and `r ≤ 1`, `t_q - r² ≥ -Tm - 1`.
* `thm1560PStarSliceVolumeFinite_of_children`: with `ρ = max (max A m) 1`,
  `P*(x₀; A, -m, 0) ⊆ P*(x₀; ρ, -ρ², ρ²)`, and `x₀ ∈ P*(x₀; 1, -ρ²)` with `t(x₀) - ρ² = -ρ²`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: Bamler III Lemma 15.9(b) on the regular part, under `ℛ ⊆ ℛ*`**
(`Lem_limit_HK_bound`(b), l.4648). Assume `ℛ ⊆ ℛ*` in the form
`LimitRowRegularStarStatement`. For `x₀` at time `0` and `A, T ≥ 0` there is `C` such that for
every `x' ∈ P*(x₀; A, -T)` and `r > 0` with `t' - r² ≥ -T`, and every time `t`,
`|P*(x'; r) ∩ ℛ_t|_{g_t} ≤ C rⁿ`.

*Why true.* This is the printed lemma (with `C = C(Y₀, τ₀, A, T + 1)`: if `t' - r² ≥ -T` then
`t' - r² > -(T + 1)` and `P*(x₀; A, -T) ⊆ P*(x₀; A, -(T + 1))`), whose proof (l.4650–4656)
passes the P-star volume bound of Bamler I (Theorem 9.8) on the rows to the limit through the
smooth convergence on `ℛ*` (Bamler II, Theorem 9.31) and `Lem_conv_P_star`. The constant may here
depend on all the data, which is weaker than the source. The bound is stated on `ℛ`; the
hypothesis `ℛ ⊆ ℛ*` carries it from `ℛ*_t` and is not derived from `Cor_RRstar_RR`. -/
def Thm1560LimitPStarVolumeStatement : Prop :=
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
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ Cv : ℝ, 0 ≤ Cv ∧
          ∀ q ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase, ∀ r : ℝ≥0, 0 < r →
            ∀ (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times),
              (x₀.time : ℝ) - (Tm : ℝ) ≤ (q.time : ℝ) - (r ^ 2 : ℝ≥0) → ∀ t : ℝ,
              (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                (((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
                  R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) ≤
                ENNReal.ofReal (Cv * (r : ℝ) ^ (Module.finrank ℝ E))

/-- **`Thm1560PStarCellSliceVolumeStatement`** (Lemma 15.9(b) at scales `r ≤ 1`) over `ℛ ⊆ ℛ*`
and `Thm1560LimitPStarVolumeStatement`, applied with the base time `-(Tm + 1)`. -/
theorem thm1560PStarCellSliceVolume_of_children (hstar : LimitRowRegularStarStatement.{u} E)
    (hG : Thm1560LimitPStarVolumeStatement.{u} E) :
    Thm1560PStarCellSliceVolumeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat x₀ hx₀ A Tm hbase
  have hR : R.times = Iic 0 := hZ.2.1
  have hbase' : (x₀.time : ℝ) - ((Tm + 1 : ℝ≥0) : ℝ) ∈ R.times := by
    refine (Set.ext_iff.mp hR _).2 (mem_Iic.2 ?_)
    rw [hx₀]
    push_cast
    linarith [Tm.coe_nonneg]
  obtain ⟨Cv, hCv, hcl⟩ := hG hstar Y Z hlim φ R C hZ hI hIn hcompat x₀ hx₀ A (Tm + 1) hbase'
  refine ⟨Cv, hCv, fun q hq r hr hr1 hb t => ?_⟩
  have hq' := parabolicNeighborhood_mono R.flow x₀ le_rfl
    (show Tm ≤ Tm + 1 from le_add_of_nonneg_right zero_le_one) le_rfl hbase hbase' hq
  refine hcl q hq' r hr hb ?_ t
  obtain ⟨hy, -, -⟩ := hq
  have hy' : (x₀.time : ℝ) - (Tm : ℝ) ≤ q.time := hy
  have hr2 : (((r ^ 2 : ℝ≥0)) : ℝ) ≤ 1 := by
    rw [NNReal.coe_pow]
    exact pow_le_one₀ r.coe_nonneg hr1
  push_cast at hr2 ⊢
  linarith

/-- **`Thm1560PStarSliceVolumeFiniteStatement`** over `ℛ ⊆ ℛ*` and
`Thm1560LimitPStarVolumeStatement`: `P*(x₀; A, -m, 0) ⊆ P*(x₀; ρ, -ρ², ρ²)` for
`ρ = max (max A m) 1`, whose slice volume is at most `C ρⁿ < ∞`. -/
theorem thm1560PStarSliceVolumeFinite_of_children (hstar : LimitRowRegularStarStatement.{u} E)
    (hG : Thm1560LimitPStarVolumeStatement.{u} E) :
    Thm1560PStarSliceVolumeFiniteStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat x₀ hx₀ A m hb t _ _
  have hR : R.times = Iic 0 := hZ.2.1
  set ρ : ℝ≥0 := max (max A m) 1 with hρ
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hAρ : A ≤ ρ := (le_max_left A m).trans (le_max_left _ _)
  have hmρ : m ≤ ρ ^ 2 := by
    calc m ≤ ρ := (le_max_right A m).trans (le_max_left _ _)
      _ ≤ ρ ^ 2 := le_self_pow₀ hρ1 two_ne_zero
  have hbρ : (x₀.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ R.times := by
    refine (Set.ext_iff.mp hR _).2 (mem_Iic.2 ?_)
    rw [hx₀]
    linarith [(ρ ^ 2 : ℝ≥0).coe_nonneg]
  obtain ⟨Cv, -, hcl⟩ := hG hstar Y Z hlim φ R C hZ hI hIn hcompat x₀ hx₀ 1 (ρ ^ 2) hbρ
  have hself := mem_parabolicNeighborhood_self R.flow x₀ 1 (ρ ^ 2) 0 one_pos hbρ
  have hle := hcl x₀ hself ρ hρ0 hbρ le_rfl t
  have hsub := parabolicNeighborhood_mono R.flow x₀ hAρ hmρ (bot_le : (0 : ℝ≥0) ≤ ρ ^ 2) hb hbρ
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((RicciFlow.Geometry.RicciFlowSpacetime.sliceVolume_mono (preimage_mono hsub)).trans hle)

end RicciFlow.Bamler.Structure
