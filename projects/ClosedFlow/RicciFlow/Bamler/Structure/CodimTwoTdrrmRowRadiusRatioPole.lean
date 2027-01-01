/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioExtension
import RicciFlow.Bamler.Structure.UnitOutwardScaleTests
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction

/-! # The pole data at a fixed scale, and the closure of RowRadiusRatio′

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5810–5829).

`CodimTwoTdrrmRatioPoleScaleStatementGen E n` (`CodimTwoTdrrmRowRadiusRatioExtension.lean`) is
proved here over one child, `CodimTwoTdrrmRatioPoleSelfsimilarScaleStatementGen` (almost
selfsimilarity at a fixed scale `r` and tolerance `δ'` on late rows). The splitting and
staticity parts are proved: for `r ≥ 1` by enlarging the unit radius
(`IsStrongSplittingMap.enlarge_unit_radius`, `IsAlmostStatic.enlarge_unit_radius_of_budget`),
for `r < 1` by restricting it (`IsStrongSplittingMap.restrict_radius`,
`IsAlmostStatic.restrict_radius`), with the budget `κ = δ' min(r², r⁻²)`.

`codimTwoTdrrmRowRadiusRatio'_of_leaves` assembles RowRadiusRatio′ over the five leaf children:
entropy floor, staticity, transport, radial mass (all at the slice time `-s`) and the pole
selfsimilarity at a fixed scale.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Unit staticity controls an outward radius `s ≥ 1`**, unnormalized form, under the budget
`δ s² ≤ η`. -/
theorem IsAlmostStatic.enlarge_unit_radius_of_budget
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T δ η s : ℝ} {p : M}
    (h : IsAlmostStatic S K T δ 1 p) (hη : η < 1)
    (hs : 1 ≤ s) (hbudget : δ * s ^ 2 ≤ η) :
    IsAlmostStatic S K T η s p := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hη0 : 0 < η := (mul_pos h.epsilon_pos (sq_pos_of_pos hs0)).trans_le hbudget
  obtain ⟨hδη, hstart, hsub⟩ := unit_outward_splitting_band_bounds (T := T)
    h.epsilon_pos hη0 hs hbudget
  refine ⟨hη0, hη, hs0, (Icc_subset_Icc hstart le_rfl).trans h.time_domain, ?_, ?_, ?_⟩
  · have hm : staticRicciEnergy S.base.metric K T η s p ≤
        ENNReal.ofReal (s ^ 2) * staticRicciEnergy S.base.metric K T δ 1 p := by
      simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul]
      exact mul_le_mul_right (lintegral_mono_set hsub) _
    refine hm.trans ((mul_le_mul_right h.ricci_energy _).trans ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg s)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm δ] using hbudget)
  · intro t ht
    exact (h.scalar_upper t (hsub ht)).trans hδη
  · intro t ht x
    have hh := h.scalar_lower t (hsub ht) x
    simp only [inv_one, one_pow, mul_one] at hh
    have hl : δ ≤ η * s⁻¹ ^ 2 := by
      have hb := (le_div_iff₀ (sq_pos_of_pos hs0)).mpr hbudget
      simpa only [div_eq_mul_inv, inv_pow] using hb
    have hneg : -η * s⁻¹ ^ 2 ≤ -δ := by
      simpa only [neg_mul] using neg_le_neg hl
    exact hneg.trans hh

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (almost selfsimilarity of the poles at a fixed scale `r`).** If the poles are
`(δᵢ, 1)`-selfsimilar with `δᵢ → 0` (and split and static as in the bad-row situation), then for
every fixed `r > 0` and `δ' ∈ (0, 1)` the poles are `(δ', r)`-selfsimilar on late rows.

Why true. On late rows the band `[T - δ'⁻¹ r², T - δ' r²]` lies in `[T - δᵢ⁻¹, T - δᵢ]` and the
time domain contains `[T - δ'⁻¹ r², T]`. The tensor error is scale invariant, so its integral
over the smaller band is `≤ δᵢ ≤ δ'`. The pointwise floor: `-δᵢ ≥ -δ' r⁻²`. The scalar error at
scale `r` is anchored at `𝒩(r²)` instead of `𝒩(1)`: for each `t` in the band it is at most
`δᵢ + |𝒩_{xᵢ,Tᵢ}(r²) - 𝒩_{xᵢ,Tᵢ}(1)|` (the conjugate kernel is a probability measure), and
`|𝒩(r²) - 𝒩(1)| ≤ 2 δᵢ (1 + Y / ε)` by `IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le`
(`Prop_NN_almost_constant_selfsimilar`), which tends to `0`. -/
def CodimTwoTdrrmRatioPoleSelfsimilarScaleStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ r : ℝ, 0 < r → ∀ δ' ∈ Ioo (0 : ℝ) 1, ∀ᶠ i in atTop,
      IsAlmostSelfsimilar (X i).S (X i).K (X i).T δ' r (X i).p

/-- **The pole data at a fixed scale, over the selfsimilarity child.** -/
theorem codimTwoTdrrmRatioPoleScale_of_selfsimilar {n : ℕ}
    (hself : CodimTwoTdrrmRatioPoleSelfsimilarScaleStatementGen.{u} E n) :
    CodimTwoTdrrmRatioPoleScaleStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss r hr δ' hδ'
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set κ : ℝ := δ' * min (r ^ 2) (r ^ 2)⁻¹ with hκ
  have hκ0 : 0 < κ := mul_pos hδ'.1 (lt_min hr2 (inv_pos.mpr hr2))
  have hκ1 : ∀ x, x ≤ κ → x * r ^ 2 ≤ δ' := by
    intro x hxκ
    calc x * r ^ 2 ≤ κ * r ^ 2 := mul_le_mul_of_nonneg_right hxκ hr2.le
      _ ≤ δ' * (r ^ 2)⁻¹ * r ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ'.1.le) hr2.le
      _ = δ' := by rw [mul_assoc, inv_mul_cancel₀ hr2.ne', mul_one]
  have hκ2 : ∀ x, x ≤ κ → x * 1 ^ 2 ≤ δ' * r ^ 2 := by
    intro x hxκ
    rw [one_pow, mul_one]
    exact hxκ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ'.1.le)
  filter_upwards [htol.eventually (gt_mem_nhds hκ0), hδ.eventually (gt_mem_nhds hκ0), hst,
    hself hdim Y X y δ htol hδ hsplitY hst hss r hr δ' hδ'] with i htoli hδi hsti hssi
  have htolpos : 0 < (X i).tolerance := (X i).tolerance_mem.1
  refine ⟨?_, ?_, hssi⟩
  · rcases le_or_gt 1 r with h1 | h1
    · exact (hsplitY i).enlarge_unit_radius htolpos hδ'.1 h1 (hκ1 _ htoli.le)
    · exact (hsplitY i).restrict_radius htolpos hr h1.le (hκ2 _ htoli.le)
  · rcases le_or_gt 1 r with h1 | h1
    · exact hsti.enlarge_unit_radius_of_budget hδ'.2 h1 (hκ1 _ hδi.le)
    · exact hsti.restrict_radius hr h1.le (hκ2 _ hδi.le) hδ'.2

/-! ## The closure of RowRadiusRatio′ over its leaf children -/

/-- **RowRadiusRatio′ over the five leaf children** (entropy floor, staticity, transport and
radial mass at the slice time `-s`, and the pole selfsimilarity at a fixed scale). -/
theorem codimTwoTdrrmRowRadiusRatio'_of_leaves {n : ℕ}
    (hent : CodimTwoTdrrmRatioEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRatioStaticStatementGen.{u} E n)
    (htr : CodimTwoTdrrmRatioTransportStatementGen.{u} E n)
    (hmass : CodimTwoTdrrmRatioRadialMassStatementGen.{u} E n)
    (hself : CodimTwoTdrrmRatioPoleSelfsimilarScaleStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_children hent hstatic
    (codimTwoTdrrmRatioExtension_of_children htr hmass
      (codimTwoTdrrmRatioPoleScale_of_selfsimilar hself))

end RicciFlow.Bamler.Structure
