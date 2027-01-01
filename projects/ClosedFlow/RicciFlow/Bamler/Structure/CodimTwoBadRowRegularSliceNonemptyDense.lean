/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular
import RicciFlow.Bamler.Structure.CodimTwoStaticChartChildrenProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergence
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # `ℛ_{-a} ≠ ∅` from dense regular times and worldline completeness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_SS_dimension_bound_limit`(b) at
`Δ = 1` for almost every time (l.4996, l.5017), and the worldline sentence of the proof of
`Thm_limit_from_almost_cone` (l.5826–5829).

The nonemptiness clause of the regular slice, `Nonempty (SliceManifold R.flow (-a) n)`, is
obtained here without the fixed-time nullity `ν^∞_{-a}(𝒮_{-a}) < 1`
(`CodimTwoBadRowSingularSliceNotFullStatement`) and without the compact capture child:

1. `thm1560RegularTimesDense` (proved, `Δ = 1`): some `x ∈ ℛ` has time in `(-2, -1)`;
2. `CodimTwoRegularWorldlineCompleteStatementGen` (a binder): `x` survives until `-a` in the
   Ricci flow spacetime `ℛ`, so `x(-a) ∈ ℛ_{-a}`;
3. `ℛ ⊆ ℛ*` on the window `(-a - 1, 0)` (`limitRowRegularStar`) and `limitRowStarDim`: every
   regular chart through `x(-a)` has dimension `dim E = n`.

Since worldline completeness is stated in the presence of the almost-static data `(y, δ)`, the
nonemptiness obtained is the sibling `CodimTwoBadRowRegularSliceNonemptyStaticStatementGen E n`
carrying those data; the frozen `CodimTwoRegularSliceConeDataAtAgeStatementGen` has them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A regular point of a limit of limit rows at a time `t < 0` gives a point of the slice
manifold of dimension `dim E` at `t`**: `ℛ ⊆ ℛ*` on the window `(t - 1, 0)`
(`limitRowRegularStar`) and every chart through `ℛ*` has dimension `dim E` (`limitRowStarDim`).
-/
theorem limitRowSliceManifold_nonempty_of_regular [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {t : ℝ} (ht0 : t < 0)
    (w : R.flow.SpaceTime) (hw : w ∈ R.flow.regularPart) (hwt : (w.time : ℝ) = t) :
    Nonempty (MetricFlow.SliceManifold R.flow t (Module.finrank ℝ E)) := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  set b : ℝ := t - 1
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ b
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hsw : (w.time : ℝ) ∈ Ioo b 0 := ⟨by rw [hwt]; linarith, by rw [hwt]; exact ht0⟩
  have hIn : ∀ o, (limitRowWindow Z φ R M b o).times.Nontrivial := by
    intro o
    refine hS.nontrivial_times o ⟨w.time, hS.fullyDefined o ?_⟩
    cases o with
    | none => exact ⟨hsw.2.le, hsw⟩
    | some k => exact ⟨⟨(hlt k).le.trans hsw.1.le, hsw.2.le⟩, hsw⟩
  set W : (limitRowWindow Z φ R M b none).flow.SpaceTime :=
    limitRowWindowPoint Z φ R M b w.time.2 hsw w.point
  have hJ : ((Iic (0 : ℝ) ∩ Ioo b 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo b 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo b 0) ∩ R.times) : Set R.times) =
        {s : R.times | b < (s : ℝ)} ∩ {s : R.times | (s : ℝ) < 0} := by
      ext s
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (s : ℝ) < 0 from h.2).le, h.1, h.2⟩, s.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ s : ((Iic (0 : ℝ) ∩ Ioo b 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo b 0) ∩ R.times) s := by
    intro s
    have h1 : b < (s : ℝ) := s.2.1.2.1
    have h2 : (s : ℝ) < 0 := s.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ s
      ⟨⟨(b + s) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (b + s) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (b + s) / 2 < (s : ℝ) by linarith
  have hregW : W ∈ (limitRowWindow Z φ R M b none).flow.regularPart :=
    (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft W).mpr hw
  have hsm : W ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M b) (∅ ∩ Ioo b 0)
      hS.ordConnected_times hIn hS.regularPartsCompatible' :=
    limitRowRegularStar E Y Z hlim φ R C hZ b M hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' hregW
  obtain ⟨c, hc', q, hq⟩ := hw
  have hcq : c.toSpaceTime q ∈ limitRowStar Z φ R C M b hS.ordConnected_times hIn
      hS.regularPartsCompatible' := by
    rw [hq]
    exact ⟨hsw, hsm⟩
  have hdimc : c.dim = Module.finrank ℝ E :=
    limitRowStarDim Y Z hlim φ R C hZ b M hlt hS _ hIn _ c q hcq
  obtain ⟨y, s⟩ := q
  have hs : (s : ℝ) = t := by
    rw [← hwt, ← hq]
    rfl
  have hmemo : t ∈ c.openTimes := ⟨hs ▸ s.2, by rw [← hwt]; exact hc'⟩
  obtain ⟨z, -⟩ := MetricFlow.SliceManifold.mem_range_coe_iff.2
    ⟨c, ⟨hmemo, hdimc⟩, y, (rfl : c.toSpaceTime (y, ⟨t, hmemo.1⟩) = _)⟩
  exact ⟨z⟩

variable (E) in
/-- **Nonemptiness of `ℛ_{-a}` in the almost-static situation** (sibling of
`CodimTwoBadRowRegularSliceNonemptyStatement` carrying the data `(y, δ)` of
`CodimTwoRegularSliceConeDataAtAgeStatementGen`). -/
def CodimTwoBadRowRegularSliceNonemptyStaticStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
        Nonempty (MetricFlow.SliceManifold R.flow (-a) n)

/-- **`ℛ_{-a} ≠ ∅` from dense regular times and worldline completeness.** A regular point at
a time in `(-2, -1)` (`thm1560RegularTimesDense`) survives until `-a` (the binder), and its
point at time `-a` lies in an `n`-dimensional chart (`ℛ ⊆ ℛ*`, `limitRowStarDim`). -/
theorem codimTwoBadRowRegularSliceNonemptyStatic_of_worldline {n : ℕ}
    (hW : CodimTwoRegularWorldlineCompleteStatementGen.{u} E n) :
    CodimTwoBadRowRegularSliceNonemptyStaticStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨x, hx, -, hx2⟩ := thm1560RegularTimesDense (E := E) Y (fun i => (X i).toLimitRow)
    htol φ R C hZ (-2) (-1) (by norm_num) (by norm_num)
  set S := R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
    (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)
  have hsurv : -a ∈ S.survivalTimes ⟨x, hx⟩ :=
    hW hdim Y X y δ htol hδ hsplit hst hss φ R C hRC ⟨x, hx⟩ (by
      change (x.time : ℝ) < 0
      linarith) (-a) (by linarith [ha.1])
  have ht : ((S.survivalPoint ⟨x, hx⟩ (-a) : R.flow.SpaceTime).time : ℝ) = -a :=
    S.time_survivalPoint hsurv
  have h := limitRowSliceManifold_nonempty_of_regular htol hZ (by linarith [ha.1])
    _ (S.survivalPoint ⟨x, hx⟩ (-a)).2 ht
  rw [hdim] at h
  exact h

end RicciFlow.Bamler.Structure
