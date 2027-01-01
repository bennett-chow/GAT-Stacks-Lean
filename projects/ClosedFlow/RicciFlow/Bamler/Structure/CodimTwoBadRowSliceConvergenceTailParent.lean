/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTailChildren
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceGlueChart
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGluePointTendsto
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowFloorPointsCloseProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsSliceCaptureProof
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleProved

/-! # The tail bad-row slice convergence over Lane B's whole-sequence child and three children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (l.5430, (a), (c), (f)); Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 and Theorem 15.45(c)′.

`codimTwoBadRowSliceConvergenceTail_of_children` proves
`CodimTwoBadRowSliceConvergenceTailStatement E n` over

* Lane B's `LimitRowSpacetimeWholeSequenceStatement'` (glued maps tied to `C` along the whole
  sequence), fed by the proved subsequential maps `limitRowSpacetimeGlueAlongTendsto_of_core
  limitRowGlueMapsCoreTendsto' limitRowGlueFloorsWorldline`;
* `LimitRowConvergentPointFloorStatement E`, `CodimTwoBadRowGluePotentialStatement E n` and
  `CodimTwoBadRowGlueMassStatement E n` (`CodimTwoBadRowSliceConvergenceTailChildren.lean`).

The slice convergence is `D.sliceConvergence` of the whole-sequence maps on the window
`Ioo (-a - 1) 0`, with `ℛ_{-a} ⊆ ℛ*` from `limitRowRegularStar`. Clause (4) is the point clause
of the maps; clause (5) is the floor child, the closeness of floor points with a common limit
(`limitRowFloorPointsClose'`) and the slice capture (`limitRowSpacetimeMapsSliceCapture`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A sequence realising an eventual property in every neighbourhood.** In a first countable
space, if every neighbourhood `V` of `z` eventually contains a point `z'` with `P k z'`, then
some sequence `zs → z` has `P k (zs k)` eventually. -/
theorem exists_seq_tendsto_of_forall_nhds_eventually {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {z : α} {P : ℕ → α → Prop}
    (h : ∀ V ∈ 𝓝 z, ∀ᶠ k in atTop, ∃ z' ∈ V, P k z') :
    ∃ zs : ℕ → α, Tendsto zs atTop (𝓝 z) ∧ ∀ᶠ k in atTop, P k (zs k) := by
  classical
  obtain ⟨V, hV⟩ := (𝓝 z).exists_antitone_basis
  have hN : ∀ m, ∃ N, ∀ k ≥ N, ∃ z' ∈ V m, P k z' := fun m =>
    eventually_atTop.1 (h (V m) (hV.mem m))
  choose N hN using hN
  let g : ℕ → ℕ := fun k => Nat.findGreatest (fun m => ∀ j ≤ m, N j ≤ k) k
  have hg : ∀ k, N 0 ≤ k → N (g k) ≤ k := fun k hk =>
    Nat.findGreatest_spec (P := fun m => ∀ j ≤ m, N j ≤ k) (Nat.zero_le k)
      (fun j hj => by rwa [Nat.le_zero.1 hj]) (g k) le_rfl
  have hgm : ∀ m, ∀ k ≥ m + ∑ j ∈ Finset.range (m + 1), N j, m ≤ g k := by
    intro m k hk
    refine Nat.le_findGreatest (by omega) fun j hj => ?_
    have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact this.trans ((Nat.le_add_left _ m).trans hk)
  have hgood : ∀ k, N 0 ≤ k → ∃ z' ∈ V (g k), P k z' := fun k hk => hN (g k) k (hg k hk)
  let zs : ℕ → α := fun k => if hk : ∃ z' ∈ V (g k), P k z' then hk.choose else z
  have hzs : ∀ k, N 0 ≤ k → zs k ∈ V (g k) ∧ P k (zs k) := fun k hk => by
    simp only [zs]
    split_ifs with h
    · exact h.choose_spec
    · exact absurd (hgood k hk) h
  refine ⟨zs, hV.1.tendsto_right_iff.2 fun m _ => ?_, eventually_atTop.2 ⟨N 0, fun k hk =>
    (hzs k hk).2⟩⟩
  filter_upwards [eventually_ge_atTop (N 0),
    eventually_ge_atTop (m + ∑ j ∈ Finset.range (m + 1), N j)] with k hk hk'
  exact hV.2 (hgm m k hk') (hzs k hk).1

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The tail bad-row slice convergence over Lane B's whole-sequence child and the three
Lane C children.** -/
theorem codimTwoBadRowSliceConvergenceTail_of_children {n : ℕ}
    (hwhole : LimitRowSpacetimeWholeSequenceStatement'.{u} E)
    (hfloor : LimitRowConvergentPointFloorStatement.{u} E)
    (hpot : CodimTwoBadRowGluePotentialStatement.{u} E n)
    (hmass : CodimTwoBadRowGlueMassStatement.{u} E n) :
    CodimTwoBadRowSliceConvergenceTailStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha
  have ha0 : 0 < a := zero_lt_one.trans ha.1
  have hZ : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have htolZ : Tendsto (fun i => ((X i).toLimitRow).tolerance) atTop (𝓝 0) := htol
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htolZ hZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨D⟩ := hwhole Y (fun i => (X i).toLimitRow) htolZ φ R C hZ (-a - 1) N hlt hS hI hIn
    hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (fun i => (X i).toLimitRow) htolZ φ R C hZ (-a - 1)
        N hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have htw : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      ((sliceManifoldInclusion R.flow (-a) n z).time : ℝ) = -a :=
    fun z => MetricFlow.SliceManifold.time_val z
  have hstar : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      sliceManifoldInclusion R.flow (-a) n z ∈
        limitRowStar (fun i => (X i).toLimitRow) φ R C N (-a - 1) hI hIn hcompat := fun z =>
    mem_limitRowStar_of_regularStar (limitRowRegularStar E) htolZ hZ hS hI hIn hcompat
      (z : R.flow.regularPart).2 (by rw [htw z]; constructor <;> linarith)
  let L := D.toLimitRowSpacetimeMapsAlong'.sliceConvergence (-a) n hstar
  obtain ⟨f, hf, hfconv⟩ := hpot hdim Y X htol φ R C hRC a ha (-a - 1) N (by linarith) hlt hS hI
    hIn hcompat D.toLimitRowSpacetimeMapsAlong' hstar
  obtain ⟨hv, hdens⟩ := hmass hdim Y X htol φ R C hRC a ha (-a - 1) N (by linarith) hlt hS hI
    hIn hcompat D.toLimitRowSpacetimeMapsAlong' hstar f hf hfconv
  -- relative times along the sequence, equal to `-a` once the slabs start below `-a - 1`
  let s : ℕ → ℝ := fun k => max ((X (φ k)).toLimitRow.shiftStart) (-a)
  have hsev : ∀ᶠ k in atTop, s k = -a := by
    filter_upwards [eventually_ge_atTop N] with k hk
    have h := hlt (k - N)
    rw [Nat.sub_add_cancel hk] at h
    exact max_eq_right (by linarith)
  have hsmem : ∀ k, s k ∈ Ico ((X (φ k)).toLimitRow.shiftStart) 0 := fun k =>
    ⟨le_max_left _ _, max_lt (LimitRow.shiftStart_lt _) (by linarith)⟩
  have hpt : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      LimitRowAlongPointsConverge (Z := fun i => (X i).toLimitRow) C id s
        (fun k => D.map k (sliceManifoldInclusion R.flow (-a) n z))
        (sliceManifoldInclusion R.flow (-a) n z) := fun z =>
    D.point_tendsto _ (hstar z) s (by
      rw [htw z]
      exact tendsto_const_nhds.congr' (hsev.mono fun k hk => hk.symm)) hsmem
  refine ⟨L, f, ⟨hf, hfconv⟩, hv, hdens, fun κ hκ hguard z => ?_, fun κ hκ x z hc => ?_⟩
  · -- clause (4)
    obtain ⟨xs, hxs, hcv⟩ := hpt z
    refine ⟨fun k => xs (κ k), fun k => ⟨?_, (hxs (κ k)).2⟩,
      pointConvergesWithin_reindex_comp hκ hcv⟩
    rw [(hxs (κ k)).1]
    exact max_eq_right (hguard k)
  · -- clause (5)
    subst hdim
    obtain ⟨ρ, hρ, hfl⟩ := hfloor Y (fun i => (X i).toLimitRow) htolZ φ R C hZ a ha0 κ hκ x
      _ (z : R.flow.regularPart).2 (htw z) hc
    obtain ⟨Nf, hNf⟩ := eventually_atTop.1 hfl
    have hσ : StrictMono (fun k : ℕ => k + Nf) := strictMono_id.add_const Nf
    have hx' : LimitRowAlongPointsConverge (Z := fun i => (X i).toLimitRow) C κ (s ∘ κ)
        (fun k => D.map (κ k) (sliceManifoldInclusion R.flow (-a) _ z))
        (sliceManifoldInclusion R.flow (-a) _ z) := by
      obtain ⟨xs, hxs, hcv⟩ := hpt z
      exact ⟨fun k => xs (κ k), fun k => hxs (κ k), pointConvergesWithin_reindex_comp hκ hcv⟩
    have hxσ : LimitRowAlongPointsConverge (Z := fun i => (X i).toLimitRow) C
        (fun k => κ (k + Nf)) (fun _ => -a)
        (fun k => x (k + Nf)) (sliceManifoldInclusion R.flow (-a) _ z) := by
      obtain ⟨xs, hxs, hcv⟩ := hc
      exact ⟨fun k => xs (k + Nf), fun k => hxs (k + Nf),
        pointConvergesWithin_reindex_comp hσ hcv⟩
    have hd := limitRowFloorPointsClose' Y (fun i => (X i).toLimitRow) htolZ φ R C hZ a ha0 ρ
      hρ κ hκ (fun k => k + Nf) hσ (s ∘ κ) _ (fun k => x (k + Nf)) _
      (hκ.tendsto_atTop.eventually hsev) (fun k => hNf _ (Nat.le_add_left _ _)) hx' hxσ
    have hcap := limitRowSpacetimeMapsSliceCapture Y (fun i => (X i).toLimitRow) φ R C N
      (-a - 1) hI hIn hcompat id D.toLimitRowSpacetimeMapsAlong' (-a) z (hstar z)
      (fun k => κ (k + Nf)) (hκ.comp hσ) (fun k => x (k + Nf)) (fun r hr => by
        filter_upwards [hd r hr] with k hk
        rw [← sub_eq_add_neg]
        exact hk)
    have _ : SecondCountableTopology
        (MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E)) :=
      MetricFlow.SliceManifold.secondCountableTopology (by rw [hRC.2.1]; exact ordConnected_Iic)
        (by rw [hRC.2.1]; exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩)
    refine exists_seq_tendsto_of_forall_nhds_eventually
      (P := fun k z' => z' ∈ L.domain (κ k) ∧ x k = L.chart (κ k) z') fun V hV => ?_
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hcap V hV)
    refine eventually_atTop.2 ⟨K0 + Nf, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + Nf := ⟨k - Nf, by omega⟩
    obtain ⟨z', hz'V, hz'D, he⟩ := hK0 j (by omega)
    exact ⟨z', hz'V, hz'D, he⟩

/-- **The density and capture target over the same binders** (via the proved bad-row
compactness). -/
theorem codimTwoRegularSliceDensityCaptureAtAge_of_tailChildren {n : ℕ}
    (hwhole : LimitRowSpacetimeWholeSequenceStatement'.{u} E)
    (hfloor : LimitRowConvergentPointFloorStatement.{u} E)
    (hpot : CodimTwoBadRowGluePotentialStatement.{u} E n)
    (hmass : CodimTwoBadRowGlueMassStatement.{u} E n) :
    CodimTwoRegularSliceDensityCaptureAtAgeStatement.{u} E n :=
  codimTwoRegularSliceDensityCaptureAtAge_of_tail
    (codimTwoBadRowSliceConvergenceTail_of_children hwhole hfloor hpot hmass)
    (codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
      codimTwoBadRowRegularScaleLimitCompact)

/-- **The leaf `CodimTwoRegularSliceAtAgeStatement` over the same binders.** -/
theorem codimTwoRegularSliceAtAge_of_tailChildren {n : ℕ}
    (hwhole : LimitRowSpacetimeWholeSequenceStatement'.{u} E)
    (hfloor : LimitRowConvergentPointFloorStatement.{u} E)
    (hpot : CodimTwoBadRowGluePotentialStatement.{u} E n)
    (hmass : CodimTwoBadRowGlueMassStatement.{u} E n) :
    CodimTwoRegularSliceAtAgeStatement.{u} E n :=
  codimTwoRegularSliceAtAge_of_tailOnly
    (codimTwoBadRowSliceConvergenceTail_of_children hwhole hfloor hpot hmass)

end RicciFlow.Bamler.Structure
