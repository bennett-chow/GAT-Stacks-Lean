/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowTiedLinesOfTieGenProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeProved
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof

/-! # (W) `LimitRowKernelTiedWindowMapsStatement`, proved

Bamler II, arXiv:2008.09298v2, Theorem 9.31 (a), (c) (glued maps of the whole sequence, with
two-point kernel convergence and point convergence); Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Section 15 setup (the maps `ψᵢ` with `Kⁱ ∘ (ψᵢ, ψᵢ) → K`) and
Theorem 15.50.

One glued map `Dg : LimitRowSpacetimeMapsAlong'' … id` carries both properties: its
`LimitRowSpacetimeMapsAlong'` part has the field `kernel_pairs` (so its projection to
`LimitRowSpacetimeMaps` satisfies `Thm1550KernelTie`), and its field `point_tendsto` is
Theorem 9.31(c). The window is `Ioo (t(x) - 1) 0`, with the tail `M` of
`IsLimitRowSlabLimit.exists_setting_restrict`; `Dg` is the window form of
`limitRowSlab_nonempty_mapsAlong''` (there at `a = -3`), built from the proved
`limitRowSpacetimeWholeSequence'`, `limitRowGlueMapsCoreTendsto'` and
`limitRowGlueFloorsWorldline`. The reads at the constant time `t(z)` come from `point_tendsto`
at the times `max(shiftStart, t(z))` (equal to `t(z)` from `M` on), passed to `κ`.

Corollary: (b-lines-Gen) `limitRowTiedLinesOfTieGen_of_subseqLimit` over (L-Gen) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The glued maps of a window, tied to the convergence**: `limitRowSlab_nonempty_mapsAlong''`
for an arbitrary window `Ioo a 0` (Theorem 9.31 along the whole sequence, with (c)). -/
theorem limitRowWindow_nonempty_mapsAlong'' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hlim : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) :
    Nonempty (LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id) := by
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  exact limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hlim a M hlt hS hI hIn
    hcompat fun σ hσ' => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y Z htol φ R C hlim a M hlt hS hI hIn hcompat σ hσ'
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩

/-- **(W) Kernel-tied window maps with point convergence**, with no open children. -/
theorem limitRowKernelTiedWindowMaps : LimitRowKernelTiedWindowMapsStatement.{u} E := by
  intro _ Y Z htol φ R C hlim x _ hxt
  have hax : (x.time : ℝ) - 1 < x.time := by linarith
  have ha0 : (x.time : ℝ) - 1 < 0 := by linarith
  obtain ⟨M, hM⟩ := hlim.exists_setting_restrict htol ((x.time : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial ha0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨Dg⟩ := limitRowWindow_nonempty_mapsAlong'' htol hlim hlt hS hI hIn hcompat
  refine ⟨_, hax, M, hlt, hS, hI, hIn, hcompat,
    Dg.toLimitRowSpacetimeMapsAlong'.toPrimeOfId.toMaps,
    Dg.toLimitRowSpacetimeMapsAlong'.toPrimeOfId.thm1550KernelTie, ?_⟩
  intro κ hκ hMκ z hz
  have hzS := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) htol hlim hS hI hIn
    hcompat hz
  have hle : ∀ k, M ≤ k → (Z (φ k)).shiftStart ≤ z.time := fun k hk => by
    have h := hlt (k - M)
    rw [Nat.sub_add_cancel hk] at h
    linarith [hz.2.1]
  set s : ℕ → ℝ := fun k => max (Z (φ k)).shiftStart z.time with hsdef
  have hsev : ∀ᶠ k in atTop, s k = z.time := by
    filter_upwards [eventually_ge_atTop M] with k hk
    exact max_eq_right (hle k hk)
  have hstend : Tendsto s atTop (𝓝 (z.time : ℝ)) :=
    tendsto_const_nhds.congr' (hsev.mono fun k hk => hk.symm)
  have hsmem : ∀ k, s k ∈ Ico (Z (φ (id k))).shiftStart 0 := fun k =>
    ⟨le_max_left _ _, max_lt (LimitRow.shiftStart_lt _) hz.2.2⟩
  have hpt := (Dg.point_tendsto z hzS s hstend hsmem).comp' hκ
  have hsκ : (fun k => s (κ k)) = fun _ => (z.time : ℝ) :=
    funext fun k => max_eq_right (hle _ (hMκ k))
  rw [hsκ] at hpt
  exact hpt

/-- **(b-lines-Gen) over (L-Gen) alone**, every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen_of_subseqLimit {n k : ℕ}
    (hL : LimitRowThm1550SubseqLimitStatementGen.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_children limitRowKernelTiedWindowMaps hL

/-- **(b-lines) at `n = 4` over (L-Gen) at `k = 2` alone.** -/
theorem limitRowTiedLinesOfTie_of_subseqLimit
    (hL : LimitRowThm1550SubseqLimitStatementGen.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_children limitRowKernelTiedWindowMaps hL

end RicciFlow.Bamler.Structure
