/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRegularCoreKids
import RicciFlow.Bamler.Structure.RowSlicePointKernelBridgeProof
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.RegularPartSliceEngine

/-! # The regular slice `ℛ_{-a}` is `n`-dimensional, over `ℛ ⊆ ℛ*`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264, the
inclusion `ℛ ⊆ ℛ*` only).

`rowSliceRegularSliceDimStatementGen'_of_regularStar` proves
`RowSliceRegularSliceDimStatementGen'` (`RowSliceGenRegularCoreKids.lean`) for every `n`, over
the existing statement `LimitRowRegularStarStatement E` (`RegularPartSliceEngine.lean`,
`ℛ ⊆ ℛ*` on the windows of limit rows). This is the dimension-`n` port of the `n = 4` sibling
`SplitStaticRows.mem_range_sliceManifoldInclusion` (`RowSliceRegularCoreProof.lean`, not
imported), with the split static rows transported to limit rows by the import-clean `pkb_`
adapters (`RowSlicePointKernelBridgeProof.lean`):

* on the window `Ioo (-a - 1) 0` the point `p` is in `ℛ*` (the `ℛ ⊆ ℛ*` input);
* every regular chart of `R` through a point of `ℛ*` has dimension `dim E = n`
  (`limitRowStarDim`, proved for every `n`);
* so `p` is a point of `SliceManifold R.flow (-a) n`.

The input `ℛ ⊆ ℛ*` is used as the inclusion only, never as `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The regular slice `ℛ_{-a}` is `n`-dimensional, over `ℛ ⊆ ℛ*`.** For split static rows
with pole time `0` and an `𝔽`-limit `(φ, R, C)` of their kernel-slab pairs, every regular point
`p` of `R` at a time `-a < 0` is a point of `SliceManifold R.flow (-a) n` when `dim E = n`: on
the window `Ioo (-a - 1) 0`, `p ∈ ℛ*` (`hstar`) and every chart of `R` through a point of `ℛ*`
has dimension `dim E` (`limitRowStarDim`). -/
theorem SplitStaticRows.mem_range_sliceInclusionGen_of_regularStar
    (hstar : LimitRowRegularStarStatement.{u} E) [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hR : R.times = Iic 0)
    (hfut : R.flow.IsFutureContinuous)
    (hbounds : ∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1)
    (hsing : R.HasSingletonSlice 0)
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))}
    (hcomplete : ∀ t, CompleteSpace (C.Space t))
    (hsep : ∀ t, TopologicalSpace.SeparableSpace (C.Space t))
    (hconv : ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅)
    {a : ℝ} (ha : 0 < a) (p : R.flow.SpaceTime) (hp : p ∈ R.flow.regularPart)
    (hpa : (p.time : ℝ) = -a) :
    p ∈ range (sliceInclusionGen R.flow (-a) n) := by
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfut hbounds hsing hcomplete hsep hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hsw : (p.time : ℝ) ∈ Ioo (-a - 1) 0 := by
    rw [hpa]
    constructor <;> linarith
  have hstarp : p ∈ limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C)
      N (-a - 1) hI hIn hcompat :=
    ⟨hsw, hstar A hrows.limitRow hlim φ R _ hZ (-a - 1) N hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart _ φ R hR N (-a - 1) p.time.2 hsw p.point hp)⟩
  obtain ⟨c, hc, q, hq⟩ := hp
  have hcq : c.toSpaceTime q ∈ limitRowStar hrows.limitRow φ R
      (hrows.pkbCorrespondence htime C) N (-a - 1) hI hIn hcompat := by
    rw [hq]
    exact hstarp
  have hdimc : c.dim = n :=
    (limitRowStarDim A hrows.limitRow hlim φ R _ hZ (-a - 1) N hlt hS hI hIn hcompat c q
      hcq).trans hdim
  obtain ⟨b, s⟩ := q
  have hs : (s : ℝ) = -a := by
    rw [← hpa, ← hq]
    rfl
  have hmem : -a ∈ c.openTimes := ⟨hs ▸ s.2, by rw [← hpa]; exact hc⟩
  refine MetricFlow.SliceManifold.mem_range_coe_iff.2 ⟨c, ⟨hmem, hdimc⟩, b, ?_⟩
  refine Eq.trans ?_ hq
  exact congrArg (fun s' => c.toSpaceTime (b, s')) (Subtype.ext hs.symm)

/-- **`RowSliceRegularSliceDimStatementGen'` over `ℛ ⊆ ℛ*`** (`LimitRowRegularStarStatement`),
for every `n`, `k` and `Δ`. -/
theorem rowSliceRegularSliceDimStatementGen'_of_regularStar {n k Δ : ℕ}
    (hstar : LimitRowRegularStarStatement.{u} E) :
    RowSliceRegularSliceDimStatementGen'.{u} E n k Δ := by
  intro hdim hn _ _ _ _ _ hrows htime _ _ hφ _ hR hfc hRb hR0 _ hCc hCs hconv _ ha p hp hpa
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact hrows.mem_range_sliceInclusionGen_of_regularStar hstar hdim htime hφ hR hfc hRb hR0
    hCc hCs hconv (by linarith [ha.1]) p hp hpa

end RicciFlow.Bamler.Structure
