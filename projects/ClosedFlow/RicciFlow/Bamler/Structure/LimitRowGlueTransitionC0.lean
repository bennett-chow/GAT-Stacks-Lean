/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionC0Piece

/-! # The `C⁰` transitions of a local atlas over two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1), gluing of the chartwise maps.

`limitRowGlueTransitionC0_of_children` proves `LimitRowGlueTransitionC0Statement E`
(`LimitRowGlueTransitionMapsPiece.lean`) over the slice-ball child
(`LimitRowStarSliceBallStatement`) and the near-preimage child
(`LimitRowGlueNearPreimageStatement`), both in `LimitRowGlueTransitionC0Piece.lean`.

*The construction.* `τ_k(x) = (t(x), w)` where `w` is a point of the slice of `x` with
`ψ^α_k(t(x), w) = ψ^β_k x` whose slice distance to `x` is less than the infimum of such
distances plus `1 / (k + 1)`, and `w = x` when there is no such point (`lrgtcSel`). So `τ_k`
preserves time by definition, and whenever `ψ^β_k x` has a same-time preimage at slice distance
`< δ`, `τ_k(x)` is a preimage at slice distance `< δ + 1 / (k + 1)` (`lrgtcSel_spec`).

*`map_eq`*: for compact `K ⊆ W_α ∩ W_β`, the slice-ball child gives a compact `K' ⊆ W_α` and
`ε`; the near-preimage child with `δ = ε / 2` and `1 / (k + 1) < ε / 2` put `τ_k x` in `K'`.
*`tendsto`*: for `x ∈ W_α ∩ W_β` and `N ∈ 𝓝 x`, the slice-ball child applied to `{x}` inside
`U = int N ∩ W_α ∩ W_β` gives a compact neighbourhood `K₁ ⊆ U` of `x`, and applied to `K₁`
inside `U` gives `ε` with slice `ε`-balls about `K₁` inside `U ⊆ N`; the near-preimage child on
`K₁` concludes as before.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Construction

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- The slice distances from `x` of the same-time `ψ^α_k`-preimages of `ψ^β_k x`. -/
def lrgtcDists (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α β : A.ι)
    (k : ℕ) (x : R.flow.SpaceTime) : Set ℝ :=
  {d | ∃ w : R.flow.Slice x.time, A.map α k ⟨x.time, w⟩ = A.map β k x ∧ dist w x.point = d}

open scoped Classical in
/-- A same-time `ψ^α_k`-preimage of `ψ^β_k x` of slice distance to `x` within `1 / (k + 1)` of
the infimum, and `x` itself when there is none. -/
def lrgtcSel (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α β : A.ι)
    (k : ℕ) (x : R.flow.SpaceTime) : R.flow.Slice x.time :=
  if h : ∃ w : R.flow.Slice x.time, A.map α k ⟨x.time, w⟩ = A.map β k x ∧
      dist w x.point < sInf (lrgtcDists A α β k x) + 1 / ((k : ℝ) + 1)
  then h.choose else x.point

/-- The `C⁰` transition maps `τ_k(x) = (t(x), lrgtcSel A α β k x)`. -/
def lrgtcMap (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α β : A.ι)
    (k : ℕ) (x : R.flow.SpaceTime) : R.flow.SpaceTime :=
  ⟨x.time, lrgtcSel A α β k x⟩

/-- If `ψ^β_k x` has a same-time `ψ^α_k`-preimage at slice distance `< δ` from `x`, then
`τ_k x` is such a preimage at slice distance `< δ + 1 / (k + 1)`. -/
theorem lrgtcSel_spec (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α β : A.ι) (k : ℕ) (x : R.flow.SpaceTime) {δ : ℝ}
    (h0 : ∃ w : R.flow.Slice x.time, dist w x.point < δ ∧ A.map α k ⟨x.time, w⟩ = A.map β k x) :
    A.map α k (lrgtcMap A α β k x) = A.map β k x ∧
      dist (lrgtcSel A α β k x) x.point < δ + 1 / ((k : ℝ) + 1) := by
  obtain ⟨w₀, hd₀, hw₀⟩ := h0
  have hmem : dist w₀ x.point ∈ lrgtcDists A α β k x := ⟨w₀, hw₀, rfl⟩
  have hbdd : BddBelow (lrgtcDists A α β k x) := by
    refine ⟨0, ?_⟩
    rintro d ⟨w, -, rfl⟩
    exact dist_nonneg
  have hle : sInf (lrgtcDists A α β k x) ≤ dist w₀ x.point := csInf_le hbdd hmem
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨d, ⟨w, hw, rfl⟩, hd⟩ := exists_lt_of_csInf_lt ⟨_, hmem⟩
    (lt_add_of_pos_right (sInf (lrgtcDists A α β k x)) hpos)
  have h : ∃ w : R.flow.Slice x.time, A.map α k ⟨x.time, w⟩ = A.map β k x ∧
      dist w x.point < sInf (lrgtcDists A α β k x) + 1 / ((k : ℝ) + 1) := ⟨w, hw, hd⟩
  have hsel : lrgtcSel A α β k x = h.choose := by
    unfold lrgtcSel
    split_ifs
    rfl
  refine ⟨?_, ?_⟩
  · change A.map α k ⟨x.time, lrgtcSel A α β k x⟩ = A.map β k x
    rw [hsel]
    exact h.choose_spec.1
  · rw [hsel]
    linarith [h.choose_spec.2]

end Construction

/-- `1 / (k + 1) < ε` for large `k`. -/
theorem lrgtc_eventually_one_div_succ_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)

/-- **The `C⁰` transitions of a local atlas over the slice-ball and near-preimage children**
(Bamler II Theorem 9.21(a), Claim 9.21.1; see the module docstring). -/
theorem limitRowGlueTransitionC0_of_children (hball : LimitRowStarSliceBallStatement.{u} E)
    (hnear : LimitRowGlueNearPreimageStatement.{u} E) :
    LimitRowGlueTransitionC0Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β
  refine ⟨lrgtcMap A α β, fun k x => rfl, ?_, ?_⟩
  · intro K hK hKd
    obtain ⟨K', hK', -, hK'U, ε, hε, hKε⟩ := hball Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
      K (A.dom α) hK (A.dom_open α) (hKd.trans inter_subset_left) (A.dom_subset α)
    refine ⟨K', hK', hK'U, ?_⟩
    filter_upwards [hnear Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β K hK hKd
      (ε / 2) (half_pos hε), lrgtc_eventually_one_div_succ_lt (half_pos hε)] with k hk hks x hx
    obtain ⟨hm, hd⟩ := lrgtcSel_spec A α β k x (hk x hx)
    exact ⟨hKε x hx _ (by linarith), hm⟩
  · intro x hx N hN
    have hUo : IsOpen (interior N ∩ (A.dom α ∩ A.dom β)) :=
      isOpen_interior.inter ((A.dom_open α).inter (A.dom_open β))
    have hxU : x ∈ interior N ∩ (A.dom α ∩ A.dom β) := ⟨mem_interior_iff_mem_nhds.2 hN, hx⟩
    have hUs : interior N ∩ (A.dom α ∩ A.dom β) ⊆ limitRowStar Z φ R C M a hI hIn hcompat :=
      fun y hy => A.dom_subset α hy.2.1
    obtain ⟨K₁, hK₁, hxK₁, hK₁U, -⟩ := hball Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
      {x} _ isCompact_singleton hUo (singleton_subset_iff.2 hxU) hUs
    obtain ⟨K₂, -, -, hK₂U, ε, hε, hK₁ε⟩ := hball Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
      K₁ _ hK₁ hUo hK₁U hUs
    refine ⟨K₁, mem_interior_iff_mem_nhds.1 (hxK₁ (mem_singleton x)), ?_⟩
    filter_upwards [hnear Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β K₁ hK₁
      (hK₁U.trans inter_subset_right) (ε / 2) (half_pos hε),
      lrgtc_eventually_one_div_succ_lt (half_pos hε)] with k hk hks y hy
    obtain ⟨-, hd⟩ := lrgtcSel_spec A α β k y (hk y hy)
    exact interior_subset (hK₂U (hK₁ε y hy _ (by linarith))).1

end RicciFlow.Bamler.Structure
