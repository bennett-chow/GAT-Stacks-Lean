/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite smooth partitions in precompact chart domains

A compact set inside an open set admits a finite smooth partition equal to one
on an open neighborhood of the compact set. Each function has compact support
inside a constructed precompact native chart domain contained in the open set.
-/

noncomputable section

open Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis

open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] in
private lemma exists_precompact_chart_domain [I.Boundaryless]
    {V : Set M} (hV : IsOpen V) {x : M} (hx : x ∈ V) :
    ∃ O : Set Eucl, IsOpen O ∧ IsCompact (closure O) ∧
      closure O ⊆ Chart.chartTargetEuclid (I := I) x ∧
      (∀ z ∈ closure O, (extChartAt I x).symm ((toEuclidean (E := E)).symm z) ∈ V) ∧
      toEuclidean (extChartAt I x x) ∈ O := by
  let Ω := Chart.chartTargetEuclid (I := I) x
  let κinv := fun z : Eucl => (extChartAt I x).symm ((toEuclidean (E := E)).symm z)
  have hΩ : IsOpen Ω := Chart.chartTargetEuclid_isOpen (I := I) x
  have hinv : ContinuousOn κinv Ω :=
    (continuousOn_extChartAt_symm (I := I) x).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn (by
        rintro z ⟨y, hy, rfl⟩
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hxs : x ∈ (extChartAt I x).source := by
    simpa only [extChartAt_source] using mem_chart_source H x
  have hxB : toEuclidean (extChartAt I x x) ∈ Ω ∩ κinv ⁻¹' V := by
    refine ⟨⟨extChartAt I x x, (extChartAt I x).map_source hxs, rfl⟩, ?_⟩
    change (extChartAt I x).symm ((toEuclidean (E := E)).symm
      (toEuclidean (extChartAt I x x))) ∈ V
    rwa [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv hxs]
  obtain ⟨L, hL, hxL, hLB⟩ := exists_compact_subset (hinv.isOpen_inter_preimage hΩ hV) hxB
  have hOB : closure (interior L) ⊆ Ω ∩ κinv ⁻¹' V :=
    (closure_minimal interior_subset hL.isClosed).trans hLB
  exact ⟨interior L, isOpen_interior, hL.closure_of_subset interior_subset,
    fun z hz => (hOB hz).1, fun z hz => (hOB hz).2, hxL⟩

omit [IsManifold I ∞ M] in
private lemma isCompact_inverse_chart_closure (α : M) {O : Set Eucl}
    (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    IsCompact ((extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' closure O)) := by
  have ht : (toEuclidean (E := E)).symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hOs hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
  exact (hOc.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono ht)

/-- A compact set inside an open set has a finite smooth partition equal to one on
an open neighborhood, with each compact support inside a constructed precompact
native chart domain contained in the given open set. -/
theorem exists_smooth_compact_chart_partition [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {K V : Set M} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (N : ℕ) (α : Fin N → M) (O : Fin N → Set Eucl) (θ : Fin N → M → ℝ) (W : Set M),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧
      (∀ j, IsOpen (O j) ∧ IsCompact (closure (O j)) ∧
        closure (O j) ⊆ Chart.chartTargetEuclid (I := I) (α j) ∧
        ((extChartAt I (α j)).source ∩
          (fun x => toEuclidean (extChartAt I (α j) x)) ⁻¹' O j) ⊆ V ∧
        ContMDiff I 𝓘(ℝ) ∞ (θ j) ∧ HasCompactSupport (θ j) ∧
        tsupport (θ j) ⊆ (extChartAt I (α j)).source ∩
          (fun x => toEuclidean (extChartAt I (α j) x)) ⁻¹' O j ∧
        ∀ x, θ j x ∈ Icc 0 1) ∧
      ∀ x ∈ W, ∑ j, θ j x = 1 := by
  classical
  choose O hO hOc hOs hOV hxO using
    (fun x : K => exists_precompact_chart_domain (I := I) hV (hKV x.property))
  let D (a : K) : Set M := (extChartAt I (a : M)).source ∩
    (fun x => toEuclidean (extChartAt I (a : M) x)) ⁻¹' O a
  have hDopen (a : K) : IsOpen (D a) := by
    have hs : IsOpen (extChartAt I (a : M)).source := by
      simpa only [extChartAt_source] using (chartAt H (a : M)).open_source
    exact ((toEuclidean (E := E)).continuous.comp_continuousOn
      (continuousOn_extChartAt (I := I) (a : M))).isOpen_inter_preimage hs (hO a)
  have haD (a : K) : (a : M) ∈ D a := by
    refine ⟨?_, hxO a⟩
    simpa only [extChartAt_source] using mem_chart_source H (a : M)
  have hDV (a : K) : D a ⊆ V := by
    intro x hx
    have hi := hOV a _ (subset_closure hx.2)
    rwa [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I (a : M)).left_inv hx.1] at hi
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover D hDopen
    (by intro x hx; exact mem_iUnion.mpr ⟨⟨x, hx⟩, haD ⟨x, hx⟩⟩)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let α (j : Fin S.card) : M := (e j).val.val
  let O' (j : Fin S.card) := O (e j).val
  let D' (j : Fin S.card) := D (e j).val
  have hD'open (j : Fin S.card) : IsOpen (D' j) := hDopen _
  have hcover : K ⊆ ⋃ j, D' j := by
    intro x hx
    obtain ⟨a, haS, hxa⟩ := mem_iUnion₂.mp (hS hx)
    refine mem_iUnion.mpr ⟨S.equivFin ⟨a, haS⟩, ?_⟩
    simpa only [D', e, Equiv.symm_apply_apply] using hxa
  have hAV : (⋃ j, D' j) ⊆ V := iUnion_subset fun j => hDV _
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, hLA⟩ := exists_compact_between hK (isOpen_iUnion hD'open) hcover
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hL.isClosed D' hD'open hLA
  let θ (j : Fin S.card) : M → ℝ := ρ j
  refine ⟨S.card, α, O', θ, interior L, isOpen_interior, hKL,
    interior_subset.trans (hLA.trans hAV), ?_, ?_⟩
  · intro j
    have hDΓ : D' j ⊆ (extChartAt I (α j)).symm ''
        ((toEuclidean (E := E)).symm '' closure (O' j)) := by
      intro x hx
      refine ⟨extChartAt I (α j) x, ?_, (extChartAt I (α j)).left_inv hx.1⟩
      exact ⟨toEuclidean (extChartAt I (α j) x), subset_closure hx.2,
        ContinuousLinearEquiv.symm_apply_apply _ _⟩
    have hθc : HasCompactSupport (θ j) :=
      (isCompact_inverse_chart_closure (I := I) (α j)
        (hOc (e j).val) (hOs (e j).val)).of_isClosed_subset
        (isClosed_tsupport _) ((hρ j).trans hDΓ)
    exact ⟨hO (e j).val, hOc (e j).val, hOs (e j).val, hDV (e j).val,
      (ρ j).contMDiff, hθc, hρ j,
      fun x => ⟨ρ.nonneg j x, ρ.le_one j x⟩⟩
  · intro x hx
    simpa only [θ, finsum_eq_sum_of_fintype] using ρ.sum_eq_one (interior_subset hx)

end DifferentialGeometry.Analysis
