/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-!
# Finite superadditivity of actual spacetime slice volume

The chart-packing supremum defining slice volume is superadditive on disjoint
sets. The proof concatenates genuine finite families of admissible atlas pieces;
it does not assume or construct a measure with the desired values.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ENNReal

namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {M : Type u} [TopologicalSpace M]

private structure SlicePacking (𝓢 : RicciFlowSpacetime I M) (t : ℝ) (S : Set M) where
  count : ℕ
  chart : Fin count → SpacetimeChart I M 𝓢.time
  atlas : ∀ j, chart j ∈ 𝓢.atlas
  time : ∀ j, t ∈ (chart j).times
  piece : ∀ j, Set (chart j).Carrier
  isOpen_piece : ∀ j, IsOpen (piece j)
  image_subset : ∀ j, 𝓢.chartSliceImage (chart j) t (piece j) ⊆ S
  disjoint : Pairwise fun j l => Disjoint (𝓢.chartSliceImage (chart j) t (piece j))
    (𝓢.chartSliceImage (chart l) t (piece l))

private def SlicePacking.volume {𝓢 : RicciFlowSpacetime I M} {t : ℝ} {S : Set M}
    (P : SlicePacking 𝓢 t S) : ℝ≥0∞ :=
  ∑ j, riemannianVolumeMeasure (𝓡 (P.chart j).dim) (P.chart j).Carrier
    ((P.chart j).metric t) (P.piece j)

private instance (𝓢 : RicciFlowSpacetime I M) (t : ℝ) (S : Set M) :
    Nonempty (SlicePacking 𝓢 t S) := ⟨{
  count := 0
  chart := Fin.elim0
  atlas := fun j => j.elim0
  time := fun j => j.elim0
  piece := fun j => j.elim0
  isOpen_piece := fun j => j.elim0
  image_subset := fun j => j.elim0
  disjoint := fun j => j.elim0 }⟩

private theorem sliceVolume_eq_iSup_packing (𝓢 : RicciFlowSpacetime I M)
    (t : ℝ) (S : Set M) :
    𝓢.sliceVolume t S = ⨆ P : SlicePacking 𝓢 t S, P.volume := by
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
      iSup_le fun U => iSup_le fun hU => iSup_le fun hS => iSup_le fun hd => ?_
    exact le_iSup_of_le (SlicePacking.mk k φ hφ ht U hU hS hd) le_rfl
  · refine iSup_le fun P => ?_
    exact le_iSup_of_le P.count (le_iSup_of_le P.chart (le_iSup_of_le P.atlas
      (le_iSup_of_le P.time (le_iSup_of_le P.piece (le_iSup_of_le P.isOpen_piece
        (le_iSup_of_le P.image_subset (le_iSup_of_le P.disjoint le_rfl)))))))

private theorem sum_le_sliceVolume (𝓢 : RicciFlowSpacetime I M)
    {t : ℝ} {S : Set M} {ι : Type*} [Fintype ι]
    (φ : ι → SpacetimeChart I M 𝓢.time) (hφ : ∀ j, φ j ∈ 𝓢.atlas)
    (ht : ∀ j, t ∈ (φ j).times) (U : ∀ j, Set (φ j).Carrier)
    (hU : ∀ j, IsOpen (U j)) (hS : ∀ j, 𝓢.chartSliceImage (φ j) t (U j) ⊆ S)
    (hd : Pairwise fun j l => Disjoint (𝓢.chartSliceImage (φ j) t (U j))
      (𝓢.chartSliceImage (φ l) t (U l))) :
    ∑ j, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) (U j)
      ≤ 𝓢.sliceVolume t S := by
  classical
  let e := (Fintype.equivFin ι).symm
  rw [← e.sum_comp]
  refine le_iSup_of_le (Fintype.card ι) (le_iSup_of_le (fun j => φ (e j))
    (le_iSup_of_le (fun j => hφ (e j)) (le_iSup_of_le (fun j => ht (e j))
      (le_iSup_of_le (fun j => U (e j)) (le_iSup_of_le (fun j => hU (e j))
        (le_iSup_of_le (fun j => hS (e j)) (le_iSup_of_le ?_ le_rfl)))))))
  intro j l hne
  exact hd (fun heq => hne (e.injective heq))

private theorem packing_add_le_sliceVolume (𝓢 : RicciFlowSpacetime I M)
    {t : ℝ} {S T : Set M} (h : Disjoint S T)
    (P : SlicePacking 𝓢 t S) (Q : SlicePacking 𝓢 t T) :
    P.volume + Q.volume ≤ 𝓢.sliceVolume t (S ∪ T) := by
  classical
  let φ : Fin P.count ⊕ Fin Q.count → SpacetimeChart I M 𝓢.time :=
    Sum.elim P.chart Q.chart
  let U : ∀ j, Set (φ j).Carrier := fun j => match j with
    | .inl a => P.piece a
    | .inr b => Q.piece b
  have hφ : ∀ j, φ j ∈ 𝓢.atlas := by
    rintro (j | j)
    · exact P.atlas j
    · exact Q.atlas j
  have ht : ∀ j, t ∈ (φ j).times := by
    rintro (j | j)
    · exact P.time j
    · exact Q.time j
  have hU : ∀ j, IsOpen (U j) := by
    rintro (j | j)
    · exact P.isOpen_piece j
    · exact Q.isOpen_piece j
  have hsub : ∀ j, 𝓢.chartSliceImage (φ j) t (U j) ⊆ S ∪ T := by
    rintro (j | j)
    · exact (P.image_subset j).trans subset_union_left
    · exact (Q.image_subset j).trans subset_union_right
  have hd : Pairwise fun j l => Disjoint (𝓢.chartSliceImage (φ j) t (U j))
      (𝓢.chartSliceImage (φ l) t (U l)) := by
    rintro (j | j) (l | l) hne
    · exact P.disjoint (fun heq => hne (congrArg Sum.inl heq))
    · exact h.mono (P.image_subset j) (Q.image_subset l)
    · exact h.symm.mono (Q.image_subset j) (P.image_subset l)
    · exact Q.disjoint (fun heq => hne (congrArg Sum.inr heq))
  have hsum := sum_le_sliceVolume 𝓢 φ hφ ht U hU hsub hd
  rw [Fintype.sum_sum_type] at hsum
  exact hsum

/-- The actual chart-supremum slice volume is superadditive on disjoint sets. -/
theorem sliceVolume_add_le_union (𝓢 : RicciFlowSpacetime I M)
    {S T : Set M} {t : ℝ} (h : Disjoint S T) :
    𝓢.sliceVolume t S + 𝓢.sliceVolume t T ≤ 𝓢.sliceVolume t (S ∪ T) := by
  rw [sliceVolume_eq_iSup_packing 𝓢 t S, sliceVolume_eq_iSup_packing 𝓢 t T]
  exact ENNReal.iSup_add_iSup_le (fun P Q => packing_add_le_sliceVolume 𝓢 h P Q)

end RicciFlow.Geometry.RicciFlowSpacetime
