/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! # Intrinsic spatial singular covers under genuine metric dilations

Centers are mapped by the dilation, radii are multiplied by its positive
ratio, and the coefficient changes from C to C times ratio^d. The covering
exponent is retained. No spacetime codimension assertion is used.
-/
noncomputable section
open Set Filter Metric
open scoped Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The precise one-slice spatial cover input in the existing tangent
geometry field, for the intrinsic metric singular set of that very slice. -/
def MetricSingularSpatialCovers (n : ℕ) (X : Type u) [MetricSpace X] : Prop :=
  ∃ A : ℕ → Set X, {x | ¬IsMetricRegularPoint n x} ⊆ ⋃ k, A k ∧
    ∀ k, ∃ C d : ℝ, d < 1 ∧ ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ ∃ Z : ℕ → Finset X,
        (∀ j, A k ⊆ ⋃ z ∈ Z j, closedBall z (r j)) ∧
          ∀ j, ((Z j).card : ℝ) ≤ C*(r j)^(-d)

/-- Dilation changes the actual finite centers, radii and coefficient and
preserves intrinsic metric singularity and the strict exponent bound. -/
theorem MetricSingularSpatialCovers.map_dilation
    {X Y : Type u} [MetricSpace X] [MetricSpace Y] {n : ℕ}
    (h : MetricSingularSpatialCovers n X) (e : X ≃ᵈ Y) :
    MetricSingularSpatialCovers n Y := by
  classical
  obtain ⟨A,hA,hcover⟩ := h
  let a : ℝ := Dilation.ratio e
  have ha : 0 < a := NNReal.coe_pos.mpr (Dilation.ratio_pos e)
  refine ⟨fun k => e '' A k,?_,?_⟩
  · intro y hy
    have hx : ¬IsMetricRegularPoint n (e.symm y) := by
      intro hreg
      exact hy (by simpa only [DilationEquiv.apply_symm_apply] using hreg.map_dilation e)
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hA hx)
    exact mem_iUnion.mpr ⟨k,e.symm y,hk,e.apply_symm_apply y⟩
  · intro k
    obtain ⟨C,d,hd,r,hr,hlim,Z,hZ,hcard⟩ := hcover k
    let Z' := fun j => (Z j).map e.toEquiv.toEmbedding
    refine ⟨C*a^d,d,hd,(fun j => a*r j),(fun j => mul_pos ha (hr j)),?_,Z',?_,?_⟩
    · simpa only [mul_zero] using tendsto_const_nhds.mul hlim
    · intro j y hy
      obtain ⟨x,hx,rfl⟩ := hy
      obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hZ j hx)
      refine mem_iUnion₂.mpr ⟨e z,Finset.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
      rw [mem_closedBall,Dilation.dist_eq]
      exact mul_le_mul_of_nonneg_left hxz ha.le
    · intro j
      have hid : (C*a^d)*(a*r j)^(-d) = C*(r j)^(-d) := by
        rw [Real.mul_rpow ha.le (hr j).le]
        calc
          _ = C*(a^d*a^(-d))*(r j)^(-d) := by ring
          _ = _ := by rw [← Real.rpow_add ha]; simp
      rw [hid]
      simpa only [Z',Finset.card_map] using hcard j

end RicciFlow.VolumeDichotomy
