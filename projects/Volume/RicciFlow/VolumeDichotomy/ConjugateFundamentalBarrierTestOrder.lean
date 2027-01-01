/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierLocalMass

/-! # Smooth compact tests detect pointwise order of continuous densities -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Testing against genuine nonnegative smooth compact functions detects
pointwise order, using full support of the underlying volume. -/
theorem continuous_le_of_smooth_compact_tests (μ : Measure M)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {F : M → ℝ} (hF : Continuous F)
    (htest : ∀ ζ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ζ → HasCompactSupport ζ →
      (∀ x, ζ x ∈ Icc (0 : ℝ) 1) → (∫ x, ζ x*F x ∂μ) ≤ 0) :
    ∀ x, F x ≤ 0 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  intro x
  by_contra! hx
  obtain ⟨U,hU,hxU,hUc⟩ := exists_isOpen_mem_isCompact_closure x
  let V := U ∩ {y | 0 < F y}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const hF)
  have hxV : x ∈ V := ⟨hxU,hx⟩
  have hVc : IsCompact (closure V) :=
    hUc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨ζ,hζ,hunit,hsupp,hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n := ⊤) 𝓘(ℝ, E) hV isClosed_singleton (singleton_subset_iff.mpr hxV)
  have hζc : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact hVc (hsupp.le.trans subset_closure)
  have hnonneg : ∀ y, 0 ≤ ζ y*F y := by
    intro y
    by_cases hy : y ∈ V
    · exact mul_nonneg (hunit (mem_range_self y)).1 hy.2.le
    · have hz : ζ y = 0 := by
        by_contra hn
        exact hy (hsupp ▸ hn)
      rw [hz,zero_mul]
  have hprod : HasCompactSupport (fun y => ζ y*F y) := hζc.mul_right
  have hpos := (hζ.continuous.mul hF).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := μ)
    hprod hnonneg (x := x) (by
      change ζ x*F x ≠ 0
      rw [(hone x).mp (mem_singleton x),one_mul]
      exact hx.ne')
  exact (not_lt_of_ge (htest ζ hζ hζc fun y => hunit (mem_range_self y))) hpos

end RicciFlow.VolumeDichotomy
