import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Reassembling a measure with a genuine smooth partition on a compact base -/

noncomputable section
open Bundle Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal

namespace Smoothability.SpinSpinCCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {ι : Type*}

/-- A locally finite smooth partition has globally finite active support on a compact manifold. -/
theorem sum_partition_withDensity (ρ : SmoothPartitionOfUnity ι I M univ) (μ : Measure M) :
    Measure.sum (fun i => μ.withDensity (fun x => ENNReal.ofReal (ρ i x))) = μ := by
  classical
  let t := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have ht (i : ι) : i ∈ t ↔ (support (ρ i)).Nonempty := Set.Finite.mem_toFinset _
  have hz (i : ι) (hi : i ∉ t) : (fun x => ENNReal.ofReal (ρ i x)) = 0 := by
    funext x
    have h : ρ i x = 0 := by
      by_contra h
      exact hi ((ht i).mpr ⟨x, h⟩)
    simp only [h, ENNReal.ofReal_zero, Pi.zero_apply]
  have hw (x : M) : ∑ i ∈ t, ENNReal.ofReal (ρ i x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ρ.nonneg i x)]
    rw [ρ.sum_finsupport' x (mem_univ x)]
    · exact ENNReal.ofReal_one
    · intro i hi
      exact (ht i).mpr ⟨x, (ρ.mem_finsupport x).mp hi⟩
  have hm (i : ι) : Measurable (fun x => ENNReal.ofReal (ρ i x)) :=
    ENNReal.measurable_ofReal.comp (ρ i).contMDiff.continuous.measurable
  ext A hA
  rw [Measure.sum_apply _ hA]
  calc
    ∑' i, μ.withDensity (fun x => ENNReal.ofReal (ρ i x)) A =
        ∑ i ∈ t, μ.withDensity (fun x => ENNReal.ofReal (ρ i x)) A := by
      apply tsum_eq_sum
      intro i hi
      rw [hz i hi, withDensity_zero]
      rfl
    _ = ∑ i ∈ t, ∫⁻ x in A, ENNReal.ofReal (ρ i x) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact withDensity_apply _ hA
    _ = ∫⁻ x in A, ∑ i ∈ t, ENNReal.ofReal (ρ i x) ∂μ := by
      rw [lintegral_finsetSum t (fun i _ => hm i)]
    _ = μ A := by simp only [hw, lintegral_one, Measure.restrict_apply_univ]

omit [BorelSpace M] [CompactSpace M] in
/-- A subordinate weight removes the restriction to its chart domain. -/
theorem partition_restrict_withDensity (ρ : SmoothPartitionOfUnity ι I M univ)
    (U : ι → Set M) (hU : ∀ i, MeasurableSet (U i))
    (hρ : ρ.IsSubordinate U) (μ : Measure M) (i : ι) :
    (μ.restrict (U i)).withDensity (fun x => ENNReal.ofReal (ρ i x)) =
      μ.withDensity (fun x => ENNReal.ofReal (ρ i x)) := by
  rw [← withDensity_indicator (hU i)]
  congr 1
  apply Set.indicator_eq_self.mpr
  intro x hx
  apply hρ i
  apply subset_tsupport
  intro h
  exact hx (by simp [h])

end Smoothability.SpinSpinCCompatibility
