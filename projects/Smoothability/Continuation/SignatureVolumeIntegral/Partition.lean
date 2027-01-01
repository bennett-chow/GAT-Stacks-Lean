import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Reassembly of a measure by a locally finite continuous partition of unity. -/
noncomputable section
open Set Function
open scoped Topology ENNReal
namespace MeasureTheory

/-- On a sigma-compact space a continuous partition of unity reassembles every
Borel measure. The index type may be uncountable: local finiteness implies that
only countably many weights have nonempty support. -/
theorem sum_withDensity_partitionOfUnity
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SigmaCompactSpace X] (ρ : PartitionOfUnity ι X univ) (μ : Measure X) :
    Measure.sum (fun i => μ.withDensity (fun x => ENNReal.ofReal (ρ i x))) = μ := by
  classical
  let S : Set ι := {i | (support (ρ i)).Nonempty}
  have hlocal : LocallyFinite (fun i : S => support (ρ i.1)) :=
    ρ.locallyFinite.comp_injective Subtype.val_injective
  let : Countable S := Set.countable_univ_iff.mp (hlocal.countable_univ (fun i => i.2))
  have hz (i : ι) (hi : i ∉ S) : (fun x => ENNReal.ofReal (ρ i x)) = 0 := by
    funext x
    have hx : ρ i x = 0 := by
      by_contra hx
      exact hi ⟨x, hx⟩
    simp only [hx, ENNReal.ofReal_zero, Pi.zero_apply]
  have hw (x : X) : ∑' i : S, ENNReal.ofReal (ρ i.1 x) = 1 := by
    rw [tsum_subtype_eq_of_support_subset (f := fun i : ι => ENNReal.ofReal (ρ i x))
      (s := S) (by
      intro i hi
      by_contra h
      exact hi (congrFun (hz i h) x))]
    rw [tsum_eq_sum (s := ρ.finsupport x) (fun i hi => by
      have h : ρ i x = 0 := by
        by_contra h
        exact hi ((ρ.mem_finsupport x).mpr h)
      simp only [h, ENNReal.ofReal_zero])]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ρ.nonneg i x),
      ρ.sum_finsupport (mem_univ x), ENNReal.ofReal_one]
  have hm (i : S) : Measurable (fun x => ENNReal.ofReal (ρ i.1 x)) :=
    ENNReal.measurable_ofReal.comp (ρ i.1).continuous.measurable
  ext A hA
  rw [Measure.sum_apply _ hA]
  have hs : support (fun i => μ.withDensity (fun x => ENNReal.ofReal (ρ i x)) A) ⊆ S := by
    intro i hi
    by_contra h
    apply hi
    change μ.withDensity (fun x => ENNReal.ofReal (ρ i x)) A = 0
    rw [hz i h, withDensity_zero]
    rfl
  rw [← tsum_subtype_eq_of_support_subset hs]
  simp_rw [withDensity_apply _ hA]
  rw [← lintegral_tsum (fun i => (hm i).aemeasurable)]
  simp only [hw, lintegral_one, Measure.restrict_apply_univ]

end MeasureTheory
