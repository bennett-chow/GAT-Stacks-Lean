import IndexTheory.SpinCIndex.HeatSpatialRegularity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth heat sums in the original, possibly nontrivial bundle

Uniform polynomial bounds on actual local coefficient extensions give a
smooth section in the original bundle. The coordinate agreement holds on a
single neighborhood for every mode; separate mode-dependent neighborhoods
would not justify the infinite sum. The original fiber series is retained.
-/

noncomputable section

open Bundle Filter
open scoped Topology Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {ι E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Actual local extensions with uniform bounds on every derivative make the
original fiber sum smooth at a point. No global bundle trivialization is used. -/
theorem contMDiffAt_section_heatSeries_of_local_bounds
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (v : ι → ∀ x, V x)
    (vloc : ι → E → F) (hv : ∀ j, ContDiff ℝ ∞ (vloc j))
    (C : ℕ → ℝ) (m : ℕ → ℕ)
    (hbound : ∀ n j z, ‖iteratedFDeriv ℝ n (vloc j) z‖ ≤ C n * (rate j + 1) ^ m n)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (hsum : ∀ x, Summable (fun j => Real.exp (-t * rate j) • v j x)) (p : M)
    (hloc : ∀ᶠ x in 𝓝 p, ∀ j,
      (trivializationAt F V p ⟨x, v j x⟩).2 = vloc j (extChartAt I p x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (∑' j, Real.exp (-t * rate j) • v j x)) p := by
  have hc := contDiff_heatSeries_of_derivative_bounds rate hrate vloc hv C m hbound ht hs
  rw [contMDiffAt_section]
  apply (hc.comp_contMDiffAt (contMDiffAt_extChartAt (I := I) (x := p))).congr_of_eventuallyEq
  filter_upwards [hloc, (trivializationAt F V p).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V p)] with x hx hbase
  rw [← (trivializationAt F V p).continuousLinearMapAt_apply_of_mem ℝ hbase,
    (trivializationAt F V p).continuousLinearMapAt ℝ x |>.map_tsum (hsum x)]
  apply tsum_congr
  intro j
  rw [map_smul, (trivializationAt F V p).continuousLinearMapAt_apply_of_mem ℝ hbase, hx j]

/-- Pointwise local extension data on the actual atlas prove global smoothness
of the same original fiber series, including nontrivial bundles. -/
theorem contMDiff_section_heatSeries_of_local_bounds
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (v : ι → ∀ x, V x)
    (vloc : M → ι → E → F) (hv : ∀ p j, ContDiff ℝ ∞ (vloc p j))
    (C : M → ℕ → ℝ) (m : M → ℕ → ℕ)
    (hbound : ∀ p n j z, ‖iteratedFDeriv ℝ n (vloc p j) z‖ ≤ C p n * (rate j + 1) ^ m p n)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (hsum : ∀ x, Summable (fun j => Real.exp (-t * rate j) • v j x))
    (hloc : ∀ p, ∀ᶠ x in 𝓝 p, ∀ j,
      (trivializationAt F V p ⟨x, v j x⟩).2 = vloc p j (extChartAt I p x)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (∑' j, Real.exp (-t * rate j) • v j x)) := by
  intro p
  exact contMDiffAt_section_heatSeries_of_local_bounds rate hrate v (vloc p)
    (hv p) (C p) (m p) (hbound p) ht hs hsum p (hloc p)

/-- The smooth representative is constructed in the ORIGINAL section carrier;
its values are the actual convergent fiber sums. The required local extensions
and their polynomial derivative bounds are geometric inputs, not assumed
smoothness of the desired sum. -/
def heatSeriesSection
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (v : ι → ∀ x, V x)
    (vloc : M → ι → E → F) (hv : ∀ p j, ContDiff ℝ ∞ (vloc p j))
    (C : M → ℕ → ℝ) (m : M → ℕ → ℕ)
    (hbound : ∀ p n j z, ‖iteratedFDeriv ℝ n (vloc p j) z‖ ≤ C p n * (rate j + 1) ^ m p n)
    (t : ℝ) (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (hsum : ∀ x, Summable (fun j => Real.exp (-t * rate j) • v j x))
    (hloc : ∀ p, ∀ᶠ x in 𝓝 p, ∀ j,
      (trivializationAt F V p ⟨x, v j x⟩).2 = vloc p j (extChartAt I p x)) :
    ContMDiffSection I F ∞ V :=
  ⟨fun x => ∑' j, Real.exp (-t * rate j) • v j x,
    contMDiff_section_heatSeries_of_local_bounds rate hrate v vloc hv C m hbound ht hs hsum hloc⟩

end IndexTheory.SpinCIndex
