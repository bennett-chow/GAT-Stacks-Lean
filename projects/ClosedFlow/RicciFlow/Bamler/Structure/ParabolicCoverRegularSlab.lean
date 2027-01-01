/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitSplitStaticReduction

/-! # Retaining the actual regular kernel slab through normalization

The existing comparison record already contains enough information. Its
positive affine time map and kernel-start identity map the target kernel slab
into the source slab. Source regular times have carrier neighborhoods; pulling
these neighborhoods back and using the target interior-regularity field proves
regularity on the ENTIRE transformed kernel slab. No record is changed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The full regular kernel slab is transported by an actual positive
parabolic-cover comparison, including both outer endpoints. -/
theorem ParabolicCoverComparison.regular_kernel_slab
    {X Y : ClosedUnitRicciSource.{u} E} (P : ParabolicCoverComparison X Y)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) :
    Icc Y.kernelStart Y.time ⊆ Y.domain.regular := by
  let f : ℝ → ℝ := fun t => X.time + (t - Y.time) / P.scale
  have hf : Continuous f := continuous_const.add
    ((continuous_id.sub continuous_const).div_const P.scale)
  have hmono : Monotone f := by
    intro a b hab
    dsimp only [f]
    exact add_le_add_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hab Y.time) P.scale_pos.le) X.time
  have hstart : f Y.kernelStart = X.kernelStart := P.kernel_start
  have hend : f Y.time = X.time := by simp only [f, sub_self, zero_div, add_zero]
  intro s hs
  have hband : f s ∈ Icc X.kernelStart X.time := by
    constructor
    · rw [← hstart]
      exact hmono hs.1
    · rw [← hend]
      exact hmono hs.2
  have hnhds : X.domain.carrier ∈ 𝓝 (f s) := X.domain.regular_mem_nhds (hJ hband)
  have hpre : f ⁻¹' X.domain.carrier ∈ 𝓝 s := hf.continuousAt.preimage_mem_nhds hnhds
  change (fun t => X.time + (t - Y.time) / P.scale) ⁻¹' X.domain.carrier ∈ 𝓝 s at hpre
  rw [P.time_domain] at hpre
  exact Y.regular (mem_interior_iff_mem_nhds.mpr hpre)

/-- Actual normalized rows retain their derived regular kernel slabs. This
uses the unchanged existing normalization record and comparison fields. -/
theorem NormalizedOneSplitStaticCounterexamples.regular_kernel_slabs
    {A : ℝ} {X : ℕ → UnitOneSplitStaticCounterexample.{u} E A}
    (Y : NormalizedOneSplitStaticCounterexamples X)
    (hJ : ∀ i, Icc (X i).source.kernelStart (X i).source.time ⊆ (X i).source.domain.regular) :
    ∀ i, Icc (Y.rows i).source.kernelStart (Y.rows i).source.time ⊆
      (Y.rows i).source.domain.regular :=
  fun i => (Y.comparison i).regular_kernel_slab (hJ (Y.subsequence i))

end RicciFlow.Bamler.Structure
