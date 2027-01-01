/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpace
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Local ordered radius comparisons in length spaces

A continuous extended nonnegative radius with a local ordered distance comparison at
its positive points satisfies the same comparison globally in a length space. Zero
values require no local hypothesis. Infinite radii and infinite distances are retained.

The proof propagates the comparison along a finite-length path by continuous induction,
using its accumulated variation. Only the finite path variation is represented by a real
number to invoke its continuity theorem; the radius remains extended-valued throughout.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

private theorem radius_le_add_path_length
    {X : Type*} [PseudoEMetricSpace X] {r : X → ℝ≥0∞}
    (hr : Continuous r)
    (hlocal : ∀ x, 0 < r x → ∀ᶠ y in 𝓝 x, r x ≤ r y + edist x y)
    {x y : X} (γ : Path x y) : r x ≤ r y + γ.eLength := by
  by_cases hlen : γ.eLength = ∞
  · simp [hlen]
  have hb : BoundedVariationOn γ.extend (Icc (0 : ℝ) 1) := hlen
  let V : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (variationOnFromTo γ.extend (Icc (0 : ℝ) 1) 0 t)
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      V t = eVariationOn γ.extend (Icc (0 : ℝ) 1 ∩ Icc 0 t) := by
    change ENNReal.ofReal (variationOnFromTo γ.extend (Icc (0 : ℝ) 1) 0 t) = _
    rw [variationOnFromTo.eq_of_le _ _ ht.1, ENNReal.ofReal_toReal]
    exact hb.mono inter_subset_left
  have hVc : ContinuousOn V (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hb.continuousWithinAt_variationOnFromTo_iff
        (left_mem_Icc.mpr zero_le_one) ht).2
        γ.continuous_extend.continuousAt.continuousWithinAt)
  let G : ℝ → ℝ≥0∞ := fun t => r (γ.extend t) + V t
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (hr.comp γ.continuous_extend).continuousOn.add hVc
  have hclosed : IsClosed ({t | r x ≤ G t} ∩ Icc (0 : ℝ) 1) := by
    rw [inter_comm]
    exact hGc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hstart : 0 ∈ {t | r x ≤ G t} := by
    simp [G, V, γ.extend_zero]
  have hend : 1 ∈ {t | r x ≤ G t} := by
    apply hclosed.mem_of_ge_of_forall_exists_gt hstart zero_le_one
    rintro s ⟨hsG, hs⟩
    have hloc : ∀ᶠ t in 𝓝 s,
        r (γ.extend s) ≤ r (γ.extend t) + edist (γ.extend s) (γ.extend t) := by
      by_cases hz : r (γ.extend s) = 0
      · simp [hz]
      · exact γ.continuous_extend.continuousAt.eventually
          (hlocal (γ.extend s) (pos_iff_ne_zero.mpr hz))
    have hevent : ∀ᶠ t in 𝓝[>] s, t ∈ {t | r x ≤ G t} ∩ Ioc s 1 := by
      filter_upwards [hloc.filter_mono nhdsWithin_le_nhds,
        Ioc_mem_nhdsGT hs.2] with t hst ht
      refine ⟨?_, ht⟩
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans ht.1.le, ht.2⟩
      have hdist := eVariationOn.edist_le γ.extend
        (s := Icc (0 : ℝ) 1 ∩ Icc s t)
        ⟨hsI, left_mem_Icc.mpr ht.1.le⟩ ⟨htI, right_mem_Icc.mpr ht.1.le⟩
      have hsum := eVariationOn.Icc_add_Icc γ.extend (s := Icc (0 : ℝ) 1)
        hs.1 ht.1.le hsI
      change r x ≤ r (γ.extend t) + V t
      calc
        r x ≤ r (γ.extend s) + V s := hsG
        _ ≤ (r (γ.extend t) + edist (γ.extend s) (γ.extend t)) + V s :=
          add_le_add_left hst _
        _ = r (γ.extend t) + (V s + edist (γ.extend s) (γ.extend t)) := by ac_rfl
        _ ≤ r (γ.extend t) + V t := by
          apply add_le_add_right
          rw [hV s hsI, hV t htI, ← hsum]
          exact add_le_add_right hdist _
    exact hevent.exists
  simpa [G, hV 1 (right_mem_Icc.mpr zero_le_one), γ.extend_one, Path.eLength] using hend

/-- In a length space, a continuous extended nonnegative radius obeying the ordered local
one-Lipschitz comparison at its positive points obeys that comparison for every pair.
There is no finiteness, connectedness, completeness, or properness assumption. -/
theorem IsLengthSpace.ennreal_le_add_edist_of_locally_le
    {X : Type*} [PseudoEMetricSpace X] (hX : IsLengthSpace X)
    {r : X → ℝ≥0∞} (hr : Continuous r)
    (hlocal : ∀ x, 0 < r x → ∀ᶠ y in 𝓝 x, r x ≤ r y + edist x y)
    (x y : X) : r x ≤ r y + edist x y := by
  rw [hX x y, ENNReal.add_iInf]
  exact le_iInf fun γ => radius_le_add_path_length hr hlocal γ
