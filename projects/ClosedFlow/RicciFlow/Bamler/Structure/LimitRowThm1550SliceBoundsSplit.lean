/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowThm1550InteriorEstimateRoute
import RicciFlow.Bamler.Structure.LimitRowThm1550ChartC0Proof
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper

/-! # (Lc-1d) `LimitRowThm1550SliceBoundsStatement k`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345), first paragraph of the proof (TeX 5346–5348).

`limitRowThm1550SliceBounds` proves the frozen child (Lc-1d) of
`LimitRowThm1550ChartBoundsSplit.lean`: the slice bounds of `Thm1550ChartBounds` follow from the
space-time bounds `Thm1550ChartJointBounds`.

*No end-point case.* The slice hypothesis puts every chart point at time `s` in
`thm1550Reg R.flow a`, so each is a regular point at a time `s < 0`. A regular chart through a
regular point has that time in its relatively open times (`mem_openTimes_of_isRegularPoint`), and
`R.times = (-∞, 0]` (a clause of `IsLimitRowSlabLimit`) is a neighbourhood of `s < 0`; hence
`s ∈ interior c.times` as soon as the carrier is nonempty
(`thm1550Reg_slice_mem_interior_times`). An empty carrier has an empty `c'.target`. So the
end-point case of the statement's docstring does not arise.

*Interior times.* For `s ∈ interior c.times` and compact `K ⊆ c'.target`, `{s} × K` is a compact
subset of `lrstChartRegion₀ c c' (thm1550Reg R.flow a)`; the slice read is the space-time read
composed with `z ↦ (s, z)`. The space-time read is `ContDiffAt ∞` there, hence `C^r` on an open
neighbourhood, and the `r`-th derivative of a slice is bounded by the joint one
(`norm_iteratedFDeriv_prod_slice_le_of_contDiffAt`, a pointwise finite-order form of
`RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_prod_slice_le`).

`limitRowThm1550ChartBounds_of_chartParabolic`: (Lc-1) over (Lc-1c) alone, with (Lc-1a)
(`limitRowThm1550ChartC0Bounds`), (Lc-1b) (`chartParabolicInteriorEstimate`) and (Lc-1d) proved.
No hypothesis here is `hstar`, B1, `NashRowOriginalRadius*`, SC or FX; the draft
`LimitRowSplittingCoordBoundProof` is not imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Slice
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The `m`-th derivative of a spatial slice is bounded by the joint `m`-th derivative**, at a
point where the joint function is `C^∞` (pointwise; no open set of smoothness is needed). -/
theorem norm_iteratedFDeriv_prod_slice_le_of_contDiffAt {H : ℝ × V → W} {σ : ℝ} {x : V}
    (hH : ContDiffAt ℝ ∞ H (σ, x)) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => H (σ, z)) x‖ ≤ ‖iteratedFDeriv ℝ m H (σ, x)‖ := by
  obtain ⟨u, hu, hHu⟩ := hH.contDiffOn (m := m) (by exact_mod_cast le_top)
    (fun h => by simp at h)
  obtain ⟨S, hSu, hSo, hxS⟩ := mem_nhds_iff.1 hu
  have hHS : ContDiffOn ℝ m H S := hHu.mono hSu
  set c : ℝ × V := (σ, 0)
  set pr : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V
  set H' : ℝ × V → W := fun q => H (q + c)
  set S' : Set (ℝ × V) := (fun q => q + c) ⁻¹' S
  have hS' : IsOpen S' := hSo.preimage (continuous_id.add continuous_const)
  have hH' : ContDiffOn ℝ m H' S' :=
    hHS.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq => hq
  have hpc : ∀ z : V, pr z + c = (σ, z) := fun z => by
    simp [pr, c]
  have he : (fun z => H (σ, z)) = H' ∘ pr := by
    funext z
    simp only [Function.comp_apply, H', hpc]
  have hxS' : pr x ∈ S' := by
    change pr x + c ∈ S
    rw [hpc]
    exact hxS
  have hWo : IsOpen (pr ⁻¹' S') := hS'.preimage pr.continuous
  have hshift : iteratedFDeriv ℝ m H' (pr x) = iteratedFDeriv ℝ m H (σ, x) := by
    rw [← hpc x]
    exact iteratedFDeriv_comp_add_right m c (pr x)
  rw [he, ← iteratedFDerivWithin_of_isOpen m hWo hxS',
    pr.iteratedFDerivWithin_comp_right hH' hS'.uniqueDiffOn hWo.uniqueDiffOn hxS' le_rfl,
    iteratedFDerivWithin_of_isOpen m hS' hxS', hshift]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine pow_le_one₀ (norm_nonneg _) ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simp [pr, Prod.norm_def]

end Slice

/-- **No end-point slice in `ℛ_{(a,0)}`.** If a regular chart of a flow over `(-∞, 0]` sends a
point at time `s` into `thm1550Reg F a`, then `s` is an interior time of the chart. -/
theorem thm1550Reg_slice_mem_interior_times {I : Set ℝ} (hI : I = Iic (0 : ℝ))
    {F : MetricFlow.{u} I} {a : ℝ} (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times)
    (p : c.Carrier) (hp : c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg F a) :
    s ∈ interior c.times := by
  have ho : s ∈ c.openTimes := c.mem_openTimes_of_isRegularPoint (p, ⟨s, hs⟩) hp.1
  have hs0 : s < 0 := hp.2.2
  rw [mem_interior_iff_mem_nhds]
  have h := ho.2
  subst hI
  rwa [nhdsWithin_eq_nhds.2 (Iic_mem_nhds hs0)] at h

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(Lc-1d) proved**: the slice bounds of `Thm1550ChartBounds` from the space-time bounds
(see the module docstring). -/
theorem limitRowThm1550SliceBounds (k : ℕ) : LimitRowThm1550SliceBoundsStatement.{u} E k := by
  intro _ Y Z y _ _ φ R C hZ a M _ _ hI hIn hcompat D hJ c s hs hreg l c' hc' K hKt hK r
  by_cases hne : Nonempty c.Carrier
  · obtain ⟨p⟩ := hne
    have hsint : s ∈ interior c.times := thm1550Reg_slice_mem_interior_times hZ.2.1 c hs p (hreg p)
    have hKc : IsCompact ((fun z => ((s, z) : ℝ × EuclideanSpace ℝ (Fin c.dim))) '' K) :=
      hK.image (continuous_const.prodMk continuous_id)
    have hKsub : (fun z => ((s, z) : ℝ × EuclideanSpace ℝ (Fin c.dim))) '' K ⊆
        lrstChartRegion₀ c c' (thm1550Reg R.flow a) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hsint, hKt hz, fun _ => hreg _⟩
    obtain ⟨B, hB⟩ := hJ l c c' hc' _ hKc hKsub r
    refine ⟨B, hB.mono fun i hi z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hi (s, z) ⟨z, hz, rfl⟩
    have heq : (fun z' => y (φ i) l ((Z (φ i)).T + s)
        (D.map i (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)))) =
        fun z' => thm1550ChartRead D y l c c' i (s, z') := by
      funext z'
      rw [thm1550ChartRead, dite_eq_left hs]
      rfl
    rw [heq]
    exact ⟨h1.comp z (contDiffAt_const.prodMk contDiffAt_id),
      (norm_iteratedFDeriv_prod_slice_le_of_contDiffAt h1 r).trans h2⟩
  · refine ⟨0, Eventually.of_forall fun i z hz => ?_⟩
    exact absurd ⟨c'.symm z⟩ hne

variable (E) in
/-- **(Lc-1) over (Lc-1c) alone**, every `k`: (Lc-1a) `limitRowThm1550ChartC0Bounds`, (Lc-1b)
`chartParabolicInteriorEstimate` and (Lc-1d) `limitRowThm1550SliceBounds` are proved. -/
theorem limitRowThm1550ChartBounds_of_chartParabolic {k : ℕ}
    (hC : LimitRowThm1550ChartParabolicStatement.{u} E k) :
    LimitRowThm1550ChartBoundsStatement.{u} E k :=
  limitRowThm1550ChartBounds_of_driftInterior (limitRowThm1550ChartC0Bounds E k) hC
    (limitRowThm1550SliceBounds E k)

end RicciFlow.Bamler.Structure
