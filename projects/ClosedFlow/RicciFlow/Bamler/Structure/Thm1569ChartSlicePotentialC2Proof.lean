/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ChartSliceBracketProof
import RicciFlow.Bamler.Structure.Thm1569ChartSliceWeightsProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Analysis.Calculus.Compactness.SliceLimitHelpers
import RicciFlow.Analysis.Calculus.Compactness.NegLogSubConst

/-! # Theorem 15.69, (c3): `C²` convergence of the potentials along the chart slice maps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613); Bamler II
(arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`,
l.5430–5445, (a), (f)) and Theorem 9.12(f).

`Thm1569ChartSlicePotentialC2Statement` (`Thm1569ChartSliceBracketProof.lean:127`, frozen) is
proved here over (w1) `Thm1569ChartSliceDensityLimitStatement` (`v^∞ = K(x₀; ·)` on chart
slices, `Thm1569ChartSliceWeightsProof.lean:128`), taken by name:

* `thm1569ChartSliceKernelC2_of_densityLimit`: (p1) `Thm1569ChartSliceKernelC2Statement`, the
  row kernels `Kₖ(pₖ, Tₖ; ψₖ(c(c'⁻¹ ·, s)), Tₖ + s)` converge to `K(x₀; c(c'⁻¹ ·, s))` in `C^∞`
  on compacta of `c'.target`: `D.density_joint` on the compact `{s} × K` of an open chart region
  `O` restricted to the slice `σ = s` (`mapCPConvergenceOn_affine_slice`), with the limit
  `v^∞ = K(x₀; ·)` on `O` by (w1) at every chart time near `s`, jointly smooth
  (`contMDiffOn_regularPartHeatKernel`).
* `thm1569ChartSlicePotentialC2_of_children`: the statement over (p1). (a) the limit potential
  is smooth on the whole slice (`thm1569ChartKernel_contMDiff`, `thm1569ChartKernel_pos`); (b)
  the row potential is smooth once `Tₖ + s` lies in the row's kernel window
  (`kernelPotential_contMDiff`); (c) `-log` of the kernels minus the common constant
  `(n/2) log(4π(-s))` (`mapCInfConvergenceOnCompacts_neg_log_sub_const`). All chart slice
  points lie in `ℛ*` (`ℛ ⊆ ℛ*`, `mem_limitRowStar_of_regularStar`).
* `thm1569ChartSlicePotentialC2_of_densityLimit`: the composition.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Compactness
open RicciFlow.Bamler.Structure.ChartScalar RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] borelOf

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child (p1) -/

variable (E) in
/-- **(p1) The row kernels along the chart slice maps converge to `K(x₀; ·)` in `C^∞`.** For
glued maps `D` of Theorem 9.31 on a window `(a, 0)`, `x₀` at time `0`, a regular chart `c` with a
relatively open chart time `s ∈ (a, 0)` and a chart `c'` of `c.Carrier`: on compacta of
`c'.target`, `Kₖ(pₖ, Tₖ; ψₖ(c(c'⁻¹ z, s)), Tₖ + s) → K(x₀; c(c'⁻¹ z, s))` in `C^∞`.

*Source:* Bamler II Theorem 9.31 (a), (f) (`v_k ∘ ψₖ → v^∞` in `C^∞_loc(ℛ*)`), Theorem 9.12(f).
*Why true.* `D.density_joint` restricted to the slice `σ = s`, with `v^∞ = K(x₀; ·)` (w1). -/
def Thm1569ChartSliceKernelC2Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
      ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts c'.target
          (fun k z => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T
            (D.map k (c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩))) ((Z (φ k)).T + s))
          (fun z => thm1569ChartKernel R.flow x₀ c hs.1 (c'.symm z))

/-- The chart region over an open set of space-time is open. -/
private theorem t1569pc2_isOpen_region₀ {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

variable (E) in
open scoped Classical in
/-- **(p1) over (w1).** See the module docstring. -/
theorem thm1569ChartSliceKernelC2_of_densityLimit
    (hw1 : Thm1569ChartSliceDensityLimitStatement.{u} E) :
    Thm1569ChartSliceKernelC2Statement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa c' hc'
  have hR : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ r ∈ R.times, r < t := by
    intro t ht
    rw [hR] at ht ⊢
    exact ⟨t - 1, show t - 1 ≤ 0 by linarith [show t ≤ 0 from ht], by linarith⟩
  have hmem0 : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hint : s ∈ interior c.times ∩ Ioo a 0 :=
    ⟨RegularChart.mem_interior_times_of_mem_openTimes c hIo
        (hmem0 (s - 1) (by linarith [hsa.2])) (hmem0 0 le_rfl) (by linarith)
        (by linarith [hsa.2]) hs, hsa⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) _ hint
  have hin : ∀ r : ℝ, |r - s| < ε → r ∈ interior c.times ∩ Ioo a 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hopen : ∀ r : ℝ, |r - s| < ε → r ∈ c.openTimes := fun r hr =>
    ⟨interior_subset (hin r hr).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
  have hstar : ∀ y : c.Carrier,
      c.toSpaceTime (y, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat := fun y =>
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat
      (c.isRegularPoint (y, ⟨s, hs.1⟩) hs.2) hsa
  -- the compact and the index `N`
  intro K hK hKt p
  have hcont : Continuous fun z : c.Carrier => c.toSpaceTime (z, ⟨s, hs.1⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hLc : IsCompact ((fun y => c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩)) '' K) :=
    hK.image_of_continuousOn (hcont.comp_continuousOn (c'.continuousOn_symm.mono hKt))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (D.exhausts _ hLc (by
    rintro _ ⟨z, -, rfl⟩
    exact hstar _))
  have hLN : ∀ y ∈ K, c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩) ∈ D.domain (max N₀ M) :=
    fun y hy => hN₀ (max N₀ M) (le_max_left _ _) ⟨y, hy, rfl⟩
  -- the open chart region `O`
  have hOopen : IsOpen (lrstChartRegion₀ c c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin c.dim) | |q.1 - s| < ε / 2}) :=
    (t1569pc2_isOpen_region₀ c c' (D.domain_open _)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  set O := lrstChartRegion₀ c c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin c.dim) | |q.1 - s| < ε / 2}
  have hOreg : ∀ j, max N₀ M ≤ j → O ⊆ lrstChartRegion₀ c c' (D.domain j) :=
    fun j hj q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono hj (hq.1.2.2 h)⟩
  have hOS : O ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    fun q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset _ (hq.1.2.2 h)⟩
  have hOt : ∀ q ∈ O, |q.1 - s| < ε := fun q hq =>
    (show |q.1 - s| < ε / 2 from hq.2).trans (by linarith)
  -- smoothness of the joint kernel reads on `O`
  have hFsm : ∀ j, max N₀ M ≤ j → ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => if h : q.1 ∈ c.times then
        (Z (φ j)).K (Z (φ j)).p (Z (φ j)).T
          (lrstSliceRead (D.map j) c c' q.1 h q.2) ((Z (φ j)).T + q.1)
      else 0) O := by
    intro j hj
    have hMj : M ≤ j := (le_max_right N₀ M).trans hj
    have hks : splittingStart (Z (φ j)).T (Z (φ j)).tolerance 1 - (Z (φ j)).T < a := by
      have h1 := hlt (j - M)
      rw [Nat.sub_add_cancel hMj, LimitRow.shiftStart_eq] at h1
      exact h1
    have hJ := (D.joint_smooth c j c' hc').mono (hOreg j hj)
    have hT : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (Z (φ j)).T + q.1) O :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn
    have hG := (Z (φ j)).heatKernel.smooth.contMDiffOn_earlier le_rfl (Z (φ j)).p
    have hcomp := hG.comp (hT.prodMk hJ) fun q hq => by
      have h2 := (hin q.1 (hOt q hq)).2
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · change splittingStart (Z (φ j)).T (Z (φ j)).tolerance 1 < (Z (φ j)).T + q.1
        linarith [h2.1]
      · change (Z (φ j)).T + q.1 < (Z (φ j)).T
        linarith [h2.2]
    refine contMDiffOn_iff_contDiffOn.1 (hcomp.congr fun q hq => ?_)
    have h1 : q.1 ∈ c.times := interior_subset hq.1.1
    simp only [Function.comp_apply, lrstRead, dite_eq_left h1]
  -- smoothness of `K(x₀; ·)` on `O`
  have hsymm : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hG₀ : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      c.chartValue (R.flow.regularPartHeatKernel x₀) q.1 (c'.symm q.2)) O := by
    have hk : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim))
        (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2)) O :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.1.2.1)
    have h2 := (contMDiffOn_regularPartHeatKernel hIo hIl c x₀).comp hk fun q hq =>
      ⟨⟨hopen q.1 (hOt q hq), by rw [hx₀]; exact (hin q.1 (hOt q hq)).2.2⟩, mem_univ _⟩
    exact contMDiffOn_iff_contDiffOn.1 h2
  -- `D.densityLimit = K(x₀; ·)` on `O` (w1)
  have hid : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      lrstChartFun c D.densityLimit q.1 (c'.symm q.2))
      (fun q => c.chartValue (R.flow.regularPartHeatKernel x₀) q.1 (c'.symm q.2)) O := by
    intro q hq
    have h1 : q.1 ∈ c.times := interior_subset hq.1.1
    simp only [lrstChartFun, RegularChart.chartValue, dite_eq_left h1]
    exact hw1 Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c q.1
      (hopen q.1 (hOt q hq)) (hin q.1 (hOt q hq)).2 (c'.symm q.2)
  -- restriction to the slice `σ = s`
  have hSO : ({s} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))) ⊆ O := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    rw [mem_singleton_iff] at hr
    subst hr
    refine ⟨⟨hint.1, hKt hy, fun _ => hLN y hy⟩, ?_⟩
    change |r - r| < ε / 2
    rw [sub_self, abs_zero]
    exact half_pos hε
  have hcp := D.density_joint c c' hc' _ (isCompact_singleton.prod hK) (hSO.trans hOS) p
  have hcp' := MapCPConvergenceOn.shift
    (mapCPConvergenceOn_congr_limit hOopen hSO hid hcp) (max N₀ M)
  let Λ : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin c.dim) :=
    ContinuousLinearMap.inr ℝ ℝ _
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Λ, Prod.norm_def]
  have hΛa : ∀ y, Λ y + ((s : ℝ), (0 : EuclideanSpace ℝ (Fin c.dim))) = (s, y) :=
    fun y => by simp [Λ]
  have hD : ∀ y ∈ K, Λ y + ((s : ℝ), (0 : EuclideanSpace ℝ (Fin c.dim))) ∈
      ({s} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))) ∩ O := fun y hy => by
    rw [hΛa]
    exact ⟨⟨rfl, hy⟩, hSO ⟨rfl, hy⟩⟩
  have hsl := mapCPConvergenceOn_affine_slice hOopen
    (fun j => (hFsm (j + max N₀ M) (by omega)).of_le (by exact_mod_cast le_top))
    (hG₀.of_le (by exact_mod_cast le_top)) Λ hΛ _ hD hcp'
  refine mapCPConvergenceOn_of_shift (max N₀ M) ?_
  simpa only [hΛa, dite_eq_left hs.1, lrstSliceRead, RegularChart.chartValue,
    thm1569ChartKernel] using hsl

/-! ## The glue -/

variable (E) in
/-- **(c3) `Thm1569ChartSlicePotentialC2Statement`** over (p1). See the module docstring. -/
theorem thm1569ChartSlicePotentialC2_of_children
    (hk : Thm1569ChartSliceKernelC2Statement.{u} E) :
    Thm1569ChartSlicePotentialC2Statement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa c' hc' K hKt hK _
  have hR : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ r ∈ R.times, r < t := by
    intro t ht
    rw [hR] at ht ⊢
    exact ⟨t - 1, show t - 1 ≤ 0 by linarith [show t ≤ 0 from ht], by linarith⟩
  have hsx : s < (x₀.time : ℝ) := by rw [hx₀]; exact hsa.2
  have hker := thm1569ChartKernel_contMDiff hIo hIl x₀ c hs hsx
  have hpos := thm1569ChartKernel_pos R hIo hIl x₀ c hs hsx
  have hstar : ∀ y : c.Carrier,
      c.toSpaceTime (y, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat := fun y =>
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat
      (c.isRegularPoint (y, ⟨s, hs.1⟩) hs.2) hsa
  -- the row kernel window
  have hks : ∀ k, M ≤ k →
      splittingStart (Z (φ k)).T (Z (φ k)).tolerance 1 ≤ (Z (φ k)).T + s := by
    intro k hk
    have h1 := hlt (k - M)
    rw [Nat.sub_add_cancel hk, LimitRow.shiftStart_eq] at h1
    linarith [hsa.1]
  refine ⟨fun q _ => (thm1569ChartPotential_contMDiff hs.1 hker hpos).contMDiffAt,
    eventually_atTop.2 ⟨M, fun k hk => kernelPotential_contMDiff (Z (φ k)).heatKernel
      (hks k hk) (by linarith [hsa.2]) le_rfl _⟩, ?_⟩
  -- smoothness of `K(x₀; ·)` in the chart
  have hsymm : ∀ y ∈ c'.target, ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm y :=
    fun y hy => (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc')).contMDiffAt (c'.open_target.mem_nhds hy)
  have hvs : ContDiffOn ℝ ∞ (fun y => thm1569ChartKernel R.flow x₀ c hs.1 (c'.symm y))
      c'.target := fun y hy =>
    (contMDiffAt_iff_contDiffAt.1 ((hker (c'.symm y)).comp y (hsymm y hy))).contDiffWithinAt
  -- smoothness of the row kernel reads
  have hcont : Continuous fun z : c.Carrier => c.toSpaceTime (z, ⟨s, hs.1⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hrow : ∀ i, M ≤ i → ∀ y ∈ c'.target,
      c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩) ∈ D.domain i →
      ContDiffAt ℝ ∞ (fun y => (Z (φ i)).K (Z (φ i)).p (Z (φ i)).T
        (D.map i (c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩))) ((Z (φ i)).T + s)) y := by
    intro i hi y hy hdom
    have hO : IsOpen {z : c.Carrier | c.toSpaceTime (z, ⟨s, hs.1⟩) ∈ D.domain i} :=
      (D.domain_open i).preimage hcont
    have hFat : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞
        (fun z => D.map i (c.toSpaceTime (z, ⟨s, hs.1⟩))) (c'.symm y) :=
      (D.slice_smooth c i s hs.1).contMDiffAt (hO.mem_nhds hdom)
    have hKs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : (Z (φ i)).M =>
        (Z (φ i)).K (Z (φ i)).p (Z (φ i)).T x ((Z (φ i)).T + s)) :=
      ((Z (φ i)).heatKernel.smooth.contMDiff_spatial (hks i hi)
        (by linarith [hsa.2]) le_rfl).comp (contMDiff_const.prodMk contMDiff_id)
    exact contMDiffAt_iff_contDiffAt.1 ((hKs.contMDiffAt.comp _ hFat).comp y (hsymm y hy))
  -- the convergence on `K`
  obtain ⟨L, hL, hKL, hLt⟩ := exists_compact_between hK c'.open_target hKt
  have hVt : interior L ⊆ c'.target := interior_subset.trans hLt
  have hdomL : ∀ᶠ i in atTop, ∀ y ∈ L, c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩) ∈ D.domain i := by
    have hc2 : ContinuousOn (fun y => c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩)) L :=
      hcont.comp_continuousOn (c'.continuousOn_symm.mono hLt)
    filter_upwards [D.exhausts _ (hL.image_of_continuousOn hc2) (by
      rintro _ ⟨z, -, rfl⟩
      exact hstar _)] with i hi y hy
    exact hi ⟨y, hy, rfl⟩
  have hsm : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun y => (Z (φ i)).K (Z (φ i)).p (Z (φ i)).T
      (D.map i (c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩))) ((Z (φ i)).T + s)) (interior L) := by
    filter_upwards [hdomL, eventually_ge_atTop M] with i hi hiM
    exact fun y hy => (hrow i hiM y (hVt hy) (hi y (interior_subset hy))).contDiffWithinAt
  have hconvV : MapCInfConvergenceOnCompacts (interior L)
      (fun i y => (Z (φ i)).K (Z (φ i)).p (Z (φ i)).T
        (D.map i (c.toSpaceTime (c'.symm y, ⟨s, hs.1⟩))) ((Z (φ i)).T + s))
      (fun y => thm1569ChartKernel R.flow x₀ c hs.1 (c'.symm y)) := fun K' hK' hK'V =>
    hk Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa c' hc' K' hK'
      (hK'V.trans hVt)
  have hfinal := mapCInfConvergenceOnCompacts_neg_log_sub_const isOpen_interior hconvV hsm
    (hvs.mono hVt) (fun y _ => hpos _)
    (tendsto_const_nhds (x := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - s))))
    K hK hKL 2
  have hfun : ∀ i z, kernelPotential (Z (φ i)).S.base.metric (Z (φ i)).K ((Z (φ i)).T + s)
      (Z (φ i)).T (Z (φ i)).p (D.map i (c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩))) =
      -Real.log ((Z (φ i)).K (Z (φ i)).p (Z (φ i)).T
        (D.map i (c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩))) ((Z (φ i)).T + s)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - s)) := by
    intro i z
    simp only [kernelPotential]
    rw [show (Z (φ i)).T - ((Z (φ i)).T + s) = 0 - s by ring]
  have hlim : ∀ z, thm1569Potential R.flow (Module.finrank ℝ E) x₀
      (c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩)) =
      -Real.log (thm1569ChartKernel R.flow x₀ c hs.1 (c'.symm z)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - s)) := by
    intro z
    simp only [thm1569Potential, thm1569ChartKernel, RegularChart.toSpaceTime_time, hx₀]
  simp only [hfun, hlim]
  exact hfinal

variable (E) in
/-- **(c3) `Thm1569ChartSlicePotentialC2Statement`** over (w1). -/
theorem thm1569ChartSlicePotentialC2_of_densityLimit
    (hw1 : Thm1569ChartSliceDensityLimitStatement.{u} E) :
    Thm1569ChartSlicePotentialC2Statement.{u} E :=
  thm1569ChartSlicePotentialC2_of_children E (thm1569ChartSliceKernelC2_of_densityLimit E hw1)

end RicciFlow.Bamler.Structure
