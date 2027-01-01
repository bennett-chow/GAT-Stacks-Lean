/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenter
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! # Transfer of the density through the centre-of-mass reparametrizations

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a), density line); Hamilton 1995, §4.

`limitRowGlueCenterDensity` proves `LimitRowGlueCenterDensityStatement E`. Fix a regular chart
`c`, an atlas chart `c'` of its carrier and a compact `Q` of chart coordinates over `W_α`.
Choose an open `O ⊇ Q` with compact closure in the chart region `Ω` over `W_α`, and a
`δ`-thickening `V` of `closure O` still in `Ω`. For large `k`:

* the chart read `θ_k` of `Θ^α_k` is smooth on `closure O` and `δ/2`-close to `Prod.snd`
  (`reparam_joint_smooth`, `reparam_joint`), so `B_k(σ, z) = (σ, θ_k(σ, z))` maps `O` into `V`;
* `Θ^α_k` keeps the chart points of `closure O` over `c'.source` (`reparam_tendsto`), so
  `ψ_k(c(c'⁻¹ z, σ)) = ψ^α_k(c(c'⁻¹ θ_k(σ, z), σ))` there (`reparam_eq`); hence the density read
  of `ψ_k` is that of `ψ^α_k` composed with `B_k`;
* the density read `(σ, z) ↦ K_k(p_k, T_k; ψ^α_k(c(c'⁻¹ z, σ)), T_k + σ)` of `ψ^α_k` is smooth
  on `V` (`eventually_joint_smooth` of the atlas and the smoothness of the row kernel before the
  pole time, `σ ∈ (a, 0)` and `shiftStart < a`).

The limit read of `v^∞` is smooth on `Ω` (`isConjugateHeatOn_regularPartConjugateDensity`), and
`MapCInfConvergenceOnCompacts.comp` composes the convergence `B_k → id` with the field
`density_joint` of the atlas, after dropping a finite prefix.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Chart reads -/

section ChartRead

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The chart region over an open set of space-time is open. -/
theorem lrgcd_isOpen_region (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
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

/-- Where `Θ` maps a chart point to a chart point at the same time, the chart read of `Θ` is
the chart coordinate of that point. -/
theorem lrgcd_read_eq_of_eq (Θ : F.SpaceTime → F.SpaceTime) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {s : ℝ}
    (hs : s ∈ c.times) {z : EuclideanSpace ℝ (Fin c.dim)} {y : c.Carrier}
    (h : Θ (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)) = c.toSpaceTime (y, ⟨s, hs⟩)) :
    lrgcRead Θ c c' (s, z) = c' y := by
  simp only [lrgcRead, hs, ↓reduceDIte, h, lrgcChartInv_toSpaceTime]

end ChartRead

/-! ## Smoothness of the two density reads -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The kernel from a fixed later point is smooth** in the earlier space-time variable
`(s, y)` at every `a < s₀ < b`. -/
theorem lrgcd_kernel_contMDiffAt {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {K : KernelFunction M} {a b : ℝ}
    (hK : KernelSmoothOn (I := 𝓘(ℝ, E)) K a b) (x : M) {s₀ : ℝ} (y₀ : M) (has : a < s₀)
    (hsb : s₀ < b) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => K x b q.2 q.1) (s₀, y₀) := by
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) ∞
      (fun q : ℝ × M => ((b, x), q)) := contMDiff_const.prodMk contMDiff_id
  obtain ⟨U, hU, G, hG, hEq⟩ := hK ((b, x), (s₀, y₀)) ⟨has.le, hsb, le_rfl⟩
  have hcomp := (hG.contMDiffAt hU).comp (s₀, y₀) hι.contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually_mem (Ioo_mem_nhds has hsb),
    hι.continuous.continuousAt.preimage_mem_nhds hU] with q hq hqU
  exact (hEq ⟨hqU, hq.1.le, hq.2, le_rfl⟩).symm

open scoped Classical in
/-- **The chart read of `v^∞` is smooth** at chart coordinates with interior chart time `< 0`. -/
theorem lrgcd_limit_contDiffAt (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {s : ℝ} {z : EuclideanSpace ℝ (Fin c.dim)} (hs : s ∈ interior c.times) (hs0 : s < 0)
    (hz : z ∈ c'.target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2)) (s, z) := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hsi : s ∈ interior c.times ∩ Iio 0 := ⟨hs, hs0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Iio) _ hsi
  have hin : ∀ r : ℝ, |r - s| < ε → r ∈ interior c.times ∩ Iio 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hopen : ∀ r : ℝ, |r - s| < ε → r ∈ c.openTimes := fun r hr =>
    ⟨interior_subset (hin r hr).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
  have hJ : ∀ r : ℝ, |r - s| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
    ⟨hmem r (hin r hr).2.le, (hin r hr).2⟩
  have h1 : |(s - ε / 2) - s| < ε := by
    rw [show (s - ε / 2) - s = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have h2 : |(s + ε / 4) - s| < ε := by
    rw [show (s + ε / 4) - s = ε / 4 by ring, abs_of_pos (by linarith)]
    linarith
  have h3 : |(s + ε / 2) - s| < ε := by
    rw [show (s + ε / 2) - s = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) c
    (s - ε / 2) (s + ε / 4) (hJ _ h1) (hopen _ h1) (hJ _ h2) (hopen _ h2)
    ⟨s + ε / 2, hJ _ h3, hopen _ h3, by linarith⟩ (by linarith)
  have hv := hheat.jointSmooth.contMDiffAt (x := (s, c'.symm z))
    (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem)
  have hι : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2)) (s, z) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hz).comp
        (s, z) contDiff_snd.contMDiff.contMDiffAt)
  exact contMDiffAt_iff_contDiffAt.1 (hv.comp (s, z) hι)

/-! ## The transfer -/

open scoped Classical in
/-- **Transfer of the density** (`LimitRowGlueCenterDensityStatement E`). See the module
docstring. -/
theorem limitRowGlueCenterDensity : LimitRowGlueCenterDensityStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D α c c' hc'
  have hR : R.times = Iic 0 := hZ.2.1
  have hΩ : IsOpen (lrstChartRegion₀ c c' (A.dom α)) := lrgcd_isOpen_region c c' (A.dom_open α)
  set fD : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ := fun k q =>
    if h : q.1 ∈ c.times then
      (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
        (lrstSliceRead (D.map k) c c' q.1 h q.2) ((Z (φ (κ k))).T + q.1)
    else 0 with hfDdef
  set fA : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ := fun k q =>
    if h : q.1 ∈ c.times then
      (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
        (lrstSliceRead (A.map α k) c c' q.1 h q.2) ((Z (φ (κ k))).T + q.1)
    else 0 with hfAdef
  set finf : ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ := fun q =>
    lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2) with hfinfdef
  have hAd : MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α)) fA finf :=
    A.density_joint α c c' hc'
  intro Q hQ hQΩ p
  rcases Q.eq_empty_or_nonempty with hQe | ⟨q0, hq0⟩
  · intro ε hε
    exact ⟨0, fun k _ r _ x hx => by rw [hQe] at hx; exact absurd hx (by simp)⟩
  -- the chart point read
  set d : R.flow.SpaceTime :=
    c.toSpaceTime (c'.symm q0.2, ⟨q0.1, interior_subset (hQΩ hq0).1⟩) with hddef
  set P := lrstRead (fun x : R.flow.SpaceTime => x) d c c' with hPdef
  have hPc : ContinuousOn P {q | q.1 ∈ c.times ∧ q.2 ∈ c'.target} :=
    continuousOn_lrstRead_id c c' d
  have hPmem : ∀ q ∈ lrstChartRegion₀ c c' (A.dom α), P q ∈ A.dom α := fun q hq =>
    ((mem_lrstChartRegion₀_iff c c' d _ q).1 hq).2.2
  have hΩsub : lrstChartRegion₀ c c' (A.dom α) ⊆ {q | q.1 ∈ c.times ∧ q.2 ∈ c'.target} :=
    fun q hq => ⟨interior_subset hq.1, hq.2.1⟩
  have hPeq : ∀ q : ℝ × EuclideanSpace ℝ (Fin c.dim), ∀ h : q.1 ∈ c.times,
      P q = c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) := fun q h => lrstRead_id_of_mem c c' d h
  have hneg : ∀ q ∈ lrstChartRegion₀ c c' (A.dom α), q.1 ∈ Ioo a 0 := by
    intro q hq
    have h := (A.dom_subset α (hq.2.2 (interior_subset hq.1))).1
    simpa only [RegularChart.toSpaceTime_time] using h
  -- the open set `O`, its thickening `V` and their chart points
  obtain ⟨O, hO, hQO, hOΩ, hOc⟩ := exists_open_between_and_isCompact_closure hQ hΩ hQΩ
  obtain ⟨δ, hδ, hδΩ⟩ := hOc.exists_cthickening_subset_open hΩ hOΩ
  have hVΩ : thickening δ (closure O) ⊆ lrstChartRegion₀ c c' (A.dom α) :=
    (thickening_subset_cthickening δ _).trans hδΩ
  have hKc : IsCompact (P '' cthickening δ (closure O)) :=
    hOc.cthickening.image_of_continuousOn (hPc.mono (hδΩ.trans hΩsub))
  have hKcW : P '' cthickening δ (closure O) ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    exact hPmem q (hδΩ hq)
  have hKO : IsCompact (P '' closure O) :=
    hOc.image_of_continuousOn (hPc.mono (hOΩ.trans hΩsub))
  have hKOW : P '' closure O ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    exact hPmem q (hOΩ hq)
  have hVK : thickening δ (closure O) ⊆
      lrstChartRegion₀ c c' (P '' cthickening δ (closure O)) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hVΩ hq
    exact ⟨h1, h2, fun h => ⟨q, thickening_subset_cthickening δ _ hq, hPeq q h⟩⟩
  -- the chart reads of the reparametrizations
  set θ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim) :=
    fun k => lrgcRead (D.reparam α k) c c' with hθdef
  have hθconv : MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α)) θ Prod.snd :=
    D.reparam_joint α c c' hc'
  have hθsm : ∀ᶠ k in atTop, ∀ q ∈ closure O, ContDiffAt ℝ ∞ (θ k) q :=
    D.reparam_joint_smooth α c c' hc' (closure O) hOc hOΩ
  have hθ0 : ∀ᶠ k in atTop, ∀ q ∈ closure O, ‖θ k q - q.2‖ ≤ δ / 2 := by
    obtain ⟨k0, hk0⟩ := hθconv (closure O) hOc hOΩ 0 (δ / 2) (by positivity)
    filter_upwards [eventually_ge_atTop k0] with k hk q hq
    have h0 := hk0 k hk 0 le_rfl q hq
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    exact h0
  -- honesty of the chart reads: `Θ^α_k` keeps the chart points over `c'.source`
  set N0 : Set R.flow.SpaceTime := c.toSpaceTime '' (c'.source ×ˢ univ) with hN0def
  have hN0o : IsOpen N0 :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (c'.open_source.prod isOpen_univ)
  have hloc : ∀ y ∈ P '' closure O, ∃ N' ∈ 𝓝 y, ∀ᶠ k in atTop, ∀ y' ∈ N',
      D.reparam α k y' ∈ N0 := by
    rintro _ ⟨q, hq, rfl⟩
    have hqt : q.1 ∈ c.times := interior_subset (hOΩ hq).1
    refine D.reparam_tendsto α (P q) (hKOW ⟨q, hq, rfl⟩) N0 (hN0o.mem_nhds ?_)
    rw [hPeq q hqt]
    exact ⟨(c'.symm q.2, ⟨q.1, hqt⟩), ⟨c'.map_target (hOΩ hq).2.1, trivial⟩, rfl⟩
  choose! N' hN' hkN using hloc
  obtain ⟨t, htX, hcov⟩ := hKO.elim_nhds_subcover N' hN'
  have hhon : ∀ᶠ k in atTop, ∀ y ∈ P '' closure O, D.reparam α k y ∈ N0 := by
    filter_upwards [(eventually_all_finset t).2 fun y hy => hkN y (htX y hy)] with k hk y hy
    obtain ⟨y0, hy0, hyy⟩ := mem_iUnion₂.1 (hcov hy)
    exact hk y0 hy0 y hyy
  obtain ⟨K', -, -, hK'⟩ := D.reparam_eq α _ hKO hKOW
  have hid : ∀ᶠ k in atTop, ∀ q ∈ closure O, ∀ h : q.1 ∈ c.times,
      D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) =
        A.map α k (c.toSpaceTime (c'.symm (θ k q), ⟨q.1, h⟩)) := by
    filter_upwards [hK', hhon] with k hk1 hk2
    rintro ⟨s, z⟩ hq hs
    have hPq : P (s, z) = c.toSpaceTime (c'.symm z, ⟨s, hs⟩) := hPeq (s, z) hs
    obtain ⟨⟨y, t'⟩, ⟨hy, -⟩, hyt⟩ := hk2 (P (s, z)) ⟨(s, z), hq, rfl⟩
    rw [hPq] at hyt
    have ht : t' = ⟨s, hs⟩ := by
      apply Subtype.ext
      have h1 := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hyt
      simp only [RegularChart.toSpaceTime_time] at h1
      rw [h1, D.reparam_time]
      rfl
    subst ht
    have hθz : θ k (s, z) = c' y := lrgcd_read_eq_of_eq _ c c' hs hyt.symm
    have hmap := (hk1 (P (s, z)) ⟨(s, z), hq, rfl⟩).2
    rw [hPq] at hmap
    change D.map k (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)) =
      A.map α k (c.toSpaceTime (c'.symm (θ k (s, z)), ⟨s, hs⟩))
    rw [hmap, hθz, c'.left_inv hy, ← hyt]
  -- smoothness of the density reads of the local maps on `V`
  have hfAsm : ∀ᶠ k in atTop, ∀ q ∈ thickening δ (closure O), ContDiffAt ℝ ∞ (fA k) q := by
    filter_upwards [A.eventually_joint_smooth α _ hKc hKcW, eventually_ge_atTop M]
      with k hk hkM q hq
    have hqΩ := hVΩ hq
    have hsw := hneg q hqΩ
    have hΨ : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (A.map α k) (Z (φ (κ k))).p c c') q :=
      (hk c c' hc').contMDiffAt (mem_of_superset (isOpen_thickening.mem_nhds hq) hVK)
    have hlt' := hlt (κ k - M)
    rw [Nat.sub_add_cancel (hkM.trans (hκ.id_le k)), LimitRow.shiftStart_eq] at hlt'
    have hG := lrgcd_kernel_contMDiffAt (Z (φ (κ k))).heatKernel.smooth (Z (φ (κ k))).p
      (lrstRead (A.map α k) (Z (φ (κ k))).p c c' q)
      (show splittingStart (Z (φ (κ k))).T (Z (φ (κ k))).tolerance 1 <
        (Z (φ (κ k))).T + q.1 by linarith [hsw.1])
      (show (Z (φ (κ k))).T + q.1 < (Z (φ (κ k))).T by linarith [hsw.2])
    have hι : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          ((Z (φ (κ k))).T + q'.1, lrstRead (A.map α k) (Z (φ (κ k))).p c c' q')) q :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt.prodMk hΨ
    refine (contMDiffAt_iff_contDiffAt.1 (hG.comp q hι)).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hqΩ] with q' hq'
    have hq't : q'.1 ∈ c.times := interior_subset hq'.1
    simp only [hfAdef, Function.comp_apply, lrstRead, hq't, ↓reduceDIte]
  -- the composite after dropping the first `N` terms
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hθsm.and (hθ0.and (hfAsm.and hid)))
  have hθs : ∀ k, ContDiffOn ℝ ∞ (θ (k + N)) O := fun k q hq =>
    ((hN (k + N) (by omega)).1 q (subset_closure hq)).contDiffWithinAt
  have hθ' : MapCInfConvergenceOnCompacts O (fun k => θ (k + N)) Prod.snd :=
    (mapCInfConvergenceOnCompacts_shift_iff O θ _ N).mpr fun L hL hLO =>
      hθconv L hL (hLO.trans (subset_closure.trans hOΩ))
  have hB : MapCInfConvergenceOnCompacts O
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin c.dim)) => (q.1, θ (k + N) q))
      (fun q => (q.1, q.2)) :=
    mapCInfConvergence_prodMk hO (mapCInfConvergence_const _) hθ'
      (fun _ => contDiffOn_fst) contDiffOn_fst hθs contDiffOn_snd
  have hA' : MapCInfConvergenceOnCompacts (thickening δ (closure O)) (fun k => fA (k + N))
      finf :=
    (mapCInfConvergenceOnCompacts_shift_iff _ fA finf N).mpr fun L hL hLV =>
      hAd L hL (hLV.trans hVΩ)
  have hBc : ∀ k, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, θ (k + N) q)) O := fun k =>
    contDiffOn_fst.prodMk (hθs k)
  have hBinfc : ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, q.2)) O :=
    contDiffOn_fst.prodMk contDiffOn_snd
  have hAc : ∀ k, ContDiffOn ℝ ∞ (fA (k + N)) (thickening δ (closure O)) := fun k q hq =>
    ((hN (k + N) (by omega)).2.2.1 q hq).contDiffWithinAt
  have hAinfc : ContDiffOn ℝ ∞ finf (thickening δ (closure O)) := by
    rintro ⟨s, z⟩ hq
    have hqΩ := hVΩ hq
    exact (lrgcd_limit_contDiffAt R hR c hc' hqΩ.1 (hneg _ hqΩ).2 hqΩ.2.1).contDiffWithinAt
  have hmap : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, q.2)) O
      (thickening δ (closure O)) := fun q hq =>
    self_subset_thickening hδ _ (subset_closure hq)
  have hmapk : ∀ k, MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, θ (k + N) q))
      O (thickening δ (closure O)) := by
    intro k q hq
    rw [mem_thickening_iff]
    refine ⟨q, subset_closure hq, ?_⟩
    have h0 := (hN (k + N) (by omega)).2.1 q (subset_closure hq)
    have hd : dist (q.1, θ (k + N) q) q = max (dist q.1 q.1) (dist (θ (k + N) q) q.2) :=
      Prod.dist_eq
    rw [hd, dist_self, dist_eq_norm]
    exact max_lt hδ (by linarith)
  have hcomp := hB.comp hO isOpen_thickening hA' hBc hBinfc hAc hAinfc hmap hmapk
  have h5 : MapCInfConvergenceOnCompacts O (fun k => fD (k + N)) finf := by
    refine hcomp.congr_eventually hO (Eventually.of_forall fun k => ?_) (fun q _ => rfl)
    rintro ⟨s, z⟩ hq
    have hs : s ∈ c.times := interior_subset (hOΩ (subset_closure hq)).1
    have hidk := (hN (k + N) (by omega)).2.2.2 (s, z) (subset_closure hq) hs
    dsimp only at hidk
    simp only [hfDdef, hfAdef, hs, ↓reduceDIte, lrstSliceRead]
    rw [hidk]
  exact (mapCInfConvergenceOnCompacts_shift_iff O fD finf N).mp h5 Q hQ hQO p

end RicciFlow.Bamler.Structure
