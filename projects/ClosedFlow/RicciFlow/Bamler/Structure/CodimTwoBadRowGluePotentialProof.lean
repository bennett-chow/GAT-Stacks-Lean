/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceAlongProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTailChildren
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsDensityEqProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Analysis.Calculus.Compactness.SliceLimitHelpers
import RicciFlow.Analysis.Calculus.Compactness.NegLogSubConst
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! # The bad-row glue potential, along any subsequence (Lane C)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

* `limitRowGlueSliceKernel_tendsto`: for glued maps `D` along any `κ` on a window `(w, 0)` and a
  regular chart `φc` with `-a ∈ (w, 0)` relatively interior to its times, whose slice points at
  `-a` lie in `ℛ*`, the row kernels `Kᵢ(pᵢ, Tᵢ; ψᵢ(φc(c'⁻¹ ·, -a)), Tᵢ - a)` converge to
  `v^∞(φc(c'⁻¹ ·, -a))` in `C^∞` on compacta of `c'.target`. This is the limit-row port of
  `rowSliceGluePotentialSliceDensityGen`: `density_joint` restricted to the affine slice
  `σ = -a` (`mapCPConvergenceOn_affine_slice`), with `D.densityLimit = v^∞` on `ℛ*`
  (`limitRowAlongWholeTestsDensityEq`).
* `codimTwoBadRowGluePotentialAlong : CodimTwoBadRowGluePotentialAlongStatement E n`: the
  kernel potentials `-log K - (n/2) log(4πa)` converge to `f∞ = -log((4πa)^{n/2} v^∞)`
  (`mapCInfConvergenceOnCompacts_neg_log_sub_const`, `v^∞ > 0` on `ℛ*`), transported to the
  atlas charts of `ℛ_{-a}` through a fixed linear isometry.
* `codimTwoBadRowGluePotential : CodimTwoBadRowGluePotentialStatement E n`: the case `κ = id`,
  with `f = f∞` (smooth by `contMDiff_rowSliceGlueLimitPotentialGen`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Compactness
open RicciFlow.Bamler.Structure.ChartScalar RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart region over an open set of space-time is open. -/
private theorem cbgp_isOpen_region₀ {I : Set ℝ} {F : MetricFlow.{u} I}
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

open scoped Classical in
/-- **The row kernels on the slice at `-a` converge to `v^∞`**, for glued maps along any `κ`.
See the module docstring. -/
theorem limitRowGlueSliceKernel_tendsto [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {w : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < w)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)} {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ)
    {a : ℝ} (ha : 0 < a) (hwa : w < -a) (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes)
    {c' : OpenPartialHomeomorph φc.Carrier (EuclideanSpace ℝ (Fin φc.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier)
    (hmem : ∀ y ∈ c'.target, φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈
      limitRowStar Z φ R C M w hI hIn hcompat) :
    MapCInfConvergenceOnCompacts c'.target
      (fun i y => (Z (φ (κ i))).K (Z (φ (κ i))).p (Z (φ (κ i))).T
        (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) ((Z (φ (κ i))).T + -a))
      (fun y => limitRowStarDensity R hZ.2.1 (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) := by
  have hR : R.times = Iic 0 := hZ.2.1
  -- the times near `-a`
  have hmem0 : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hint : -a ∈ interior φc.times ∩ Ioo w 0 :=
    ⟨RegularChart.mem_interior_times_of_mem_openTimes φc
        (by rw [hR]; exact ordConnected_Iic)
        (hmem0 (-a - 1) (by linarith)) (hmem0 0 le_rfl) (by linarith) (by linarith) ht,
      hwa, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) _ hint
  have hin : ∀ r : ℝ, |r - -a| < ε → r ∈ interior φc.times ∩ Ioo w 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hopen : ∀ r : ℝ, |r - -a| < ε → r ∈ φc.openTimes := fun r hr =>
    ⟨interior_subset (hin r hr).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
  have hJr : ∀ r : ℝ, |r - -a| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
    ⟨hmem0 r (hin r hr).2.2.le, (hin r hr).2.2⟩
  have e1 : |(-a - ε / 2) - -a| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have e2 : |(-a + ε / 2) - -a| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have e3 : |(-a + 3 * ε / 4) - -a| < ε := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) φc
    (-a - ε / 2) (-a + ε / 2) (hJr _ e1) (hopen _ e1) (hJr _ e2) (hopen _ e2)
    ⟨-a + 3 * ε / 4, hJr _ e3, hopen _ e3, by linarith⟩ (by linarith)
  -- the compact and the index `N`
  intro K hK hKt p
  have hcont : Continuous fun z : φc.Carrier => φc.toSpaceTime (z, ⟨-a, ht.1⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hLc : IsCompact ((fun y => φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)) '' K) :=
    hK.image_of_continuousOn (hcont.comp_continuousOn (c'.continuousOn_symm.mono hKt))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (D.exhausts _ hLc (by
    rintro _ ⟨z, hz, rfl⟩
    exact hmem z (hKt hz)))
  have hLN : ∀ y ∈ K, φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈ D.domain (max N₀ M) :=
    fun y hy => hN₀ (max N₀ M) (le_max_left _ _) ⟨y, hy, rfl⟩
  -- the open chart region `O`
  have hOopen : IsOpen (lrstChartRegion₀ φc c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin φc.dim) | |q.1 - -a| < ε / 2}) :=
    (cbgp_isOpen_region₀ φc c' (D.domain_open _)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  set O := lrstChartRegion₀ φc c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin φc.dim) | |q.1 - -a| < ε / 2}
  have hOreg : ∀ j, max N₀ M ≤ j → O ⊆ lrstChartRegion₀ φc c' (D.domain j) :=
    fun j hj q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono hj (hq.1.2.2 h)⟩
  have hOS : O ⊆ lrstChartRegion₀ φc c' (limitRowStar Z φ R C M w hI hIn hcompat) :=
    fun q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset _ (hq.1.2.2 h)⟩
  have hOt2 : ∀ q ∈ O, |q.1 - -a| < ε / 2 := fun q hq => hq.2
  have hOt : ∀ q ∈ O, |q.1 - -a| < ε := fun q hq => (hOt2 q hq).trans (by linarith)
  -- smoothness of the joint kernel reads on `O`
  have hFsm : ∀ j, max N₀ M ≤ j → ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => if h : q.1 ∈ φc.times then
        (Z (φ (κ j))).K (Z (φ (κ j))).p (Z (φ (κ j))).T
          (lrstSliceRead (D.map j) φc c' q.1 h q.2) ((Z (φ (κ j))).T + q.1)
      else 0) O := by
    intro j hj
    have hMj : M ≤ κ j := (le_max_right N₀ M).trans (hj.trans (hκ.id_le j))
    have hks : splittingStart (Z (φ (κ j))).T (Z (φ (κ j))).tolerance 1 - (Z (φ (κ j))).T
        < w := by
      have h1 := hlt (κ j - M)
      rw [Nat.sub_add_cancel hMj, LimitRow.shiftStart_eq] at h1
      exact h1
    have hJ := (D.joint_smooth φc j c' hc').mono (hOreg j hj)
    have hT : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => (Z (φ (κ j))).T + q.1) O :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn
    have hG := (Z (φ (κ j))).heatKernel.smooth.contMDiffOn_earlier le_rfl (Z (φ (κ j))).p
    have hcomp := hG.comp (hT.prodMk hJ) fun q hq => by
      have h2 := (hin q.1 (hOt q hq)).2
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · change splittingStart (Z (φ (κ j))).T (Z (φ (κ j))).tolerance 1 <
          (Z (φ (κ j))).T + q.1
        linarith [h2.1]
      · change (Z (φ (κ j))).T + q.1 < (Z (φ (κ j))).T
        linarith [h2.2]
    refine contMDiffOn_iff_contDiffOn.1 (hcomp.congr fun q hq => ?_)
    have h1 : q.1 ∈ φc.times := interior_subset hq.1.1
    simp only [Function.comp_apply, lrstRead, dite_eq_left h1]
  -- smoothness of `v^∞` on `O`
  have hsymm : ContMDiffOn (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hG₀ : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      lrstChartFun φc (limitRowStarDensity R hR) q.1 (c'.symm q.2)) O := by
    have hk : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim))
        (𝓘(ℝ, ℝ).prod (𝓡 φc.dim)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => (q.1, c'.symm q.2)) O :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.1.2.1)
    have h2 := hheat.jointSmooth.comp hk fun q hq => by
      have h3 := abs_sub_lt_iff.1 (hOt2 q hq)
      exact ⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, mem_univ _⟩
    exact contMDiffOn_iff_contDiffOn.1 h2
  -- `D.densityLimit = v^∞` on `O`
  have hid : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      lrstChartFun φc D.densityLimit q.1 (c'.symm q.2))
      (fun q => lrstChartFun φc (limitRowStarDensity R hR) q.1 (c'.symm q.2)) O := by
    intro q hq
    have h1 : q.1 ∈ φc.times := interior_subset hq.1.1
    simp only [lrstChartFun, dite_eq_left h1]
    exact limitRowAlongWholeTestsDensityEq Y Z htol φ R C hZ w M hlt hS hI hIn hcompat κ hκ D
      _ ((hOS hq).2.2 h1)
  -- restriction to the slice `σ = -a`
  have hSO : ({-a} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim))) ⊆ O := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    rw [mem_singleton_iff] at hr
    subst hr
    refine ⟨⟨hint.1, hKt hy, fun _ => hLN y hy⟩, ?_⟩
    change |(-a) - -a| < ε / 2
    rw [sub_self, abs_zero]
    exact half_pos hε
  have hcp := D.density_joint φc c' hc' _ (isCompact_singleton.prod hK) (hSO.trans hOS) p
  have hcp' := MapCPConvergenceOn.shift
    (mapCPConvergenceOn_congr_limit hOopen hSO hid hcp) (max N₀ M)
  let Λ : EuclideanSpace ℝ (Fin φc.dim) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin φc.dim) :=
    ContinuousLinearMap.inr ℝ ℝ _
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Λ, Prod.norm_def]
  have hΛa : ∀ y, Λ y + ((-a : ℝ), (0 : EuclideanSpace ℝ (Fin φc.dim))) = (-a, y) :=
    fun y => by simp [Λ]
  have hD : ∀ y ∈ K, Λ y + ((-a : ℝ), (0 : EuclideanSpace ℝ (Fin φc.dim))) ∈
      ({-a} ×ˢ K : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim))) ∩ O := fun y hy => by
    rw [hΛa]
    exact ⟨⟨rfl, hy⟩, hSO ⟨rfl, hy⟩⟩
  have hsl := mapCPConvergenceOn_affine_slice hOopen
    (fun j => (hFsm (j + max N₀ M) (by omega)).of_le (by exact_mod_cast le_top))
    (hG₀.of_le (by exact_mod_cast le_top)) Λ hΛ _ hD hcp'
  refine mapCPConvergenceOn_of_shift (max N₀ M) ?_
  simpa only [hΛa, dite_eq_left ht.1, lrstSliceRead, lrstChartFun] using hsl

/-! ## The potentials in regular charts and in the atlas of `ℛ_{-a}` -/

/-- **The glue potential along any subsequence** (`CodimTwoBadRowGluePotentialAlongStatement`).
See the module docstring. -/
theorem codimTwoBadRowGluePotentialAlong {n : ℕ} :
    CodimTwoBadRowGluePotentialAlongStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat κ hκ D hmem
  have hZ : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have hR : R.times = Iic 0 := hRC.2.1
  have ha0 : 0 < a := by linarith [ha.1]
  have h4 : 0 < 4 * Real.pi * a := by positivity
  have hregchart : ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes) (hn : φc.dim = n)
      (c' : OpenPartialHomeomorph φc.Carrier (EuclideanSpace ℝ (Fin φc.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier →
      MapCInfConvergenceOnCompacts c'.target
        (fun i y => (X (φ (κ i))).potential ((X (φ (κ i))).T - a)
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))))
        (fun y => rowSliceGlueLimitPotentialGen R hR a n
          (φc.toSliceManifold ht hn (c'.symm y))) := by
    intro φc ht hn c' hc'
    have hmem' : ∀ y, φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈
        limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat := fun y =>
      hmem (φc.toSliceManifold ht hn (c'.symm y))
    have hSD := limitRowGlueSliceKernel_tendsto (Z := fun i => (X i).toLimitRow) htol hZ hlt
      hS hκ D ha0 hwa φc ht hc' (fun y _ => hmem' y)
    have hpos : ∀ y : EuclideanSpace ℝ (Fin φc.dim),
        0 < limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)) := fun y =>
      limitRowStarDensityPos Y (fun i => (X i).toLimitRow) htol φ R C hZ w M hlt hS hI hIn
        hcompat _ (hmem' y)
    -- smoothness of `v^∞` on the chart slice
    have hsymm : ∀ y ∈ c'.target, ContMDiffAt (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm y :=
      fun y hy => (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hc')).contMDiffAt (c'.open_target.mem_nhds hy)
    have hvs : ContDiffOn ℝ ∞
        (fun y => limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)))
        c'.target := by
      have hmem0 : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
      have hint : -a ∈ interior φc.times ∩ Iio 0 :=
        ⟨RegularChart.mem_interior_times_of_mem_openTimes φc
          (by rw [hR]; exact ordConnected_Iic)
          (hmem0 (-a - 1) (by linarith)) (hmem0 0 le_rfl) (by linarith) (by linarith) ht,
          by simp only [mem_Iio]; linarith⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Iio) _ hint
      have hin : ∀ r : ℝ, |r - -a| < ε → r ∈ interior φc.times ∩ Iio 0 := fun r hr =>
        hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
      have hopen : ∀ r : ℝ, |r - -a| < ε → r ∈ φc.openTimes := fun r hr =>
        ⟨interior_subset (hin r hr).1,
          mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
      have hJ : ∀ r : ℝ, |r - -a| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
        ⟨hmem0 r (hin r hr).2.le, (hin r hr).2⟩
      have h0 : |(-a) - -a| < ε := by rw [sub_self, abs_zero]; exact hε
      have h3 : |(-a + ε / 2) - -a| < ε := by
        rw [show (-a + ε / 2) - -a = ε / 2 by ring, abs_of_pos (half_pos hε)]
        linarith
      have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
        (J := R.times ∩ Iio 0) inter_subset_left
        (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
        (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) φc
        (-a) (-a) (hJ _ h0) ht (hJ _ h0) ht ⟨-a + ε / 2, hJ _ h3, hopen _ h3, by linarith⟩
        le_rfl
      have hs := hheat.sliceSmooth (-a) ⟨le_rfl, le_rfl⟩
      intro y hy
      have h2 : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, ℝ) ∞
          (fun z : φc.Carrier => limitRowStarDensity R hR (φc.toSpaceTime (z, ⟨-a, ht.1⟩)))
          (c'.symm y) :=
        (hs (c'.symm y)).congr_of_eventuallyEq (Eventually.of_forall fun p => by
          beta_reduce
          rw [dite_eq_left ht.1]
          rfl)
      exact (contMDiffAt_iff_contDiffAt.1 (h2.comp y (hsymm y hy))).contDiffWithinAt
    -- smoothness of the row kernel reads at `Tᵢ - a`
    have hcont : Continuous fun z : φc.Carrier => φc.toSpaceTime (z, ⟨-a, ht.1⟩) :=
      φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
    have hker : ∀ i, M ≤ κ i → ∀ y ∈ c'.target,
        φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈ D.domain i →
        ContDiffAt ℝ ∞ (fun y => (X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) ((X (φ (κ i))).T + -a)) y := by
      intro i hi y hy hdom
      have hO : IsOpen {z : φc.Carrier | φc.toSpaceTime (z, ⟨-a, ht.1⟩) ∈ D.domain i} :=
        (D.domain_open i).preimage hcont
      have hFat : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞
          (fun z => D.map i (φc.toSpaceTime (z, ⟨-a, ht.1⟩))) (c'.symm y) :=
        (D.slice_smooth φc i (-a) ht.1).contMDiffAt (hO.mem_nhds hdom)
      have hks : splittingStart (X (φ (κ i))).toLimitRow.T (X (φ (κ i))).toLimitRow.tolerance 1
          ≤ (X (φ (κ i))).toLimitRow.T + -a := by
        have h1 := hlt (κ i - M)
        rw [Nat.sub_add_cancel hi, LimitRow.shiftStart_eq] at h1
        linarith
      have hK : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : (X (φ (κ i))).toLimitRow.M =>
          (X (φ (κ i))).toLimitRow.K (X (φ (κ i))).toLimitRow.p (X (φ (κ i))).toLimitRow.T x
            ((X (φ (κ i))).toLimitRow.T + -a)) :=
        ((X (φ (κ i))).toLimitRow.heatKernel.smooth.contMDiff_spatial hks
          (by linarith) le_rfl).comp (contMDiff_const.prodMk contMDiff_id)
      exact contMDiffAt_iff_contDiffAt.1 ((hK.contMDiffAt.comp _ hFat).comp y (hsymm y hy))
    -- the convergence on a compact
    intro K hK hKc p
    obtain ⟨L, hL, hKL, hLt⟩ := exists_compact_between hK c'.open_target hKc
    have hVt : interior L ⊆ c'.target := interior_subset.trans hLt
    have hdomL : ∀ᶠ i in atTop, ∀ y ∈ L,
        φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈ D.domain i := by
      have hc2 : ContinuousOn (fun y => φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)) L :=
        hcont.comp_continuousOn (c'.continuousOn_symm.mono hLt)
      filter_upwards [D.exhausts _ (hL.image_of_continuousOn hc2) (by
        rintro _ ⟨z, -, rfl⟩
        exact hmem' z)] with i hi y hy
      exact hi ⟨y, hy, rfl⟩
    have hκM : ∀ᶠ i in atTop, M ≤ κ i := hκ.tendsto_atTop.eventually (eventually_ge_atTop M)
    have hsm : ∀ᶠ i in atTop,
        ContDiffOn ℝ ∞ (fun y => (X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) ((X (φ (κ i))).T + -a))
          (interior L) := by
      filter_upwards [hdomL, hκM] with i hi hiM
      exact fun y hy => (hker i hiM y (hVt hy) (hi y (interior_subset hy))).contDiffWithinAt
    have hconvV : MapCInfConvergenceOnCompacts (interior L)
        (fun i y => (X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) ((X (φ (κ i))).T + -a))
        (fun y => limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) :=
      fun K' hK' hK'V => hSD K' hK' (hK'V.trans hVt)
    have hfinal := mapCInfConvergenceOnCompacts_neg_log_sub_const isOpen_interior hconvV
      hsm (hvs.mono hVt) (fun y _ => hpos y)
      (tendsto_const_nhds (x := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a)))
      K hK hKL p
    have hfun : (fun i y => (X (φ (κ i))).potential ((X (φ (κ i))).T - a)
        (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩)))) = fun i y =>
        -Real.log ((X (φ (κ i))).K (X (φ (κ i))).p (X (φ (κ i))).T
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) ((X (φ (κ i))).T + -a)) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a) := by
      funext i y
      have e2 : (X (φ (κ i))).T - ((X (φ (κ i))).T - a) = a := by ring
      have e1 : (X (φ (κ i))).T - a = (X (φ (κ i))).T + -a := sub_eq_add_neg _ _
      simp only [CodimTwoBadRowGen.potential, kernelPotential]
      rw [e2, e1]
    have hlimf : (fun y => rowSliceGlueLimitPotentialGen R hR a n
        (φc.toSliceManifold ht hn (c'.symm y))) = fun y =>
        -Real.log (limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a) := by
      funext y
      have hp : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos h4 _
      change -Real.log ((4 * Real.pi * a) ^ ((n : ℝ) / 2) *
        limitRowStarDensity R hR (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) = _
      rw [Real.log_mul hp.ne' (hpos y).ne', Real.log_rpow h4, hdim]
      ring
    rw [hfun, hlimf]
    exact hfinal
  -- transport to the atlas charts of `ℛ_{-a}`
  rintro c ⟨φc, ht, hn, a0, rfl⟩ K hK hKc p
  set c₀ := chartAt (EuclideanSpace ℝ (Fin φc.dim)) a0
  set L := (SliceManifold.euclideanCast hn).symm
  have hK' : L '' K ⊆ c₀.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (sliceManifoldChart_symm_eqGen φc ht hn a0 (hKc hz)).1
  have h1 := MapCPConvergenceOn.comp_linearIsometryEquivGen L (K := K)
    (hregchart φc ht hn c₀ (chart_mem_atlas _ a0) (L '' K) (hK.image L.continuous) hK' p)
  refine h1.congr (φc.sliceManifoldChart ht hn a0).open_target hKc ?_ ?_
  · intro i z hz
    simp only
    rw [(sliceManifoldChart_symm_eqGen φc ht hn a0 hz).2]
    rfl
  · intro z hz
    simp only
    rw [(sliceManifoldChart_symm_eqGen φc ht hn a0 hz).2]

/-- **The glue potential** (`CodimTwoBadRowGluePotentialStatement`): the case `κ = id` of
`codimTwoBadRowGluePotentialAlong`, with `f = f∞`. -/
theorem codimTwoBadRowGluePotential {n : ℕ} : CodimTwoBadRowGluePotentialStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat D hmem
  have hZ : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have ha0 : 0 < a := by linarith [ha.1]
  have hpos : ∀ z, 0 < limitRowStarDensity R hRC.2.1 (sliceInclusionGen R.flow (-a) n z) :=
    fun z => limitRowStarDensityPos Y (fun i => (X i).toLimitRow) htol φ R C hZ w M hlt hS hI
      hIn hcompat _ (hmem z)
  exact ⟨rowSliceGlueLimitPotentialGen R hRC.2.1 a n,
    contMDiff_rowSliceGlueLimitPotentialGen R hRC.2.1 ha0 n hpos,
    codimTwoBadRowGluePotentialAlong hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat
      id strictMono_id D hmem⟩

end RicciFlow.Bamler.Structure
