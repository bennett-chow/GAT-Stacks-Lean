/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChartProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Analysis.Calculus.Compactness.SliceLimitHelpers

/-! # The slice density child of the regular-chart slice potential, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGluePotentialSliceDensityGen` proves `RowSliceGluePotentialSliceDensityStatementGen`
(`RowSliceGenGluePotentialChartProof.lean`): `Kᵢ(Fᵢ ·, -a) → v^∞(φ(c'⁻¹ ·, -a))` in `C^∞` on
compacta of `c'.target`, with `Fᵢ = ψᵢ(φ(c'⁻¹ ·, -a))`.

*Proof.* Fix a compact `K ⊆ c'.target` and `N` with `φ(c'⁻¹ K, -a) ⊆ U_N` (`exhausts`). On the
open chart region `O` of `U_N` at times `|σ + a| < ε/2` (inside `(b, 0)` and the interior of the
chart times):

* the joint reads `(σ, y) ↦ Kᵢ(ψᵢ(φ(c'⁻¹ y, σ)), σ)` are smooth for `i ≥ N` (`joint_smooth` and
  joint smoothness of the kernel before the pole time, `KernelSmoothOn.contMDiffOn_earlier`);
* `(σ, y) ↦ v^∞(φ(c'⁻¹ y, σ))` is smooth (`isConjugateHeatOn_regularPartConjugateDensity`);
* `D.densityLimit = v^∞` there: both are densities of `ν^∞_σ` with respect to `dg^∞_σ`
  (`density_eq`, `limitRowStarDensity_density_eq`), continuous on the open slice of `O`
  (`D.densityLimit` as the locally uniform limit in `density_joint`), and `v^∞ > 0` on `ℛ*`
  (`limitRowStarDensityPos`), so `ofReal` can be removed.

Hence `density_joint` holds with the limit `v^∞` near `{-a} × K`, and restricting it to the
affine slice `σ = -a` (`mapCPConvergenceOn_affine_slice`) gives the claim (`Tᵢ = 0`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Compactness
open RicciFlow.Bamler.Structure.ChartScalar RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart region over an open set of space-time is open. -/
private theorem isOpen_lrstChartRegion₀' {I : Set ℝ} {F : MetricFlow.{u} I}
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
/-- **The row kernels on the slice at `-a` converge to `v^∞`** (the slice density child of
`rowSliceGluePotentialRegularChartGen_of_children`). See the module docstring. -/
theorem rowSliceGluePotentialSliceDensityGen {n k Δ : ℕ} :
    RowSliceGluePotentialSliceDensityStatementGen.{u} E n k Δ := by
  intro hdim hn0 _ A X δ yr hrows htime _ φ hφ R hR hfc hRb hR0 C hCc hCs hconv _ _ a
    ha _ b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc'
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have ha0 : 0 < a := by linarith [ha.1]
  -- positivity of `v^∞` on `ℛ*`
  have hZ := hrows.pkb_isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hlim := hrows.pkb_limitRow_tolerance_tendsto htime
  have hpos : ∀ x ∈ limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI
      hIn hcompat, 0 < limitRowStarDensity R hR x := fun x hx =>
    limitRowStarDensityPos A hrows.limitRow hlim φ R _ hZ b M hlt hS hI hIn hcompat x hx
  -- the times near `-a`
  have hmem0 : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hint : -a ∈ interior φc.times ∩ Ioo b 0 :=
    ⟨RegularChart.mem_interior_times_of_mem_openTimes φc
        (by rw [hR]; exact ordConnected_Iic)
        (hmem0 (-a - 1) (by linarith)) (hmem0 0 le_rfl) (by linarith) (by linarith) ht,
      hb, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) _ hint
  have hin : ∀ r : ℝ, |r - -a| < ε → r ∈ interior φc.times ∩ Ioo b 0 := fun r hr =>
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
    rintro _ ⟨z, -, rfl⟩
    exact hmem (φc.toSliceManifold ht hn (c'.symm z))))
  have hLN : ∀ y ∈ K, φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩) ∈ D.domain (max N₀ M) :=
    fun y hy => hN₀ (max N₀ M) (le_max_left _ _) ⟨y, hy, rfl⟩
  -- the open chart region `O`
  have hOopen : IsOpen (lrstChartRegion₀ φc c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin φc.dim) | |q.1 - -a| < ε / 2}) :=
    (isOpen_lrstChartRegion₀' φc c' (D.domain_open _)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  set O := lrstChartRegion₀ φc c' (D.domain (max N₀ M)) ∩
      {q : ℝ × EuclideanSpace ℝ (Fin φc.dim) | |q.1 - -a| < ε / 2}
  have hOreg : ∀ j, max N₀ M ≤ j → O ⊆ lrstChartRegion₀ φc c' (D.domain j) :=
    fun j hj q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono hj (hq.1.2.2 h)⟩
  have hOS : O ⊆ lrstChartRegion₀ φc c' (limitRowStar hrows.limitRow φ R
      (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset _ (hq.1.2.2 h)⟩
  have hOt2 : ∀ q ∈ O, |q.1 - -a| < ε / 2 := fun q hq => hq.2
  have hOt : ∀ q ∈ O, |q.1 - -a| < ε := fun q hq => (hOt2 q hq).trans (by linarith)
  -- smoothness of the joint kernel reads on `O`
  have hFsm : ∀ j, max N₀ M ≤ j → ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => if h : q.1 ∈ φc.times then
        (X (φ (κ j))).kernel (X (φ (κ j))).data.basepoint (X (φ (κ j))).time
          (lrstSliceRead (D.map j) φc c' q.1 h q.2) ((X (φ (κ j))).time + q.1)
      else 0) O := by
    intro j hj
    have hMj : M ≤ κ j := (le_max_right N₀ M).trans (hj.trans (hκ.id_le j))
    have hks : (X (φ (κ j))).kernelStart < b := by
      have h1 := hlt (κ j - M)
      rw [Nat.sub_add_cancel hMj, hrows.limitRow_shiftStart (htime _)] at h1
      exact h1
    have hJ := (D.joint_smooth φc j c' hc').mono (hOreg j hj)
    have hT : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => (X (φ (κ j))).time + q.1) O :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn
    have hG := (X (φ (κ j))).isKernel.smooth.contMDiffOn_earlier le_rfl
      (X (φ (κ j))).data.basepoint
    have hcomp := hG.comp (hT.prodMk hJ) fun q hq => by
      have h2 := (hin q.1 (hOt q hq)).2
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · simp only [htime]
        linarith [h2.1]
      · simp only [htime]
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
  have hF₀c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      lrstChartFun φc D.densityLimit q.1 (c'.symm q.2)) O :=
    continuousOn_of_mapCInfConvergenceOnCompacts hOopen hOS (D.density_joint φc c' hc')
      (eventually_atTop.2 ⟨max N₀ M, fun j hj => (hFsm j hj).continuousOn⟩)
  have hid : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
      lrstChartFun φc D.densityLimit q.1 (c'.symm q.2))
      (fun q => lrstChartFun φc (limitRowStarDensity R hR) q.1 (c'.symm q.2)) O := by
    intro q hq
    have hr := hopen q.1 (hOt q hq)
    have hrw : q.1 ∈ Ioo b 0 := (hin q.1 (hOt q hq)).2
    have : BorelSpace φc.Carrier := borelSpace_borelOf _
    have := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 φc.dim) (φc.metric q.1)
    have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 φc.dim) (φc.metric q.1)
    have hV : IsOpen {y : EuclideanSpace ℝ (Fin φc.dim) | (q.1, y) ∈ O} :=
      hOopen.preimage (Continuous.prodMk_right q.1)
    have hU : IsOpen (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) :=
      c'.continuousOn.isOpen_inter_preimage c'.open_source hV
    have hmaps : MapsTo (fun z => (q.1, c' z)) (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) O :=
      fun z hz => hz.2
    have hpc : ContinuousOn (fun z => (q.1, c' z)) (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) :=
      continuousOn_const.prodMk (c'.continuousOn.mono inter_subset_left)
    have hc1 : ContinuousOn (fun z => D.densityLimit (φc.toSpaceTime (z, ⟨q.1, hr.1⟩)))
        (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) := by
      refine (hF₀c.comp hpc hmaps).congr fun z hz => ?_
      simp only [Function.comp_apply, lrstChartFun, dite_eq_left hr.1, c'.left_inv hz.1]
    have hc2 : ContinuousOn
        (fun z => limitRowStarDensity R hR (φc.toSpaceTime (z, ⟨q.1, hr.1⟩)))
        (c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O}) := by
      refine (hG₀.continuousOn.comp hpc hmaps).congr fun z hz => ?_
      simp only [Function.comp_apply, lrstChartFun, dite_eq_left hr.1, c'.left_inv hz.1]
    have hEq := ofReal_eqOn_of_withDensity_eq hU hc1 hc2
      ((D.density_eq φc q.1 hr hrw).symm.trans
        (limitRowStarDensity_density_eq R hR b φc q.1 hr hrw))
    have hz : c'.symm q.2 ∈ c'.source ∩ c' ⁻¹' {y | (q.1, y) ∈ O} := by
      refine ⟨c'.map_target hq.1.2.1, ?_⟩
      simp only [mem_preimage, mem_ofPred_eq, c'.right_inv hq.1.2.1]
      exact hq
    have hp : 0 < limitRowStarDensity R hR (φc.toSpaceTime (c'.symm q.2, ⟨q.1, hr.1⟩)) :=
      hpos _ ((hOS hq).2.2 hr.1)
    have h4 := eq_of_ofReal_eq_of_pos (hEq hz) hp
    simp only [lrstChartFun, dite_eq_left hr.1]
    exact h4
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
  simpa only [hΛa, dite_eq_left ht.1, lrstSliceRead, lrstChartFun, htime, zero_add] using hsl

end RicciFlow.Bamler.Structure
