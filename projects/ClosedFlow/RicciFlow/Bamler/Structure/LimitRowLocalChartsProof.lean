/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLocalCharts
import RicciFlow.Bamler.Structure.LimitRowGlueJointTime

/-! # The local charts of maps into the rows over chartwise children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21), proof l.6018–6186, in atlas form; the Lane C glue bypass
(`the project notes`).

`limitRowLocalChartsAlong_of_children` proves `LimitRowLocalChartsAlongStatement E` from the
chartwise children of `limitRowGlueLocalAtlas_of_children` without closeness and separation,
and without the three proved ones, plus the two per-chart floors:

* `LimitRowGlueLocalSliceMetricStatement`, `LimitRowGlueLocalJointMetricStatement`,
  `LimitRowGlueLocalDensityStatement`, `LimitRowGlueLocalKernelStatement` (as for the atlas);
* `LimitRowLocalChartsRadiusFloorStatement`, `LimitRowLocalChartsDensityFloorStatement`.

The time vector is `limitRowGlueLocalTimeVector`. Smoothness on the whole open `W_K` past the
embedding threshold of `K` is `lrglMap_eventually_sliceSmoothOn` and
`lrglMap_eventually_jointSmoothOn`: the proofs of `limitRowGlueLocalSliceSmooth` and
`limitRowGlueLocalJointSmooth` never use the compactness of `L`. Injectivity on `W_K` is
`lrglMap_eventually_injective`. The assembly is that of `limitRowGlueLocalAtlas_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slice smoothness on the whole open `W_K`**: past the embedding threshold of `K`, the
slices of `ψ^K_k` read through every regular chart of `R` are smooth on `W_K` (the proof of
`limitRowGlueLocalSliceSmooth`, with `L = W_K`). -/
theorem lrglMap_eventually_sliceSmoothOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) {τ : ℕ → ℕ}
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0)) :
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => lrglMap K k (c.toSpaceTime (y, ⟨s, hs⟩)))
        {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ lrglChartDom K} := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let K' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) K.lim hopen hleft
  filter_upwards [K.eventually_embedding] with k hk
  intro c s hs y0 hy0
  obtain ⟨hsw, q0, hq0⟩ := id hy0
  have hq0s : ((q0.2 : K.lim.times) : ℝ) = s := congrArg (fun w => (w.time : ℝ)) hq0
  have htK : s ∈ K.lim.times := hq0s ▸ q0.2.2
  have hK'0 : K'.toSpaceTime (q0.1, ⟨s, htK⟩) = c.toSpaceTime (y0, ⟨s, hs⟩) := by
    have hq : (q0.1, (⟨s, htK⟩ : K.lim.times)) = q0 := Prod.ext rfl (Subtype.ext hq0s.symm)
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (q0.1, ⟨s, htK⟩))).val = _
    rw [hq, hq0]
    rfl
  obtain ⟨-, χ, U, hU, hy0U, -, hχ, hχd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c K' hs htK hK'0.symm
  have heq : ∀ y ∈ U, lrglMap K k (c.toSpaceTime (y, ⟨s, hs⟩)) =
      ((K.chart k).slice ⟨s, hk.1 htK⟩ (K.toCarrier k (χ y))).val := by
    intro y hy
    have hw : K.lim.toSpaceTime (χ y, ⟨s, htK⟩) =
        limitRowWindowPoint Z φ R M a (c.toSpaceTime (y, ⟨s, hs⟩)).time.2 hsw
          (c.toSpaceTime (y, ⟨s, hs⟩)).point :=
      limitRowWindowPoint_eq_of_restrict (x := c.toSpaceTime (y, ⟨s, hs⟩)) hsw _
        (hχ y hy).symm
    have hx : c.toSpaceTime (y, ⟨s, hs⟩) ∈ lrglChartDom K := ⟨hsw, _, hw⟩
    exact lrglMap_eq K k hx (χ y, ⟨s, htK⟩) hw (hk.1 htK)
  have hg := LimitRow.contMDiff_windowRegularChart_slice (Z (φ (τ k + M))) a (hlt (τ k))
    (K.chart k) ⟨s, hk.1 htK⟩
  have hχ0 : ContMDiffAt (𝓡 c.dim) (𝓡 K'.dim) ∞ χ y0 := (hχd ⟨y0, hy0U⟩).contMDiffAt
  have hF := hg.contMDiffAt.comp y0 (hk.2.2.contMDiff.contMDiffAt.comp y0 hχ0)
  exact (hF.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy0U) heq)
    ).contMDiffWithinAt

/-- **Joint smoothness on the whole open `W_K`**: past the embedding threshold of `K`, the
space-time reads of `ψ^K_k` through every regular chart of `R` are smooth on the chart region
of `W_K` (the proof of `limitRowGlueLocalJointSmooth`, with `L = W_K`). -/
theorem lrglMap_eventually_jointSmoothOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E))) {τ : ℕ → ℕ}
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0)) :
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart),
      ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (lrglMap K k) (Z (φ (τ k + M))).p c c')
          (lrstChartRegion₀ c c' (lrglChartDom K)) := by
  filter_upwards [K.eventually_embedding] with k hk
  intro c c' hc' q₀ hq₀
  obtain ⟨σ₀, z₀⟩ := q₀
  obtain ⟨hσint, hz₀, hLq⟩ := hq₀
  obtain ⟨G, hG, hEq⟩ := lrglRead_eventuallyEq_static hlim hZ hlt hS K hk c hc' hσint hz₀ hLq
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞ (G ∘ Prod.snd)
      (σ₀, z₀) :=
    ContMDiffAt.comp (f := Prod.snd) (σ₀, z₀) hG contDiff_snd.contMDiff.contMDiffAt
  exact (hF.congr_of_eventuallyEq hEq).contMDiffWithinAt

/-- **The local charts of maps into the rows over their six chartwise children** (slice and
joint metrics, densities, kernels, and the two per-chart floors). -/
theorem limitRowLocalChartsAlong_of_children
    (hsm : LimitRowGlueLocalSliceMetricStatement.{u} E)
    (hjm : LimitRowGlueLocalJointMetricStatement.{u} E)
    (hdn : LimitRowGlueLocalDensityStatement.{u} E)
    (hkp : LimitRowGlueLocalKernelStatement.{u} E)
    (hrf : LimitRowLocalChartsRadiusFloorStatement.{u} E)
    (hdf : LimitRowLocalChartsDensityFloorStatement.{u} E) :
    LimitRowLocalChartsAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  have hσle : ∀ j, j ≤ σ j := fun j => hσ.id_le j
  set σ' : ℕ → ℕ := fun j => σ (j + M) - M with hσ'def
  have hσ' : StrictMono σ' := by
    intro i j hij
    have h1 := hσ (show i + M < j + M by omega)
    have h2 := hσle (i + M)
    simp only [hσ'def]
    omega
  obtain ⟨ns, hns, ι, hι, K, hU, -, -, -, -, -⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat σ' hσ'
  have hτ : StrictMono (σ' ∘ ns) := hσ'.comp hns
  refine ⟨fun k => ns k + M, fun i j h => Nat.add_lt_add_right (hns h) M, ?_⟩
  have hκ : σ ∘ (fun k => ns k + M) = fun k => (σ' ∘ ns) k + M := by
    funext k
    have := hσle (ns k + M)
    simp only [Function.comp, hσ'def]
    omega
  rw [hκ]
  have hdomS : ∀ α, lrglChartDom (K α) ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro α x ⟨hsw, hx⟩
    have h : limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈
        ⋃ β, range (K β).lim.toSpaceTime := mem_iUnion.2 ⟨α, hx⟩
    rw [hU] at h
    exact ⟨hsw, h.1⟩
  have hcov : limitRowStar Z φ R C M a hI hIn hcompat ⊆ ⋃ α, lrglChartDom (K α) := by
    rintro x ⟨hsw, hx⟩
    have h1 : a < (x.time : ℝ) := hsw.1
    have h2 : (x.time : ℝ) < 0 := hsw.2
    have h : limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat ∩
          {z | ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, (z.time : ℝ) < s} :=
      ⟨hx, (x.time : ℝ) / 2, ⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
        show (x.time : ℝ) < (x.time : ℝ) / 2 by linarith⟩
    obtain ⟨α, hα⟩ := mem_iUnion.1 (hU.symm.subset h)
    exact mem_iUnion.2 ⟨α, hsw, hα⟩
  exact ⟨{
    ι := ι
    countable := hι
    dom := fun α => lrglChartDom (K α)
    dom_open := fun α => isOpen_lrglDom hZ.2.1 (K α).lim.isOpen_range_toSpaceTime
    dom_subset := hdomS
    cover := hcov
    map := fun α => lrglMap (K α)
    eventually_injOn := fun α => lrglMap_eventually_injective (K α)
    eventually_slice_smooth := fun α => lrglMap_eventually_sliceSmoothOn hZ hlt (K α)
    eventually_joint_smooth := fun α => lrglMap_eventually_jointSmoothOn hlim hZ hlt hS (K α)
    slice_metric := fun α => hsm Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    joint_metric := fun α => hjm Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    time_vector := fun α => limitRowGlueLocalTimeVector Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    density_joint := fun α => hdn Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    kernel_pairs := fun α β => hkp Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) (K β)
    radius_lower := fun α => hrf Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    density_lower := fun α => hdf Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) }⟩

end RicciFlow.Bamler.Structure
