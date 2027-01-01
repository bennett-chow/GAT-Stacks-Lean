/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjectiveProof
import RicciFlow.Bamler.Structure.SliceExpInjectivityOfEntropyProof
import RicciFlow.Bamler.Structure.FlatWindowSliceCoefficientsProof
import RicciFlow.Bamler.Structure.PullbackCoincidenceRigidityProof
import RicciFlow.Bamler.Structure.PastSliceEntropyShiftProof

/-! # `Γ = 1` for the past flat developing charts in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, TeX lines
7145–7147 (`HKThmNLC` forces `Γ = 1`). Target: child 4 of `CentredPastFlatChartsGenSplit.lean`,
`CentredPastFlatChartsInjectiveStatementGen E n`. This is the port of the `n = 4` node A1b
(`centredPastFlatChartsInjective_of_injOn`, `CentredPastFlatChartsInjectiveProof.lean:190`, and
`centredPastFlatChartsInjOn_of_children'`, `PullbackCoincidenceRigidityPrime.lean:89`).

* Open image (port of `isOpen_image_of_mfderiv_injective`,
  `FlatWindowConverges.eventually_mfderiv_injective` and
  `CentredDevelopingCharts.eventually_isOpen_image_ball`): **proved** for every `n`.
* Child 1 at the slice (port of `pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay`):
  **proved** from the binder `CentredPastCurvatureDecayStatementGen` by the
  subsequence-of-subsequence principle (`CentredSplitRowsGen.comp`).
* Child 3 `SliceExpInjectivityOfEntropyStatement` is dimension-free: the proved
  `sliceExpInjectivityOfEntropy` is used unchanged.
* Child 4 (port of `flatWindowSliceCoefficients`, `FlatWindowSliceCoefficientsProof.lean:291`):
  **proved** here as `flatWindowSliceCoefficientsGen`, the `n = 4` proof with `Fin n`.
* Child 5′ (port of `pullbackCoincidenceRigidity'_of_model`,
  `PullbackCoincidenceRigidityProof.lean:390`): **proved** here as
  `pullbackCoincidenceRigidityGen`, the transfer along `E ≃ ℝⁿ` over the dimension-free
  `pullbackCoincidenceRigidityModel_of_shortGeodesics rescaledShortGeodesics`.
* Child 2 (port of `PastSliceEntropyShiftStatement`, `CentredPastFlatChartsInjOnChildren.lean:151`,
  proved at `n = 4` by `pastSliceEntropyShift`, `PastSliceEntropyShiftProof.lean:74`): **open**,
  stated here as `PastSliceEntropyShiftStatementGen`. The `n = 4` proof uses `n = 4` in the
  comparison factor (`≤ 1` needs `n ≤ 49`) and in the curvature norm conversion
  (`normSq0S … 4 metricRm04At`).

The assembly is `centredPastFlatChartsInjectiveGen_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Calculus
open DifferentialGeometry.Geometry (pullbackMetricCoefficients pullbackMetricCoefficients_apply)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology Pointwise
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

set_option hygiene false in
local notation "En" => EuclideanSpace ℝ (Fin n)

/-! ## Open image -/

/-- A `C¹` map from an open subset of `ℝⁿ` into a manifold modelled on an `n`-dimensional `E`
with injective differential at every point has open image (port of
`isOpen_image_of_mfderiv_injective`). -/
theorem isOpen_image_of_mfderiv_injectiveGen {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] (hdim : Module.finrank ℝ E = n) {f : En → M} {V : Set En}
    (hV : IsOpen V) (hf : ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) 1 f V)
    (hd : ∀ x ∈ V, Function.Injective (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) f x)) :
    IsOpen (f '' V) := by
  have hfin : Module.finrank ℝ En = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  have hs : ∀ x ∈ V, Function.Surjective (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) f x) := by
    intro x hx
    have hfin' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, En) x) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (f x)) := hfin
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, En) x) :=
      inferInstanceAs (FiniteDimensional ℝ En)
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (f x)) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin'
      (f := (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) f x).toLinearMap)).mp (hd x hx)
  have h := (DifferentialGeometry.Topology.isOpenMap_of_mfderiv_surjective hf hV hs).1.isOpen_range
  rwa [range_domRestrict] at h

/-- **The differentials are eventually injective on compact sets** (port of
`FlatWindowConverges.eventually_mfderiv_injective`). At the window time `-1/16`,
`g(dχᵢ u, dχᵢ u)` is eventually within `1/2` of `|u|² = 1` for unit `u`. -/
theorem FlatWindowConvergesGen.eventually_mfderiv_injective
    {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {χ : ∀ i, En → (X i).data.M}
    (hflat : FlatWindowConvergesGen X n S χ (-1 / 8) (-1 / 16)) (K : Set En)
    (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ x ∈ K, Function.Injective (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) x) := by
  obtain ⟨k0, hk0⟩ := hflat K hK 0 (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop k0] with i hi x hx
  rw [injective_iff_map_eq_zero]
  intro (v : En) hv
  by_contra hne
  set u : En := ‖v‖⁻¹ • v with hu_def
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hun : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  have hdu : mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) x u = 0 := by
    have h : mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) x u =
        ‖v‖⁻¹ • mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) x v :=
      map_smul (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) x) ‖v‖⁻¹ v
    rw [h, hv, smul_zero]
  have hmem : ((-1 / 16 : ℝ), x, u, u) ∈ Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ
      (K ×ˢ (Metric.closedBall (0 : En) 1 ×ˢ Metric.closedBall (0 : En) 1)) :=
    ⟨⟨by norm_num, le_rfl⟩, hx, by simp [hun], by simp [hun]⟩
  have key : ‖rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
      (OpenPartialHomeomorph.refl En) ((-1 / 16 : ℝ), x, u, u) - inner ℝ u u‖ ≤ 1 / 2 := by
    have h := hk0 i hi 0 le_rfl _ hmem
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h
    exact h
  have hrow : rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
      (OpenPartialHomeomorph.refl En) ((-1 / 16 : ℝ), x, u, u) = 0 := by
    change ((X i).data.S.base.metric (S i + (-1 / 16 : ℝ))).inner (χ i x)
      (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) x u) (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) (χ i) x u) = 0
    rw [hdu]
    simp
  rw [hrow, real_inner_self_eq_norm_sq, hun] at key
  norm_num at key

/-- **The open-image clause of `Γ = 1` in dimension `n`** (port of
`CentredDevelopingCharts.eventually_isOpen_image_ball`). -/
theorem CentredDevelopingChartsGen.eventually_isOpen_image_ball
    (hdim : Module.finrank ℝ E = n) {X : ℕ → ClosedUnitRicciSource.{u} E}
    {p : ∀ i, (X i).data.M} {U : ℕ → Set En} {χ : ∀ i, En → (X i).data.M} {S : ℕ → ℝ}
    (hdev : CentredDevelopingChartsGen X n p U χ)
    (hflat : FlatWindowConvergesGen X n S χ (-1 / 8) (-1 / 16)) (R : ℝ) :
    ∀ᶠ i in atTop, IsOpen (χ i '' Metric.ball 0 R) := by
  filter_upwards [hdev.2.1 _ (isCompact_closedBall (0 : En) R),
    hflat.eventually_mfderiv_injective _ (isCompact_closedBall (0 : En) R)] with i hU hinj
  have hsub : Metric.ball (0 : En) R ⊆ U i := Metric.ball_subset_closedBall.trans hU
  exact isOpen_image_of_mfderiv_injectiveGen hdim Metric.isOpen_ball
    (((hdev.2.2 i).mono hsub).of_le (by exact_mod_cast le_top))
    fun x hx => hinj x (Metric.ball_subset_closedBall hx)

/-! ## The window convergence read at the first slice (port of child 4) -/

/-- The Euclidean inner product of `ℝⁿ` as a bilinear form (typed as
`En →L[ℝ] En →L[ℝ] ℝ`). -/
def flatInnerGen : En →L[ℝ] En →L[ℝ] ℝ := innerSL ℝ

/-! ## Smoothness of the flat defect within a closed window -/

/-- **The flat defect is smooth within a closed regular window.** If the times
`[s + a, s + b]` are regular and `χ` is smooth on the open set `U`, then
`(σ, z, v, w) ↦ g(s + σ)(dχ_z v, dχ_z w) - ⟪v, w⟫` is smooth within `[a, b] × U × ℝⁿ × ℝⁿ`. -/
theorem rowFlatDefect_contDiffOn_closedWindowGen (X : ClosedUnitRicciSource.{u} E) {s a b : ℝ}
    (hreg : Icc (s + a) (s + b) ⊆ X.domain.regular) {χ : En → X.data.M} {U : Set En}
    (hU : IsOpen U) (hχ : ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) ∞ χ U) :
    ContDiffOn ℝ ∞ (fun q : ℝ × En × En × En =>
        rowMetricCoord X.data.S.base.metric s χ (OpenPartialHomeomorph.refl En) q -
          inner ℝ q.2.2.1 q.2.2.2)
      (Icc a b ×ˢ (U ×ˢ (univ : Set (En × En)))) := by
  intro q hq
  obtain ⟨hq1, hq2, -⟩ := hq
  have hg := X.data.isSolution.smoothMetric.metricCLMSection_contMDiffOn hreg
  have hΦ : ContMDiffAt 𝓘(ℝ, En) 𝓘(ℝ, E) ∞ χ q.2.1 :=
    (hχ q.2.1 hq2).contMDiffAt (hU.mem_nhds hq2)
  have hD : ContMDiffAt 𝓘(ℝ, En) (𝓘(ℝ, E).prod 𝓘(ℝ, En →L[ℝ] E)) ∞
      (fun y => (⟨χ y, mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ y⟩ :
        TotalSpace (En →L[ℝ] E)
          (fun m => Bundle.Trivial X.data.M En m →L[ℝ] TangentSpace 𝓘(ℝ, E) m))) q.2.1 := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨hΦ, ?_⟩
    have hd := hΦ.mfderiv_const (m := ∞) (by simp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [] with y
    ext v
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
    rfl
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × En) 𝓘(ℝ, En) ∞ (fun y : ℝ × En => y.2) (q.1, q.2.1) :=
    (contDiff_snd.contMDiff (n := ∞)).contMDiffAt
  have hDp := ContMDiffAt.comp (x := (q.1, q.2.1)) hD hsnd
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × En) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun y : ℝ × En => (s + y.1, χ y.2)) (q.1, q.2.1) :=
    ContMDiffAt.prodMk ((contDiff_const.add contDiff_fst).contMDiff.contMDiffAt)
      (ContMDiffAt.comp (x := (q.1, q.2.1)) hΦ hsnd)
  have hG := ContMDiffWithinAt.comp (x := (q.1, q.2.1))
    (hg (s + q.1, χ q.2.1) ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, mem_univ _⟩)
    (hmap.contMDiffWithinAt (s := Icc a b ×ˢ U))
    (show MapsTo (fun y : ℝ × En => (s + y.1, χ y.2)) (Icc a b ×ˢ U)
        (Icc (s + a) (s + b) ×ˢ (univ : Set X.data.M)) from
      fun y hy => ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, mem_univ _⟩)
  have hB := hG.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E)) (U₂ := TangentSpace 𝓘(ℝ, E)) (U₃ := Bundle.Trivial X.data.M ℝ)
    (U₄ := Bundle.Trivial X.data.M En) (U₅ := Bundle.Trivial X.data.M En)
    hDp.contMDiffWithinAt hDp.contMDiffWithinAt
  have h := (contMDiffWithinAt_totalSpace.mp hB).2.contDiffWithinAt
  have hP : ContDiffWithinAt ℝ ∞ (fun y : ℝ × En =>
      ((X.data.S.base.metric (s + y.1)).inner (χ y.2) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ y.2) (mfderiv 𝓘(ℝ, En) 𝓘(ℝ, E) χ y.2))
      (Icc a b ×ˢ U) (q.1, q.2.1) := by
    refine h.congr (fun y _ => ?_) ?_ <;>
    · ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  have hpr : ContDiffWithinAt ℝ ∞ (fun y : ℝ × En × En × En => (y.1, y.2.1))
      (Icc a b ×ˢ (U ×ˢ (univ : Set (En × En)))) q :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffWithinAt
  have hcomp := hP.comp q hpr
    (show MapsTo (fun y : ℝ × En × En × En => (y.1, y.2.1))
        (Icc a b ×ˢ (U ×ˢ (univ : Set (En × En)))) (Icc a b ×ˢ U) from
      fun y hy => ⟨hy.1, hy.2.1⟩)
  have hR := (hcomp.clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffWithinAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffWithinAt
  have hI : ContDiff ℝ ∞ (fun y : ℝ × En × En × En => inner ℝ y.2.2.1 y.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact hR.sub hI.contDiffWithinAt

/-! ## The `C²` bound at the first slice -/

/-- **The `C²` bound of the pulled-back coefficients at the first slice of a window.** If the
times `[s + a, s + b]` are regular, `χ` is smooth on the open `U ⊇ K`, and the joint
derivatives of order `≤ 2` of the flat defect are `≤ ε` on `[a, b] × K × B̄ × B̄`, then the
derivatives of order `≤ 2` of `χ^* g(s + a) - δ` are `≤ ε` on `K`. -/
theorem pullbackCoefficients_C2_of_windowGen (X : ClosedUnitRicciSource.{u} E) {s a b t : ℝ}
    (hab : a < b) (ht : t = s + a) (hreg : Icc (s + a) (s + b) ⊆ X.domain.regular)
    {χ : En → X.data.M} {U K : Set En} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) ∞ χ U) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ r : ℕ, r ≤ 2 → ∀ q ∈ Icc a b ×ˢ (K ×ˢ (Metric.closedBall (0 : En) 1 ×ˢ
        Metric.closedBall (0 : En) 1)),
      mapDerivNorm r (rowMetricCoord X.data.S.base.metric s χ (OpenPartialHomeomorph.refl En))
        (fun q : ℝ × En × En × En => inner ℝ q.2.2.1 q.2.2.2) q ≤ ε) :
    ∀ r : ℕ, r ≤ 2 → ∀ x ∈ K,
      mapDerivNorm r (DifferentialGeometry.Geometry.pullbackMetricCoefficients
        (X.data.S.base.metric t) χ) (fun _ => (innerSL ℝ : En →L[ℝ] En →L[ℝ] ℝ)) x ≤ ε := by
  subst ht
  intro r hr x hx
  set W : Set (ℝ × En × En × En) := Icc a b ×ˢ (U ×ˢ (univ : Set (En × En))) with hWdef
  set G : ℝ × En × En × En → ℝ := fun q =>
    rowMetricCoord X.data.S.base.metric s χ (OpenPartialHomeomorph.refl En) q -
      inner ℝ q.2.2.1 q.2.2.2 with hGdef
  have hG : ContDiffOn ℝ ∞ G W := rowFlatDefect_contDiffOn_closedWindowGen X hreg hU hχ
  have hW : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_Icc hab).prod (hU.uniqueDiffOn.prod isOpen_univ.uniqueDiffOn)
  have hwithin : ∀ v w : En, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖iteratedFDerivWithin ℝ r G W (a, x, v, w)‖ ≤ ε := by
    intro v w hv hw
    have hcont : ContinuousWithinAt
        (fun σ : ℝ => ‖iteratedFDerivWithin ℝ r G W (σ, x, v, w)‖) (Icc a b) a := by
      have h1 := hG.continuousOn_iteratedFDerivWithin (m := r) (by exact_mod_cast le_top) hW
      have h2 : ContinuousOn (fun σ : ℝ => ((σ, x, v, w) : ℝ × En × En × En)) (Icc a b) :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact ((h1.comp h2 (fun σ hσ => ⟨hσ, hKU hx, mem_univ _⟩)).norm) a ⟨le_rfl, hab.le⟩
    have hev : ∀ᶠ σ in 𝓝[>] a, ‖iteratedFDerivWithin ℝ r G W (σ, x, v, w)‖ ≤ ε := by
      filter_upwards [Ioo_mem_nhdsGT hab] with σ hσ
      have hopen : W ∈ 𝓝 ((σ, x, v, w) : ℝ × En × En × En) :=
        mem_of_superset ((isOpen_Ioo.prod (hU.prod isOpen_univ)).mem_nhds
          ⟨hσ, hKU hx, mem_univ _⟩) (prod_mono Ioo_subset_Icc_self subset_rfl)
      rw [iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr hopen) r,
        iteratedFDerivWithin_univ]
      exact hb r hr _ ⟨Ioo_subset_Icc_self hσ, hx, mem_closedBall_zero_iff.2 hv,
        mem_closedBall_zero_iff.2 hw⟩
    have hlim : Tendsto (fun σ : ℝ => ‖iteratedFDerivWithin ℝ r G W (σ, x, v, w)‖) (𝓝[>] a)
        (𝓝 ‖iteratedFDerivWithin ℝ r G W (a, x, v, w)‖) := by
      refine hcont.tendsto.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    exact le_of_tendsto hlim hev
  have hslice : ∀ v w : En, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ r (fun z => G (a, z, v, w)) x‖ ≤ ε := fun v w hv hw =>
    (norm_iteratedFDeriv_slice_le_within hab hU hG ⟨le_rfl, hab.le⟩ v w (hKU hx) r).trans
      (hwithin v w hv hw)
  set F : En → En →L[ℝ] En →L[ℝ] ℝ := fun z =>
    DifferentialGeometry.Geometry.pullbackMetricCoefficients (X.data.S.base.metric (s + a)) χ z -
      flatInnerGen with hFdef
  have hF : ContDiffAt ℝ ∞ F x :=
    ((DifferentialGeometry.Geometry.contDiffOn_pullback_metric_coefficients
      (X.data.S.base.metric (s + a)) hU hχ).contDiffAt (hU.mem_nhds (hKU hx))).sub
      contDiffAt_const
  have hcomp : ∀ v w : En, iteratedFDeriv ℝ r (fun z => G (a, z, v, w)) x =
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (En →L[ℝ] ℝ) v)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r F x) := by
    intro v w
    rw [← ContinuousLinearMap.iteratedFDeriv_comp_left _ hF (by exact_mod_cast le_top)]
    refine congrArg (fun f => iteratedFDeriv ℝ r f x) ?_
    funext z
    simp only [hGdef, hFdef, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, sub_apply, flatInnerGen,
      DifferentialGeometry.Geometry.pullbackMetricCoefficients_apply]
    rfl
  change ‖iteratedFDeriv ℝ r F x‖ ≤ ε
  refine ContinuousMultilinearMap.opNorm_le_bound hε (fun m => ?_)
  have hC : 0 ≤ ε * ∏ i, ‖m i‖ := mul_nonneg hε (Finset.prod_nonneg fun i _ => norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hC (fun v hv => ?_)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hC (fun w hw => ?_)
  have h1 := hslice v w hv.le hw.le
  rw [hcomp v w] at h1
  calc ‖iteratedFDeriv ℝ r F x m v w‖ =
      ‖((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (En →L[ℝ] ℝ) v)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r F x) m‖ := rfl
    _ ≤ _ * ∏ i, ‖m i‖ := ContinuousMultilinearMap.le_opNorm _ m
    _ ≤ ε * ∏ i, ‖m i‖ :=
      mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => norm_nonneg _)

/-- **Child 4 in dimension `n`** (port of `flatWindowSliceCoefficients`): the `C²` convergence
of the pulled-back coefficients at the first slice of the window, and the distance bound
`d(pᵢ, χᵢ x) < 2ρ` on `B(0, ρ)`. -/
theorem flatWindowSliceCoefficientsGen (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (U : ℕ → Set En) (χ : ∀ i, En → (X i).data.M)
    (hreg : ∀ i, Icc (S i - 1 / 8) (S i - 1 / 16) ⊆ (X i).domain.regular)
    (hdev : CentredDevelopingChartsGen X n p U χ)
    (hflat : FlatWindowConvergesGen X n S χ (-1 / 8) (-1 / 16)) :
    (∀ K : Set En, IsCompact K → MapCPConvergenceOn K 2
      (fun i => DifferentialGeometry.Geometry.pullbackMetricCoefficients
        ((X i).data.S.base.metric (S i - 1 / 8)) (χ i))
      (fun _ => (innerSL ℝ : En →L[ℝ] En →L[ℝ] ℝ))) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop, ∀ x ∈ Metric.ball (0 : En) ρ,
      riemannianEDistOf ((X i).data.S.base.metric (S i - 1 / 8)) (p i) (χ i x) <
        ENNReal.ofReal (2 * ρ)) := by
  have hab : (-1 / 8 : ℝ) < -1 / 16 := by norm_num
  have hC2 : ∀ K : Set En, IsCompact K → MapCPConvergenceOn K 2
      (fun i => DifferentialGeometry.Geometry.pullbackMetricCoefficients
        ((X i).data.S.base.metric (S i - 1 / 8)) (χ i))
      (fun _ => (innerSL ℝ : En →L[ℝ] En →L[ℝ] ℝ)) := by
    intro K hK ε hε
    obtain ⟨k0, hk0⟩ := hflat K hK 2 ε hε
    obtain ⟨k1, hk1⟩ := eventually_atTop.mp (hdev.2.1 K hK)
    refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
    exact pullbackCoefficients_C2_of_windowGen (X k) hab (s := S k) (by ring)
      ((Icc_subset_Icc (by linarith) (by linarith)).trans (hreg k)) (hdev.1 k).1 (hdev.2.2 k)
      (hk1 k (le_of_max_le_right hk)) hε.le
      (fun r hr q hq => hk0 k (le_of_max_le_left hk) r hr q hq) r hr x hx
  refine ⟨hC2, fun ρ hρ => ?_⟩
  obtain ⟨k0, hk0⟩ := hC2 _ (isCompact_closedBall (0 : En) ρ) 1 one_pos
  filter_upwards [eventually_ge_atTop k0, hdev.2.1 _ (isCompact_closedBall (0 : En) ρ)]
    with i hi hKU x hx
  set g := (X i).data.S.base.metric (S i - 1 / 8) with hg
  have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hseg : segment ℝ (0 : En) x ⊆ Metric.closedBall (0 : En) ρ :=
    (convex_closedBall (0 : En) ρ).segment_subset (Metric.mem_closedBall_self hρ.le)
      (Metric.ball_subset_closedBall hx)
  have hb : ∀ z ∈ segment ℝ (0 : En) x,
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g (χ i) z (x - 0) (x - 0) ≤
        2 * ‖x - 0‖ ^ 2 := by
    intro z hz
    rw [sub_zero]
    have h0 := hk0 i hi 0 (by norm_num) z (hseg hz)
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    change ‖pullbackMetricCoefficients g (χ i) z - (flatInnerGen (n := n))‖ ≤ 1
      at h0
    have h1 := ContinuousLinearMap.le_opNorm₂
      (pullbackMetricCoefficients g (χ i) z - (flatInnerGen (n := n))) x x
    have h2 : (pullbackMetricCoefficients g (χ i) z -
        (flatInnerGen (n := n))) x x =
        pullbackMetricCoefficients g (χ i) z x x - ‖x‖ ^ 2 := by
      have hi : ((flatInnerGen (n := n)) x) x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      rw [sub_apply, sub_apply, hi]
    rw [h2, Real.norm_eq_abs] at h1
    have h3 := (le_abs_self _).trans h1
    have h4 : ‖pullbackMetricCoefficients g (χ i) z -
        (flatInnerGen (n := n))‖ * ‖x‖ * ‖x‖ ≤ 1 * ‖x‖ * ‖x‖ := by
      gcongr
    nlinarith
  have hd := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment g
    (hdev.1 i).1 ((hdev.2.2 i).of_le (by norm_num)) (hseg.trans hKU) (Λ := 2) (by norm_num) hb
  rw [(hdev.1 i).2.2, sub_zero] at hd
  refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h5 := mul_le_mul_of_nonneg_right hs2 (norm_nonneg x)
  linarith

/-! ## Coincidence rigidity in dimension `n` (port of child 5′) -/

/-- **Child 5′ in dimension `n`** (port of `pullbackCoincidenceRigidity'_of_model`): smooth
maps `χᵢ` from open sets exhausting `ℝⁿ` into the `n`-manifolds `Mᵢ`, whose pulled-back
coefficients converge in `C²` on compact sets to `δ`, such that for every `ρ` eventually `exp`
of `gᵢ` is injective on the `ρ`-ball at every chart image `χᵢ x`, `x ∈ B(0, ρ)`, are eventually
injective on every ball `B(0, R)`. The transfer along a linear isometry `E ≃ ℝⁿ` reduces it to
the dimension-free model statement, proved by
`pullbackCoincidenceRigidityModel_of_shortGeodesics`. -/
theorem pullbackCoincidenceRigidityGen (hdim : Module.finrank ℝ E = n)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (t : ℕ → ℝ) (U : ℕ → Set En)
    (χ : ∀ i, En → (X i).data.M)
    (hUo : ∀ i, IsOpen (U i))
    (hUK : ∀ K : Set En, IsCompact K → ∀ᶠ i in atTop, K ⊆ U i)
    (hχ : ∀ i, ContMDiffOn 𝓘(ℝ, En) 𝓘(ℝ, E) ∞ (χ i) (U i))
    (hconv : ∀ K : Set En, IsCompact K → MapCPConvergenceOn K 2
      (fun i => pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (χ i))
      (fun _ => (innerSL ℝ : En →L[ℝ] En →L[ℝ] ℝ)))
    (hexp : ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.ball (0 : En) ρ,
      InjOn (DifferentialGeometry.Geometry.Riemannian.Exponential.expMap
          ((X i).data.S.base.metric (t i)) (χ i x))
        {v | Real.sqrt (((X i).data.S.base.metric (t i)).inner (χ i x) v v) < ρ})
    (R : ℝ) : ∀ᶠ i in atTop, InjOn (χ i) (Metric.ball 0 R) := by
  have hM : PullbackCoincidenceRigidityModelStatement.{u} E :=
    pullbackCoincidenceRigidityModel_of_shortGeodesics rescaledShortGeodesics
  let A : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let Ac : E →L[ℝ] EuclideanSpace ℝ (Fin n) := A.toContinuousLinearEquiv
  let P : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin n)) ℝ).flip Ac
  let Φ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin n)) (E →L[ℝ] ℝ)).flip Ac).comp
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (E →L[ℝ] ℝ) P)
  have hΦ : ∀ B u v, Φ B u v = B (A u) (A v) := fun _ _ _ => rfl
  let δn : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let δE : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hδ : Φ δn = δE := by
    ext u v
    rw [hΦ]
    exact A.inner_map_map u v
  let F : ∀ i, E → (X i).data.M := fun i y => χ i (A y)
  let U' : ℕ → Set E := fun i => A ⁻¹' U i
  have hU'o : ∀ i, IsOpen (U' i) := fun i => (hUo i).preimage A.continuous
  have hU'K : ∀ K : Set E, IsCompact K → ∀ᶠ i in atTop, K ⊆ U' i := fun K hK =>
    (hUK _ (hK.image A.continuous)).mono fun i hi y hy => hi (mem_image_of_mem A hy)
  have hF : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F i) (U' i) := fun i =>
    (hχ i).comp A.contDiff.contMDiff.contMDiffOn (fun y hy => hy)
  have hb2 : ∀ i, ContDiffOn ℝ 2 (pullbackMetricCoefficients
      ((X i).data.S.base.metric (t i)) (χ i)) (U i) := fun i =>
    (((X i).data.S.base.metric (t i)).contDiffOn_pullback_inner (r := ∞) (s := ∞)
      le_rfl (by simp) (hUo _) (hχ _)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hmf : ∀ i, ∀ y ∈ U' i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F i) y =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (χ i) (A y)).comp Ac := by
    intro i y hy
    have hχd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (χ i) (A y) :=
      ((hχ i).contMDiffAt ((hUo i).mem_nhds hy)).mdifferentiableAt (by simp)
    have hAd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) A y :=
      A.toContinuousLinearEquiv.mdifferentiableAt
    have hmA : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) A y = Ac :=
      A.toContinuousLinearEquiv.mfderiv_eq
    have h := mfderiv_comp y hχd hAd
    rw [hmA] at h
    exact h
  have hcoef : ∀ i, ∀ y ∈ U' i, pullbackMetricCoefficients ((X i).data.S.base.metric (t i))
      (F i) y = Φ (pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (χ i) (A y)) := by
    intro i y hy
    ext u v
    rw [hΦ, pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply, hmf i y hy]
    rfl
  have hconv' : ∀ K : Set E, IsCompact K → MapCPConvergenceOn K 2
      (fun i => pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (F i))
      (fun _ => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E)
    have hKc : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
      isCompact_closedBall _ _
    have hAball : ∀ y ∈ Metric.ball (0 : E) r, A y ∈ Metric.ball 0 r := fun y hy => by
      rwa [mem_ball_zero_iff, A.norm_map, ← mem_ball_zero_iff]
    have hmain : MapCPConvergenceOn K 2
        (fun i y => Φ (pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (χ i) (A y)))
        (fun _ => δE) := by
      intro ε hε
      have hΦ1 : 0 < ‖Φ‖ + 1 := by positivity
      obtain ⟨k0, hk0⟩ := hconv _ hKc (ε / (‖Φ‖ + 1)) (by positivity)
      obtain ⟨k1, hk1⟩ := eventually_atTop.mp (hUK _ hKc)
      refine ⟨max k0 k1, fun k hk r' hr' y hy => ?_⟩
      have hAy := hAball y (hr hy)
      have hAyU : A y ∈ U k := hk1 k (le_of_max_le_right hk) (Metric.ball_subset_closedBall hAy)
      have hbk : ContDiffAt ℝ 2 (fun z => pullbackMetricCoefficients
          ((X k).data.S.base.metric (t k)) (χ k) z - δn) (A y) :=
        ((hb2 k).contDiffAt ((hUo k).mem_nhds hAyU)).sub contDiffAt_const
      have heq : (fun z => Φ (pullbackMetricCoefficients ((X k).data.S.base.metric (t k))
          (χ k) (A z)) - δE) =
          Φ ∘ ((fun z => pullbackMetricCoefficients ((X k).data.S.base.metric (t k)) (χ k) z -
            δn) ∘ A) := by
        funext z
        simp only [Function.comp, map_sub, hδ]
      change ‖iteratedFDeriv ℝ r' (fun z => Φ (pullbackMetricCoefficients
        ((X k).data.S.base.metric (t k)) (χ k) (A z)) - δE) y‖ ≤ ε
      rw [heq]
      have hle := hk0 k (le_of_max_le_left hk) r' hr' (A y) (Metric.ball_subset_closedBall hAy)
      calc ‖iteratedFDeriv ℝ r' (Φ ∘ ((fun z => pullbackMetricCoefficients
            ((X k).data.S.base.metric (t k)) (χ k) z - δn) ∘ A)) y‖
          ≤ ‖Φ‖ * ‖iteratedFDeriv ℝ r' ((fun z => pullbackMetricCoefficients
            ((X k).data.S.base.metric (t k)) (χ k) z - δn) ∘ A) y‖ :=
            Φ.norm_iteratedFDeriv_comp_left (hbk.comp y A.contDiff.contDiffAt)
              (by exact_mod_cast hr')
        _ = ‖Φ‖ * mapDerivNorm r' (pullbackMetricCoefficients
            ((X k).data.S.base.metric (t k)) (χ k)) (fun _ => δn) (A y) := by
            rw [A.norm_iteratedFDeriv_comp_right]
            rfl
        _ ≤ ‖Φ‖ * (ε / (‖Φ‖ + 1)) := by gcongr
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hΦ1]
            nlinarith
    refine hmain.congr_eventually Metric.isOpen_ball hr ?_ (fun _ _ => rfl)
    filter_upwards [hUK _ hKc] with i hi y hy
    exact hcoef i y (hi (Metric.ball_subset_closedBall (hAball y hy)))
  have hexp' : ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ y ∈ Metric.ball (0 : E) ρ,
      InjOn (DifferentialGeometry.Geometry.Riemannian.Exponential.expMap
          ((X i).data.S.base.metric (t i)) (F i y))
        {v | Real.sqrt (((X i).data.S.base.metric (t i)).inner (F i y) v v) < ρ} := fun ρ =>
    (hexp ρ).mono fun i hi y hy =>
      hi (A y) (by rwa [mem_ball_zero_iff, A.norm_map, ← mem_ball_zero_iff])
  filter_upwards [hM X t U' F hU'o hU'K hF hconv' hexp' R] with i hi x hx x' hx' hxx'
  have hs : ∀ z, F i (A.symm z) = χ i z := fun z => by
    change χ i (A (A.symm z)) = χ i z
    rw [A.apply_symm_apply]
  have hm : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      A.symm z ∈ Metric.ball (0 : E) R := fun z hz => by
    rwa [mem_ball_zero_iff, A.symm.norm_map, ← mem_ball_zero_iff]
  have h := hi (hm x hx) (hm x' hx') (by rw [hs, hs]; exact hxx')
  simpa using congrArg A h

/-! ## Child 1 at the slice, from the decay binder -/

/-- **Child 1 at the slice, along the full sequence** (port of
`pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay`). Every subsequence of the rows is
again a row bundle (`CentredSplitRowsGen.comp`), so has a further subsequence along which the
ball curvature decay holds on the window; hence it holds eventually along the full sequence at
the slice `sᵢ - 1/8`. -/
theorem pastSliceBallCurvatureDecayGen (h : CentredPastCurvatureDecayStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (hn2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2)
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    (hrows : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) :
    BallCurvatureDecay X (fun i => s i - 1 / 8) p (fun i => {s i - 1 / 8}) := by
  intro R m ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨ψ, hψ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
  obtain ⟨θ, -, hdec⟩ := h hdim hn2 hWA A (fun i => X (ψ i)) (fun i => y (ψ i))
    (fun i => s (ψ i)) (fun i => p (ψ i)) (fun i => B (ψ i)) (fun i => δ (ψ i))
    (fun i => D (ψ i)) (hrows.comp ψ hψ.tendsto_atTop)
  obtain ⟨k, hk⟩ := (hdec R m ε hε).exists
  apply hbad (θ k)
  intro x hx t ht
  rw [mem_singleton_iff] at ht
  subst ht
  exact hk x hx _ ⟨le_rfl, by linarith⟩

/-! ## The open child -/

/-- **Child 2 (Gen): entropy at the past slice** (port of `PastSliceEntropyShiftStatement`,
`CentredPastFlatChartsInjOnChildren.lean:151`, proved at `n = 4` by `pastSliceEntropyShift`,
`PastSliceEntropyShiftProof.lean:74`; Bamler I, arXiv:2008.07093, Corollary 5.11 and
Proposition 9.5; used in Bamler III at TeX line 7116). For `finrank ℝ E = n ≥ 2` there is a
constant `C₀` (depending on `n` only) such that: if the flow is regular on `[s, T + 100]` with
the kernel slab starting before `s`, `s + 100 ≤ T`, `𝒩_{p,T}(T - s) ≥ -A` and `r_Rm(p, T) ≥ 1`,
then the entropy at `(p, T - 1/8)` with reference the midpoint `σ = (s + (T - 1/8))/2` is
`≥ -(A + C₀)`.

*Why true.* As at `n = 4`: monotonicity in the scale gives `𝒩_σ(p, T) ≥ -A`; the comparison at
the common reference `σ` and slice `r = T - 1/8` costs
`√(n/(2(r - σ)) + n/(2(σ - s))) · d_{W₁}^{r}(ν_{p,T;r}, δ_p) ≤ √(n/49) · W`, using the scalar
bound `R(σ) ≥ -n/(2(σ - s))` and `r - σ, σ - s ≥ 49`; since `|Rm| ≤ 1` on `P(p, T; 1)`, an
`H_n`-centre lies within a distance `C(n)` of `p` and the variance is `≤ H_n/8`, so `W ≤ C(n)`.
Only the constants change with `n` (`n = 4` used `√(4/49) ≤ 1` and the `4`-dimensional
curvature norm conversion `normSq0S … 4 metricRm04At`).

*Edge cases (paper check).* `n = 2, 3`: the same estimates with `H_n`, `C(n)`. -/
def PastSliceEntropyShiftStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∃ C₀ : ℝ,
    ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (s T A : ℝ),
    X.kernelStart ≤ s → s + 100 ≤ T → Icc s (T + 100) ⊆ X.domain.regular →
    T + 100 ≤ X.time →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s T p →
    ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
    -(A + C₀) ≤ pointedNashEntropy X.data.S.base.metric X.kernel ((s + (T - 1 / 8)) / 2)
      (T - 1 / 8) p

/-- At `n = 4` the open child is the proved `pastSliceEntropyShift`. -/
theorem pastSliceEntropyShiftGen_four : PastSliceEntropyShiftStatementGen.{u} E 4 :=
  fun hdim _ => pastSliceEntropyShift hdim

/-! ## The assembly -/

/-- **The injectivity clause** (port of `centredPastFlatChartsInjOn_of_children'`). Child 4
gives the coefficient convergence and the distance bound; children 1–3 give, for every `ρ`,
eventually the injectivity of `exp` on the `ρ`-ball at every chart image `χᵢ x`,
`x ∈ B(0, ρ)` (radius `ρ' = ρ₀/ι + 2ρ₀`, `ρ₀ = max ρ 1`, admissible once
`δᵢ⁻¹ ≥ 200ρ'² + 1`); child 5′ concludes. -/
theorem centredPastFlatChartsInjOnGen_of_children
    (hdecay : CentredPastCurvatureDecayStatementGen.{u} E n)
    (hshift : PastSliceEntropyShiftStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (hn2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2)
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    (hrows : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {U : ℕ → Set En} {χ : ∀ i, En → (X (φ i)).data.M}
    (hdev : CentredDevelopingChartsGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ)
    (hflat : FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ
      (-1 / 8) (-1 / 16)) (R : ℝ) :
    ∀ᶠ i in atTop, InjOn (χ i) (Metric.ball 0 R) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hwin : ∀ i, Icc (s (φ i) - 1 / 8) (s (φ i) - 1 / 16) ⊆ (X (φ i)).domain.regular :=
    fun i => pastWindow_subset_regular (X (φ i)) (hrows.tol_pos (φ i)) (hrows.tol_le (φ i))
      (hrows.regular (φ i))
  obtain ⟨hcoef, hdist⟩ := flatWindowSliceCoefficientsGen (fun i => X (φ i))
    (fun i => s (φ i)) (fun i => p (φ i)) U χ hwin hdev hflat
  have hdec := pastSliceBallCurvatureDecayGen hdecay hdim hn2 hWA hrows
  obtain ⟨C₀, hC₀⟩ := hshift hdim hn2
  obtain ⟨ι, hι, hexp⟩ :=
    (sliceExpInjectivityOfEntropy : SliceExpInjectivityOfEntropyStatement.{u} E) (A + C₀)
  refine pullbackCoincidenceRigidityGen hdim (fun i => X (φ i)) (fun i => s (φ i) - 1 / 8) U χ
    (fun i => (hdev.1 i).1) hdev.2.1 hdev.2.2 hcoef ?_ R
  intro ρ
  set ρ₀ : ℝ := max ρ 1
  have hρ₀1 : 1 ≤ ρ₀ := le_max_right _ _
  have hdiv : 0 ≤ ρ₀ / ι := div_nonneg (by linarith) hι.le
  set ρ' : ℝ := ρ₀ / ι + 2 * ρ₀ with hρ'
  have hρ'1 : 1 ≤ ρ' := by linarith
  have hρ'2 : 2 * ρ₀ ≤ ρ' := by linarith
  have hρ'sq : 1 ≤ ρ' ^ 2 := by nlinarith
  have hιρ' : ρ₀ ≤ ι * ρ' := by
    have h : ι * ρ' = ρ₀ + ι * (2 * ρ₀) := by
      rw [hρ', mul_add, mul_div_cancel₀ _ hι.ne']
    rw [h]
    have : 0 ≤ ι * (2 * ρ₀) := mul_nonneg hι.le (by linarith)
    linarith
  set c : ℝ := (200 * ρ' ^ 2 + 1)⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hδsmall : ∀ᶠ i in atTop, δ (φ i) ∈ Iic c :=
    (hrows.tol_tendsto.comp hφ.tendsto_atTop) (Iic_mem_nhds hcpos)
  have hcurv := hφ.tendsto_atTop.eventually (hdec (2 * ρ') 0 (ρ'⁻¹ ^ 2) (by positivity))
  filter_upwards [hδsmall, hcurv, hdist ρ₀ (by linarith)] with i hi hci hdi x hx
  have hinvδ : 200 * ρ' ^ 2 + 1 ≤ (δ (φ i))⁻¹ := by
    have h := inv_anti₀ (hrows.tol_pos (φ i)) hi
    rwa [hc, inv_inv] at h
  have hss : splittingStart (s (φ i)) (δ (φ i)) 1 = s (φ i) - (δ (φ i))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hent := hC₀ (X (φ i)) (p (φ i)) (splittingStart (s (φ i)) (δ (φ i)) 1)
    (s (φ i)) A (hrows.kernel_start (φ i)) (by linarith) (hrows.regular (φ i))
    (hrows.pole_after (φ i)) (hrows.entropy_lower (φ i)) (hrows.centre_radius (φ i))
  have hxρ₀ : x ∈ Metric.ball (0 : En) ρ₀ := Metric.ball_subset_ball (le_max_left _ _) hx
  have hmem : χ i x ∈ riemannianBallOf
      ((X (φ i)).data.S.base.metric (s (φ i) - 1 / 8)) (p (φ i)) ρ' :=
    lt_of_lt_of_le (hdi x hxρ₀) (ENNReal.ofReal_le_ofReal hρ'2)
  have hInj := hexp (X (φ i)) (p (φ i)) (splittingStart (s (φ i)) (δ (φ i)) 1)
    ((splittingStart (s (φ i)) (δ (φ i)) 1 + (s (φ i) - 1 / 8)) / 2)
    (s (φ i) - 1 / 8) ρ' (hrows.kernel_start (φ i))
    ((Icc_subset_Icc le_rfl (by linarith)).trans (hrows.regular (φ i)))
    (by linarith [hrows.pole_after (φ i)])
    hρ'1 (by linarith) (by linarith) hent (fun q hq => hci q hq _ (mem_singleton _))
    (χ i x) hmem
  refine hInj.mono fun v hv => ?_
  have hv' : Real.sqrt (((X (φ i)).data.S.base.metric (s (φ i) - 1 / 8)).inner
      (χ i x) v v) < ρ := hv
  exact hv'.trans_le ((le_max_left ρ 1).trans hιρ')

/-- **`CentredPastFlatChartsInjectiveStatementGen` over the decay binder and the entropy-shift
child** (port of A1b, `centredPastFlatChartsInjective_of_injOn`). The injectivity clause is
`centredPastFlatChartsInjOnGen_of_children`, the open-image clause
`CentredDevelopingChartsGen.eventually_isOpen_image_ball`. -/
theorem centredPastFlatChartsInjectiveGen_of_children
    (hdecay : CentredPastCurvatureDecayStatementGen.{u} E n)
    (hshift : PastSliceEntropyShiftStatementGen.{u} E n) :
    CentredPastFlatChartsInjectiveStatementGen.{u} E n := by
  intro hdim hn2 hWA A X y s p B δ D hrows φ hφ U χ hdev hflat R
  filter_upwards [centredPastFlatChartsInjOnGen_of_children hdecay hshift hdim hn2 hWA hrows hφ
    hdev hflat R, hdev.eventually_isOpen_image_ball hdim hflat R] with i h h'
  exact ⟨h, h'⟩

/-- **At `n = 4`, over the decay binder alone**: the entropy-shift child is the proved
`pastSliceEntropyShift`. -/
theorem centredPastFlatChartsInjectiveGen_four_of_decay
    (hdecay : CentredPastCurvatureDecayStatementGen.{u} E 4) :
    CentredPastFlatChartsInjectiveStatementGen.{u} E 4 :=
  centredPastFlatChartsInjectiveGen_of_children hdecay pastSliceEntropyShiftGen_four

end RicciFlow.Bamler.Structure
