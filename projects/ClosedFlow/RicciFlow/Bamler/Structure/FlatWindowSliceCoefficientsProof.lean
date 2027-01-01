/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjOnChildren
import RicciFlow.Analysis.Calculus.JointSliceDerivative
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance

/-! # The flat window read at its first slice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, TeX lines
7141–7147. Proof of `FlatWindowSliceCoefficientsStatement` (child 4 of
`CentredPastFlatChartsInjOnChildren.lean`).

The rows are only known to be regular on the closed window `[Sᵢ - 1/8, Sᵢ - 1/16]`, so at the
first slice `σ = -1/8` the joint derivatives controlled by `FlatWindowConverges` need not be
those of the flow (the metric before `Sᵢ - 1/8` is not constrained). The proof therefore works
with derivatives within the closed window:

* `rowFlatDefect_contDiffOn_closedWindow`: the flat defect
  `(σ, z, v, w) ↦ g(s + σ)(dχ v, dχ w) - ⟪v, w⟫` is smooth within `[a, b] × U × ℝ⁴ × ℝ⁴`
  (the metric section is smooth within `[s + a, s + b] × M`).
* `norm_iteratedFDeriv_slice_le_within`: a spatial slice has derivatives bounded by the joint
  derivatives within the window, also at the end `σ = a`.
* `pullbackCoefficients_C2_of_window`: at interior times of the window the derivatives within
  are the full ones, bounded by the hypothesis; continuity of the derivatives within carries
  the bound to `σ = a`; evaluation at unit vectors bounds the bilinear-form valued field.
* `flatWindowSliceCoefficients`: the statement, with the distance bound from the segment
  length estimate `riemannianEDistOf_le_of_pullbackMetric_segment` (`√2 |x| < 2ρ`).

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, Nash-transfer, `NoncollapsedRFLimit*`,
`ℛ = ℛ*`, fixed-time nullity or `hBoot` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal Topology Pointwise
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Slices within a closed window -/

section Slice
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- **Slices within a closed time window.** For `H` smooth within `[a, b] × U × V × V`
(`U` open), the spatial slice `z ↦ H (σ, z, v, w)` at any `σ ∈ [a, b]` has `m`-th derivative
at `x ∈ U` bounded by the joint `m`-th derivative within the window. -/
theorem norm_iteratedFDeriv_slice_le_within {a b : ℝ} (hab : a < b) {U : Set V}
    (hU : IsOpen U) {H : ℝ × V × V × V → Z}
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ (U ×ˢ (univ : Set (V × V))))) {σ : ℝ}
    (hσ : σ ∈ Icc a b) (v w : V) {x : V} (hx : x ∈ U) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => H (σ, z, v, w)) x‖ ≤
      ‖iteratedFDerivWithin ℝ m H (Icc a b ×ˢ (U ×ˢ (univ : Set (V × V)))) (σ, x, v, w)‖ := by
  set W : Set (ℝ × V × V × V) := Icc a b ×ˢ (U ×ˢ (univ : Set (V × V))) with hWdef
  set c : ℝ × V × V × V := (σ, 0, v, w) with hc
  set W' : Set (ℝ × V × V × V) := Icc (a - σ) (b - σ) ×ˢ (U ×ˢ (univ : Set (V × V)))
    with hW'def
  have hW' : W' = (fun q => q + c) ⁻¹' W := by
    ext q
    simp only [hW'def, hWdef, hc, mem_preimage, mem_prod, mem_Icc, mem_univ, Prod.fst_add,
      Prod.snd_add, add_zero, and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hvadd : c +ᵥ W' = W := by
    ext q
    rw [mem_vadd_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hW', mem_preimage] at hy
      rwa [vadd_eq_add, add_comm]
    · intro hq
      refine ⟨q - c, ?_, ?_⟩
      · rw [hW', mem_preimage, sub_add_cancel]
        exact hq
      · rw [vadd_eq_add, add_sub_cancel]
  have hpre : (jointSpaceInclusion : V →L[ℝ] ℝ × V × V × V) ⁻¹' W' = U := by
    ext z
    simp only [hW'def, mem_preimage, jointSpaceInclusion_apply, mem_prod, mem_Icc, mem_univ,
      and_true]
    exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, h⟩⟩
  have hH' : ContDiffOn ℝ ∞ (fun q => H (q + c)) W' := by
    rw [hW']
    exact hH.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq => hq
  have hW'u : UniqueDiffOn ℝ W' :=
    (uniqueDiffOn_Icc (by linarith)).prod (hU.uniqueDiffOn.prod isOpen_univ.uniqueDiffOn)
  have he : (fun z => H (σ, z, v, w)) =
      (fun q => H (q + c)) ∘ (jointSpaceInclusion : V →L[ℝ] ℝ × V × V × V) := by
    funext z
    simp [hc]
  have hxW' : (jointSpaceInclusion : V →L[ℝ] ℝ × V × V × V) x ∈ W' := by
    rw [← mem_preimage, hpre]
    exact hx
  have h1 := (jointSpaceInclusion : V →L[ℝ] ℝ × V × V × V).iteratedFDerivWithin_comp_right hH'
    hW'u (by rw [hpre]; exact hU.uniqueDiffOn) hxW' (i := m) (by exact_mod_cast le_top)
  rw [hpre] at h1
  have h2 : iteratedFDerivWithin ℝ m (fun q => H (q + c)) W'
      ((jointSpaceInclusion : V →L[ℝ] ℝ × V × V × V) x) =
      iteratedFDerivWithin ℝ m H W (σ, x, v, w) := by
    rw [iteratedFDerivWithin_comp_add_right, hvadd]
    congr 1
    simp [hc]
  rw [he, ← iteratedFDerivWithin_of_isOpen m hU hx, h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    norm_jointSpaceInclusion_le)

end Slice

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Euclidean inner product of `ℝ⁴` as a bilinear form (typed as `E4 →L[ℝ] E4 →L[ℝ] ℝ`). -/
def flatInner4 : E4 →L[ℝ] E4 →L[ℝ] ℝ := innerSL ℝ

/-! ## Smoothness of the flat defect within a closed window -/

/-- **The flat defect is smooth within a closed regular window.** If the times
`[s + a, s + b]` are regular and `χ` is smooth on the open set `U`, then
`(σ, z, v, w) ↦ g(s + σ)(dχ_z v, dχ_z w) - ⟪v, w⟫` is smooth within `[a, b] × U × ℝ⁴ × ℝ⁴`. -/
theorem rowFlatDefect_contDiffOn_closedWindow (X : ClosedUnitRicciSource.{u} E) {s a b : ℝ}
    (hreg : Icc (s + a) (s + b) ⊆ X.domain.regular) {χ : E4 → X.data.M} {U : Set E4}
    (hU : IsOpen U) (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ U) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E4 × E4 × E4 =>
        rowMetricCoord X.data.S.base.metric s χ (OpenPartialHomeomorph.refl E4) q -
          inner ℝ q.2.2.1 q.2.2.2)
      (Icc a b ×ˢ (U ×ˢ (univ : Set (E4 × E4)))) := by
  intro q hq
  obtain ⟨hq1, hq2, -⟩ := hq
  have hg := X.data.isSolution.smoothMetric.metricCLMSection_contMDiffOn hreg
  have hΦ : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ q.2.1 :=
    (hχ q.2.1 hq2).contMDiffAt (hU.mem_nhds hq2)
  have hD : ContMDiffAt 𝓘(ℝ, E4) (𝓘(ℝ, E).prod 𝓘(ℝ, E4 →L[ℝ] E)) ∞
      (fun y => (⟨χ y, mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ y⟩ :
        TotalSpace (E4 →L[ℝ] E)
          (fun m => Bundle.Trivial X.data.M E4 m →L[ℝ] TangentSpace 𝓘(ℝ, E) m))) q.2.1 := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨hΦ, ?_⟩
    have hd := hΦ.mfderiv_const (m := ∞) (by simp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [] with y
    ext v
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
    rfl
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × E4) 𝓘(ℝ, E4) ∞ (fun y : ℝ × E4 => y.2) (q.1, q.2.1) :=
    (contDiff_snd.contMDiff (n := ∞)).contMDiffAt
  have hDp := ContMDiffAt.comp (x := (q.1, q.2.1)) hD hsnd
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × E4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun y : ℝ × E4 => (s + y.1, χ y.2)) (q.1, q.2.1) :=
    ContMDiffAt.prodMk ((contDiff_const.add contDiff_fst).contMDiff.contMDiffAt)
      (ContMDiffAt.comp (x := (q.1, q.2.1)) hΦ hsnd)
  have hG := ContMDiffWithinAt.comp (x := (q.1, q.2.1))
    (hg (s + q.1, χ q.2.1) ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, mem_univ _⟩)
    (hmap.contMDiffWithinAt (s := Icc a b ×ˢ U))
    (show MapsTo (fun y : ℝ × E4 => (s + y.1, χ y.2)) (Icc a b ×ˢ U)
        (Icc (s + a) (s + b) ×ˢ (univ : Set X.data.M)) from
      fun y hy => ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, mem_univ _⟩)
  have hB := hG.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E)) (U₂ := TangentSpace 𝓘(ℝ, E)) (U₃ := Bundle.Trivial X.data.M ℝ)
    (U₄ := Bundle.Trivial X.data.M E4) (U₅ := Bundle.Trivial X.data.M E4)
    hDp.contMDiffWithinAt hDp.contMDiffWithinAt
  have h := (contMDiffWithinAt_totalSpace.mp hB).2.contDiffWithinAt
  have hP : ContDiffWithinAt ℝ ∞ (fun y : ℝ × E4 =>
      ((X.data.S.base.metric (s + y.1)).inner (χ y.2) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ y.2) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ y.2))
      (Icc a b ×ˢ U) (q.1, q.2.1) := by
    refine h.congr (fun y _ => ?_) ?_ <;>
    · ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  have hpr : ContDiffWithinAt ℝ ∞ (fun y : ℝ × E4 × E4 × E4 => (y.1, y.2.1))
      (Icc a b ×ˢ (U ×ˢ (univ : Set (E4 × E4)))) q :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffWithinAt
  have hcomp := hP.comp q hpr
    (show MapsTo (fun y : ℝ × E4 × E4 × E4 => (y.1, y.2.1))
        (Icc a b ×ˢ (U ×ˢ (univ : Set (E4 × E4)))) (Icc a b ×ˢ U) from
      fun y hy => ⟨hy.1, hy.2.1⟩)
  have hR := (hcomp.clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffWithinAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffWithinAt
  have hI : ContDiff ℝ ∞ (fun y : ℝ × E4 × E4 × E4 => inner ℝ y.2.2.1 y.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact hR.sub hI.contDiffWithinAt

/-! ## The `C²` bound at the first slice -/

/-- **The `C²` bound of the pulled-back coefficients at the first slice of a window.** If the
times `[s + a, s + b]` are regular, `χ` is smooth on the open `U ⊇ K`, and the joint
derivatives of order `≤ 2` of the flat defect are `≤ ε` on `[a, b] × K × B̄ × B̄`, then the
derivatives of order `≤ 2` of `χ^* g(s + a) - δ` are `≤ ε` on `K`. -/
theorem pullbackCoefficients_C2_of_window (X : ClosedUnitRicciSource.{u} E) {s a b t : ℝ}
    (hab : a < b) (ht : t = s + a) (hreg : Icc (s + a) (s + b) ⊆ X.domain.regular)
    {χ : E4 → X.data.M} {U K : Set E4} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ U) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ r : ℕ, r ≤ 2 → ∀ q ∈ Icc a b ×ˢ (K ×ˢ (Metric.closedBall (0 : E4) 1 ×ˢ
        Metric.closedBall (0 : E4) 1)),
      mapDerivNorm r (rowMetricCoord X.data.S.base.metric s χ (OpenPartialHomeomorph.refl E4))
        (fun q : ℝ × E4 × E4 × E4 => inner ℝ q.2.2.1 q.2.2.2) q ≤ ε) :
    ∀ r : ℕ, r ≤ 2 → ∀ x ∈ K,
      mapDerivNorm r (DifferentialGeometry.Geometry.pullbackMetricCoefficients
        (X.data.S.base.metric t) χ) (fun _ => (innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ)) x ≤ ε := by
  subst ht
  intro r hr x hx
  set W : Set (ℝ × E4 × E4 × E4) := Icc a b ×ˢ (U ×ˢ (univ : Set (E4 × E4))) with hWdef
  set G : ℝ × E4 × E4 × E4 → ℝ := fun q =>
    rowMetricCoord X.data.S.base.metric s χ (OpenPartialHomeomorph.refl E4) q -
      inner ℝ q.2.2.1 q.2.2.2 with hGdef
  have hG : ContDiffOn ℝ ∞ G W := rowFlatDefect_contDiffOn_closedWindow X hreg hU hχ
  have hW : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_Icc hab).prod (hU.uniqueDiffOn.prod isOpen_univ.uniqueDiffOn)
  have hwithin : ∀ v w : E4, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖iteratedFDerivWithin ℝ r G W (a, x, v, w)‖ ≤ ε := by
    intro v w hv hw
    have hcont : ContinuousWithinAt
        (fun σ : ℝ => ‖iteratedFDerivWithin ℝ r G W (σ, x, v, w)‖) (Icc a b) a := by
      have h1 := hG.continuousOn_iteratedFDerivWithin (m := r) (by exact_mod_cast le_top) hW
      have h2 : ContinuousOn (fun σ : ℝ => ((σ, x, v, w) : ℝ × E4 × E4 × E4)) (Icc a b) :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact ((h1.comp h2 (fun σ hσ => ⟨hσ, hKU hx, mem_univ _⟩)).norm) a ⟨le_rfl, hab.le⟩
    have hev : ∀ᶠ σ in 𝓝[>] a, ‖iteratedFDerivWithin ℝ r G W (σ, x, v, w)‖ ≤ ε := by
      filter_upwards [Ioo_mem_nhdsGT hab] with σ hσ
      have hopen : W ∈ 𝓝 ((σ, x, v, w) : ℝ × E4 × E4 × E4) :=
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
  have hslice : ∀ v w : E4, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ r (fun z => G (a, z, v, w)) x‖ ≤ ε := fun v w hv hw =>
    (norm_iteratedFDeriv_slice_le_within hab hU hG ⟨le_rfl, hab.le⟩ v w (hKU hx) r).trans
      (hwithin v w hv hw)
  set F : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ := fun z =>
    DifferentialGeometry.Geometry.pullbackMetricCoefficients (X.data.S.base.metric (s + a)) χ z -
      flatInner4 with hFdef
  have hF : ContDiffAt ℝ ∞ F x :=
    ((DifferentialGeometry.Geometry.contDiffOn_pullback_metric_coefficients
      (X.data.S.base.metric (s + a)) hU hχ).contDiffAt (hU.mem_nhds (hKU hx))).sub
      contDiffAt_const
  have hcomp : ∀ v w : E4, iteratedFDeriv ℝ r (fun z => G (a, z, v, w)) x =
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (E4 →L[ℝ] ℝ) v)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r F x) := by
    intro v w
    rw [← ContinuousLinearMap.iteratedFDeriv_comp_left _ hF (by exact_mod_cast le_top)]
    refine congrArg (fun f => iteratedFDeriv ℝ r f x) ?_
    funext z
    simp only [hGdef, hFdef, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, sub_apply, flatInner4,
      rowMetricCoord_refl_apply, DifferentialGeometry.Geometry.pullbackMetricCoefficients_apply]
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
        (ContinuousLinearMap.apply ℝ (E4 →L[ℝ] ℝ) v)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ r F x) m‖ := rfl
    _ ≤ _ * ∏ i, ‖m i‖ := ContinuousMultilinearMap.le_opNorm _ m
    _ ≤ ε * ∏ i, ‖m i‖ :=
      mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => norm_nonneg _)

/-! ## The statement -/

/-- **`FlatWindowSliceCoefficientsStatement`, proved.** -/
theorem flatWindowSliceCoefficients : FlatWindowSliceCoefficientsStatement.{u} E := by
  intro X S p U χ hreg hdev hflat
  have hab : (-1 / 8 : ℝ) < -1 / 16 := by norm_num
  have hC2 : ∀ K : Set E4, IsCompact K → MapCPConvergenceOn K 2
      (fun i => DifferentialGeometry.Geometry.pullbackMetricCoefficients
        ((X i).data.S.base.metric (S i - 1 / 8)) (χ i))
      (fun _ => (innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ)) := by
    intro K hK ε hε
    obtain ⟨k0, hk0⟩ := hflat K hK 2 ε hε
    obtain ⟨k1, hk1⟩ := eventually_atTop.mp (hdev.2.1 K hK)
    refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
    exact pullbackCoefficients_C2_of_window (X k) hab (s := S k) (by ring)
      ((Icc_subset_Icc (by linarith) (by linarith)).trans (hreg k)) (hdev.1 k).1 (hdev.2.2 k)
      (hk1 k (le_of_max_le_right hk)) hε.le
      (fun r hr q hq => hk0 k (le_of_max_le_left hk) r hr q hq) r hr x hx
  refine ⟨hC2, fun ρ hρ => ?_⟩
  obtain ⟨k0, hk0⟩ := hC2 _ (isCompact_closedBall (0 : E4) ρ) 1 one_pos
  filter_upwards [eventually_ge_atTop k0, hdev.2.1 _ (isCompact_closedBall (0 : E4) ρ)]
    with i hi hKU x hx
  set g := (X i).data.S.base.metric (S i - 1 / 8) with hg
  have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hseg : segment ℝ (0 : E4) x ⊆ Metric.closedBall (0 : E4) ρ :=
    (convex_closedBall (0 : E4) ρ).segment_subset (Metric.mem_closedBall_self hρ.le)
      (Metric.ball_subset_closedBall hx)
  have hb : ∀ z ∈ segment ℝ (0 : E4) x,
      DifferentialGeometry.Geometry.pullbackMetricCoefficients g (χ i) z (x - 0) (x - 0) ≤
        2 * ‖x - 0‖ ^ 2 := by
    intro z hz
    rw [sub_zero]
    have h0 := hk0 i hi 0 (by norm_num) z (hseg hz)
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    change ‖DifferentialGeometry.Geometry.pullbackMetricCoefficients g (χ i) z - flatInner4‖ ≤ 1
      at h0
    have h1 := ContinuousLinearMap.le_opNorm₂
      (DifferentialGeometry.Geometry.pullbackMetricCoefficients g (χ i) z - flatInner4) x x
    have h2 : (DifferentialGeometry.Geometry.pullbackMetricCoefficients g (χ i) z -
        flatInner4) x x =
        DifferentialGeometry.Geometry.pullbackMetricCoefficients g (χ i) z x x - ‖x‖ ^ 2 := by
      have hi : (flatInner4 x) x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      rw [sub_apply, sub_apply, hi]
    rw [h2, Real.norm_eq_abs] at h1
    have h3 := (le_abs_self _).trans h1
    have h4 : ‖DifferentialGeometry.Geometry.pullbackMetricCoefficients g (χ i) z -
        flatInner4‖ * ‖x‖ * ‖x‖ ≤ 1 * ‖x‖ * ‖x‖ := by
      gcongr
    nlinarith
  have hd := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment g
    (hdev.1 i).1 ((hdev.2.2 i).of_le (by norm_num)) (hseg.trans hKU) (Λ := 2) (by norm_num) hb
  rw [(hdev.1 i).2.2, sub_zero] at hd
  refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h5 := mul_le_mul_of_nonneg_right hs2 (norm_nonneg x)
  linarith

end RicciFlow.Bamler.Structure
