/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowSpatialModulusSplit
import RicciFlow.Bamler.Structure.NashRowNeighbourhoodSmoothProof
import RicciFlow.Bamler.Structure.NashSmallScaleNullAeSubseqProof
import RicciFlow.Bamler.Structure.NashRowRadiusPoleCoverOneSplit
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-! # The limit chart-path neighbourhood, proved, and the Nash transfer core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4836–4846 (the
uniform charts of Lemma 9.23, worldlines, local isometries of the slices), in the general
setting `Setting P C W H`.

* `limitChartPathNeighbourhood`: `LimitChartPathNeighbourhoodStatement`
  (`NashRowSpatialModulusSplit.lean`), the limit half of `tdrrm_spatial_modulus`
  (`NoncollapsedRFLimitTdrrmRadiusModulus.lean`, l.314–477 and l.503–535), ported to `P`, `C`,
  `W`, `H`: the reference chart `K₀` from `hcharts id` (`uniformChartAt_of_export`,
  `lemma923_chart_uniform_bounded`), `U = K₀(B_{g_{t₀}}(p₀, r) × (t₀ - δ', t₀ + δ'))`, worldlines
  from `K₀` to `K` (`exists_worldline_of_transitionsTimeIndependent`, with the time independence
  of `IsHConcentrated` for `hS.hConcentrated none`), a short `K₀`-path carried to `K`, and the
  local isometries of both charts at `t₀`.
* Corollaries: `NashRowSpatialModulusStatement'` (`nashRowSpatialModulus'_of_limit`),
  `NashRowRadiusModulusStatement'` (`nashRowRadiusModulus'_of_children`),
  `NashSubseqRadiusStatement'` (`nashSubseqRadius'_of_modulus`) and
  `NashTransferCoreStatement'` (`nashTransferCore'_of_radiusChildren` with
  `nashRowRadiusNullAe'`).

Not used: `NashRowStarCoverStatement'`, consumers of `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, assertion (g) of `Lem_tdrrm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **`LimitChartPathNeighbourhoodStatement`** (l.4836–4846), the limit half of
`tdrrm_spatial_modulus` (l.314–477, l.503–535) in the general setting. -/
theorem limitChartPathNeighbourhood : LimitChartPathNeighbourhoodStatement.{u} := by
  intro I P A C W H hS hIn x hxB hx δ hδ
  classical
  obtain ⟨s₀, hs₀, hxs₀⟩ := hxB
  obtain ⟨Wn, hW, hcharts⟩ := uniformChartAt_of_export (P := P) (C := C) (J := W) _ _ _
    (lemma923_chart_uniform_bounded hS _ _ _) x hx ⟨s₀, (P none).subset hs₀, hxs₀⟩
  have hTI : (P none).flow.TransitionsTimeIndependent :=
    IsHConcentrated.transitionsTimeIndependent (hS.hConcentrated none)
  -- the reference chart `K₀` and the neighbourhood `U`
  obtain ⟨ns₀, hns₀, K₀, hcover₀, hbelow₀⟩ := hcharts id strictMono_id
  obtain ⟨⟨p₀, ⟨t₀, ht₀K⟩⟩, hpt₀⟩ := hcover₀ (mem_of_mem_nhds hW)
  have ht₀x : t₀ = x.time := congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpt₀
  have hint₀ : t₀ ∈ interior K₀.lim.times := by
    obtain ⟨s, hs, hts⟩ := hbelow₀ (K₀.lim.toSpaceTime (p₀, ⟨t₀, ht₀K⟩)) ⟨_, rfl⟩
    exact K₀.mem_interior_times (hS.comp_strictMono (strictMono_id.comp hns₀)) p₀ ht₀K
      (hS.fullyDefined none hs) hts
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint₀)
  have hWx : Wn ∈ 𝓝 (K₀.lim.toSpaceTime (p₀, ⟨t₀, ht₀K⟩)) := by rw [hpt₀]; exact hW
  have hpre : K₀.lim.toSpaceTime ⁻¹' Wn ∈ 𝓝 (p₀, (⟨t₀, ht₀K⟩ : K₀.lim.times)) :=
    K₀.lim.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds hWx
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨r₀, hr₀, hr₀u⟩ :=
    Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
      (K₀.lim.metric t₀) p₀ hu
  obtain ⟨εv, hεv, hεvsub⟩ := Metric.mem_nhds_iff.mp hv
  set r : ℝ := min r₀ (δ / 8) with hr_def
  have hr : 0 < r := lt_min hr₀ (by positivity)
  set δ' : ℝ := min (min εv (ε₁ / 2)) δ with hδ'_def
  have hδ' : 0 < δ' := lt_min (lt_min hεv (half_pos hε₁)) hδ
  have hbox : ∀ (a : K₀.lim.Carrier) (s : K₀.lim.times),
      riemannianEDistOf (K₀.lim.metric t₀) p₀ a < ENNReal.ofReal r → |(s : ℝ) - t₀| < εv →
      K₀.lim.toSpaceTime (a, s) ∈ Wn := by
    intro a s ha hs
    apply huv
    refine ⟨hr₀u (ha.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))).le, hεvsub ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hs
  have hopen₀ : ∀ s : ℝ, |s - t₀| < ε₁ / 2 → s ∈ K₀.lim.openTimes := by
    intro s hs
    apply mem_openTimes_of_mem_interior
    apply hε₁sub
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  refine ⟨K₀.lim.toSpaceTime '' ({a | riemannianEDistOf (K₀.lim.metric t₀) p₀ a <
    ENNReal.ofReal r} ×ˢ {s : K₀.lim.times | |(s : ℝ) - t₀| < δ'}), ?_, ?_⟩
  · rw [← hpt₀]
    refine K₀.lim.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds
      (RicciFlow.Geometry.eventually_riemannianEDistOf_lt _ p₀ (ENNReal.ofReal_pos.mpr hr)) ?_)
    exact (isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
      continuous_const).mem_nhds (by simpa using hδ')
  rintro q ⟨⟨p', s'⟩, ⟨hp', hs'⟩, rfl⟩
  have hs'δ : |(s' : ℝ) - t₀| < δ' := hs'
  refine ⟨?_, fun σ hσ => ?_⟩
  · change |(s' : ℝ) - x.time| < δ
    rw [← ht₀x]
    exact hs'δ.trans_le (min_le_right _ _)
  have hseg : ∀ s ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀), |s - t₀| ≤ |(s' : ℝ) - t₀| := by
    intro s hs
    have h3 := neg_abs_le ((s' : ℝ) - t₀)
    have h4 := le_abs_self ((s' : ℝ) - t₀)
    rcases le_total (s' : ℝ) t₀ with h | h
    · rw [min_eq_left h, max_eq_right h] at hs
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rw [min_eq_right h, max_eq_left h] at hs
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
  have hφwin : Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) ⊆ K₀.lim.openTimes := fun s hs =>
    hopen₀ s ((hseg s hs).trans_lt (hs'δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hWseg : ∀ s (hs : s ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀)),
      K₀.lim.toSpaceTime (p', ⟨s, (hφwin hs).1⟩) ∈ Wn := fun s hs =>
    hbox p' _ hp' ((hseg s hs).trans_lt (hs'δ.trans_le ((min_le_left _ _).trans
      (min_le_left _ _))))
  -- the chart `K` along `σ ∘ ns`
  obtain ⟨ns, hns, K, hWK, hbelowK⟩ := hcharts σ hσ
  have hm : StrictMono (σ ∘ ns) := hσ.comp hns
  have hintK : ∀ z : K.lim.Carrier × K.lim.times, (z.2 : ℝ) ∈ interior K.lim.times := by
    intro z
    obtain ⟨s, hs, hts⟩ := hbelowK (K.lim.toSpaceTime z) ⟨z, rfl⟩
    exact K.mem_interior_times (hS.comp_strictMono hm) z.1 z.2.2 (hS.fullyDefined none hs) hts
  have hintKW : ∀ w ∈ Wn, (w.time : ℝ) ∈ interior K.lim.times := by
    intro w hw
    obtain ⟨z, hz⟩ := hWK hw
    rw [← hz]
    exact hintK z
  obtain ⟨⟨p, ⟨tx, htxK⟩⟩, hpx⟩ := hWK (mem_of_mem_nhds hW)
  have htx : tx = t₀ :=
    (congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpx).trans ht₀x.symm
  subst tx
  have hψwin : Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) ⊆ K.lim.openTimes := fun s hs =>
    mem_openTimes_of_mem_interior _ (hintKW _ (hWseg s hs))
  have hseg_s' : (s' : ℝ) ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hseg_t₀ : t₀ ∈ Icc (min (s' : ℝ) t₀) (max (s' : ℝ) t₀) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨b, hb⟩ := exists_worldline_of_transitionsTimeIndependent hTI K₀.lim K.lim p'
    min_le_max hφwin hψwin fun s hs => hWK (hWseg s hs)
  have hq : K₀.lim.toSpaceTime (p', s') = K.lim.toSpaceTime (b, ⟨s', (hψwin hseg_s').1⟩) :=
    hb s' hseg_s'
  have hbt₀ : K₀.lim.toSpaceTime (p', ⟨t₀, ht₀K⟩) = K.lim.toSpaceTime (b, ⟨t₀, htxK⟩) :=
    hb t₀ hseg_t₀
  -- the path in `K₀` and its points in `K`
  obtain ⟨γ, hγ0, hγ1, hγs, hγl⟩ := exists_lt_of_edistOf_lt (K₀.lim.metric t₀) hp'
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf (K₀.lim.metric t₀) p₀ (γ s) < ENNReal.ofReal r := by
    intro s hs
    have h := edistOf_le_metricPathELength (K₀.lim.metric t₀) hs.1
      (hγs.mono (Icc_subset_Icc le_rfl hs.2))
    rw [hγ0] at h
    exact (h.trans (metricPathELength_mono _ γ le_rfl hs.2)).trans_lt hγl
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_eq : ∀ s ∈ Icc (0 : ℝ) 1, cl s = s := fun s hs => by
    simp only [cl, min_eq_right hs.2, max_eq_right hs.1]
  let gg : ℝ → K₀.lim.Carrier := fun s => γ (cl s)
  have hggc : Continuous gg :=
    hγs.continuousOn.comp_continuous (by fun_prop) hcl
  have hspec : ∀ s : ℝ, ∃ c : K.lim.Carrier,
      K.lim.toSpaceTime (c, ⟨t₀, htxK⟩) = K₀.lim.toSpaceTime (gg s, ⟨t₀, ht₀K⟩) := by
    intro s
    obtain ⟨⟨c, t⟩, hct⟩ := hWK (hbox (gg s) ⟨t₀, ht₀K⟩ (hstay _ (hcl s)) (by simpa using hεv))
    have ht : t = ⟨t₀, htxK⟩ :=
      Subtype.ext (congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hct)
    exact ⟨c, ht ▸ hct⟩
  choose a ha using hspec
  have hacont : Continuous a := by
    have h1 : Continuous (fun s => (a s, (⟨t₀, htxK⟩ : K.lim.times))) := by
      rw [K.lim.isOpenEmbedding_toSpaceTime.isInducing.continuous_iff]
      have : (K.lim.toSpaceTime ∘ fun s => (a s, (⟨t₀, htxK⟩ : K.lim.times))) =
          fun s => K₀.lim.toSpaceTime (gg s, ⟨t₀, ht₀K⟩) := funext ha
      rw [this]
      exact K₀.lim.isOpenEmbedding_toSpaceTime.continuous.comp (hggc.prodMk continuous_const)
    exact continuous_fst.comp h1
  have hgg0 : gg 0 = p₀ := by
    rw [show gg 0 = γ 0 from congrArg γ (hcl_eq 0 ⟨le_rfl, zero_le_one⟩), hγ0]
  have hgg1 : gg 1 = p' := by
    rw [show gg 1 = γ 1 from congrArg γ (hcl_eq 1 ⟨zero_le_one, le_rfl⟩), hγ1]
  have ha0 : a 0 = p := by
    have h : K.lim.toSpaceTime (a 0, ⟨t₀, htxK⟩) = K.lim.toSpaceTime (p, ⟨t₀, htxK⟩) :=
      (ha 0).trans (by rw [hgg0]; exact hpt₀.trans hpx.symm)
    exact congrArg Prod.fst (K.lim.injective_toSpaceTime h)
  have ha1 : a 1 = b := by
    have h : K.lim.toSpaceTime (a 1, ⟨t₀, htxK⟩) = K.lim.toSpaceTime (b, ⟨t₀, htxK⟩) :=
      (ha 1).trans (by rw [hgg1]; exact hbt₀)
    exact congrArg Prod.fst (K.lim.injective_toSpaceTime h)
  let ℓ : ℝ → ℝ → ℝ≥0∞ := fun s₁ s₂ =>
    metricPathELength (I := 𝓡 K₀.lim.dim) (K₀.lim.metric t₀) γ s₁ s₂
  refine ⟨ns, hns, K, p, b, t₀, s', htxK, (hψwin hseg_s').1, hpx, hq.symm,
    fun s hs => hintKW _ (hWseg s hs), a, ℓ, hacont, ha0, ha1,
    fun a₁ a₂ a₃ _ h₁ h₂ _ => metricPathELength_add' _ γ h₁ h₂, ?_, ?_⟩
  · -- the local isometries of both charts at `t₀`
    intro s _
    obtain ⟨UK, hUK, hisoK⟩ := K.lim.localIsometry ⟨t₀, htxK⟩ (a s)
    obtain ⟨U₀, hU₀, hiso₀⟩ := K₀.lim.localIsometry ⟨t₀, ht₀K⟩ (gg s)
    refine ⟨a ⁻¹' UK ∩ gg ⁻¹' U₀, inter_mem (hacont.continuousAt.preimage_mem_nhds hUK)
      (hggc.continuousAt.preimage_mem_nhds hU₀), ?_⟩
    intro s₁ hs₁ s₂ hs₂ hs₁I hs₂I hs₁₂
    have hK : riemannianEDistOf (K.lim.metric t₀) (a s₁) (a s₂) =
        edist (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₁)) (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₂)) := by
      rw [← slice_eq_of_toSpaceTime_eq _ _ htxK ht₀K (ha s₁),
        ← slice_eq_of_toSpaceTime_eq _ _ htxK ht₀K (ha s₂)]
      exact (hisoK _ hs₁.1 _ hs₂.1).symm
    have h₀ : edist (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₁)) (K₀.lim.slice ⟨t₀, ht₀K⟩ (gg s₂)) ≤
        ℓ s₁ s₂ := by
      rw [hiso₀ _ hs₁.2 _ hs₂.2]
      have h := edistOf_le_metricPathELength (K₀.lim.metric t₀) hs₁₂
        (hγs.mono (Icc_subset_Icc hs₁I.1 hs₂I.2))
      simpa only [gg, hcl_eq s₁ hs₁I, hcl_eq s₂ hs₂I] using h
    rw [hK]
    exact h₀
  · -- `2 ℓ(0, 1) < δ / 2`
    have h1 : 2 * ℓ 0 1 < 2 * ENNReal.ofReal r := by
      rw [mul_comm 2 (ℓ 0 1), mul_comm 2 (ENNReal.ofReal r)]
      exact ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hγl
    refine h1.trans_le ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have : r ≤ δ / 8 := min_le_right _ _
    linarith

/-! ## Corollaries -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **`NashRowSpatialModulusStatement'`, proved** (`nashRowSpatialModulus'_of_limit`). -/
theorem nashRowSpatialModulus' : NashRowSpatialModulusStatement'.{u} E :=
  nashRowSpatialModulus'_of_limit limitChartPathNeighbourhood

/-- **`NashRowRadiusModulusStatement'`, proved** (`nashRowRadiusModulus'_of_children`). -/
theorem nashRowRadiusModulus' : NashRowRadiusModulusStatement'.{u} E :=
  nashRowRadiusModulus'_of_children nashRowSpatialModulus'

/-- **Child 1 (`NashSubseqRadiusStatement'`), proved** (`nashSubseqRadius'_of_modulus`). -/
theorem nashSubseqRadius' : NashSubseqRadiusStatement'.{u} E :=
  nashSubseqRadius'_of_modulus nashRowRadiusModulus'

/-- **`NashTransferCoreStatement'`, proved**: `nashTransferCore'_of_radiusChildren` over child 1
(`nashSubseqRadius'`) and child 2 (`nashRowRadiusNullAe'`). -/
theorem nashTransferCore' : NashTransferCoreStatement'.{u} E :=
  nashTransferCore'_of_radiusChildren nashSubseqRadius' nashRowRadiusNullAe'

end RicciFlow.Bamler.Structure
