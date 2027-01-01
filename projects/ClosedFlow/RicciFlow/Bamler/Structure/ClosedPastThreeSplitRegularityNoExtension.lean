/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularity
import RicciFlow.Bamler.Structure.Prop173EveryScale
import RicciFlow.Geometry.Flow.RicciFlow.SolutionInterval

/-! # Prop 16.1 in the closed-past receiver frame without the extension child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition
`Prop_eps_reg_codim_2` (line 5862) and the Corollary after it (line 5873).

`ClosedPastThreeSplitRegularity.lean` bridges the native frame of Prop 16.1 to the
receiver frame over the child `PoleRicciFlowExtensionStatement` (Hamilton's extension
at a final time). This file removes that child. The native statement is applied at
nearby earlier poles `τ < T` at radii `ρ` with `τ - ρ² = T - r²`, on the domain of
regular times after the splitting start; these times form an open set, on which an
analytic solution is a Ricci flow without any extension. Strong splitting moves to
the earlier poles at tolerance `2ε` (`IsStronglySplit.transfer_pole_radius_of_measure_domination`),
the Nash entropy by continuity in the pole time, the curvature radius at `τ` sees a
non-regular final time only as a left limit of regular times (continuity of `|Rm|`
in time), and left continuity of the curvature radius returns the bound at `T`.

* `isRicciFlowOn_of_isOpen_subset_regular`: an analytic solution is a Ricci flow on
  every open set of regular times.
* `parabolicBoundRadius_le_of_left_closure`: radius bounds pass from a smaller time
  set to a larger one when the missing times are left limits of the smaller one.
* `nativeCodimTwo_slab_bound'`: Prop 16.1 for analytic solutions with a slab kernel,
  from the native frame alone.
* The primed consumers of `ClosedPastThreeSplitRegularity.lean`, without the pole child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal Topology
universe u uE uN
namespace RicciFlow.Bamler.Structure

/-! ## Ricci flow on open sets of regular times -/

section OpenRegular
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- An analytic solution is a Ricci flow, in the sense of `IsRicciFlowOn`, on every
open set of regular times. The metric itself is the local smooth extension, and the
equation holds with two-sided derivatives at regular times. -/
theorem isRicciFlowOn_of_isOpen_subset_regular {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {J : Set ℝ}
    (hJo : IsOpen J) (hJD : J ⊆ D.regular) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J where
  metric_local_extension := fun p hp =>
    ⟨J ×ˢ univ, (hJo.prod isOpen_univ).mem_nhds hp, fun z => (S.base.metric z.1).inner z.2,
      hS.smoothMetric.metricCLMSection_contMDiffOn hJD, fun _ _ _ => rfl⟩
  equation := fun t ht x v w => by
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJo.mem_nhds ht)
    have hl : (l + t) / 2 < t := by linarith [hlr.1]
    have hr : t < (t + r) / 2 := by linarith [hlr.2]
    have hIcc : Icc ((l + t) / 2) ((t + r) / 2) ⊆ J := fun s hs =>
      hsub ⟨by linarith [hs.1, hlr.1], by linarith [hs.2, hlr.2]⟩
    have hreg : Icc ((l + t) / 2) ((t + r) / 2) ⊆ D.regular := hIcc.trans hJD
    have h := metricPDE_Icc S hS (hreg.trans D.regular_subset)
      (Ioo_subset_Icc_self.trans hreg) t ⟨hl.le, hr.le⟩ x v w
    exact (h.hasDerivAt (Icc_mem_nhds hl hr)).hasDerivWithinAt

end OpenRegular

/-! ## Radius bounds across left limits -/

/-- A lower radius bound on a smaller time set gives the same bound on a larger one
when every missing time of the window is a left limit of the smaller set, through
later times than the reference time, and the curvature is continuous in time. -/
theorem parabolicBoundRadius_le_of_left_closure {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} {x : X} {t ρ : ℝ} (hJI : J ⊆ I)
    (hF : ∀ y, ContinuousOn (fun s => F s y) I)
    (hcut : ∀ s ∈ I, |s - t| ≤ ρ ^ 2 → s ∈ J ∨ (t < s ∧ Ioo t s ⊆ J))
    (h : ENNReal.ofReal ρ ≤ parabolicBoundRadius d F J x t) :
    ENNReal.ofReal ρ ≤ parabolicBoundRadius d F I x t := by
  refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
  have hzt : z ≠ ⊤ := ne_top_of_lt hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact bot_le
  have hσ : 0 < z.toReal := ENNReal.toReal_pos hz0 hzt
  have hzσ : z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hzt).symm
  have hσρ : z.toReal < ρ := by
    rw [hzσ] at hz
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ.le).mp hz
  have hJσ : IsParabolicBoundRadius d F J x t z.toReal :=
    isParabolicBoundRadius_of_lt hσ ((hzσ ▸ hz).trans_le h)
  have hsq : z.toReal ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hσ.le hσρ.le 2
  have hIσ : IsParabolicBoundRadius d F I x t z.toReal := by
    refine ⟨hσ, fun s hs hst y hy => ?_⟩
    rcases hcut s hs (hst.trans hsq) with hsJ | ⟨hts, hsub⟩
    · exact hJσ.2 s hsJ hst y hy
    have hmem : Ioo t s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hts
    have hlim : Tendsto (fun s' => F s' y) (𝓝[<] s) (𝓝 (F s y)) :=
      (hF y s hs).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
          Filter.mem_of_superset hmem fun s' hs' => hJI (hsub hs')⟩)
    refine le_of_tendsto hlim ?_
    filter_upwards [hmem] with s' hs'
    refine hJσ.2 s' (hsub hs') ?_ y hy
    have h1 : |s' - t| = s' - t := abs_of_pos (sub_pos.mpr hs'.1)
    have h2 : |s - t| = s - t := abs_of_pos (sub_pos.mpr hts)
    rw [h1]
    rw [h2] at hst
    linarith [hs'.2]
  rw [hzσ]
  exact hIσ.le_radius

/-- The regular times of a domain strictly after `c`, as a domain of its own. -/
def codimTwoRegularCutDomain (D : RealTimeInterval) (c τ : ℝ)
    (hτ : τ ∈ D.regular ∩ Ioi c) : RealTimeInterval where
  carrier := D.regular ∩ Ioi c
  regular := D.regular ∩ Ioi c
  initial := τ
  initial_mem := hτ
  regular_subset := subset_rfl
  regular_isOpen := D.regular_isOpen.inter isOpen_Ioi
  regular_mem_nhds := fun ht => (D.regular_isOpen.inter isOpen_Ioi).mem_nhds ht

/-! ## Earlier poles keeping the reference time -/

/-- The radius of an earlier pole keeping the reference time `T - r²`. -/
private def shiftedRadiusNoExt (T r τ : ℝ) : ℝ := Real.sqrt (τ - (T - r ^ 2))

/-- Bands for shifted earlier poles keeping the reference time `T - r²` (a copy of the
private band lemma of `Prop173EveryScale`). -/
private theorem exists_band_for_shifted_poles_noExt
    {T δ r : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 4) (hr : 0 < r) :
    ∃ u v : ℝ, splittingStart T δ r < u ∧ v < splittingEnd T δ r ∧ v < T ∧
      ∀ᶠ τ in 𝓝[<] T,
        shiftedRadiusNoExt T r τ ∈ Ioc (0 : ℝ) r ∧
        (3 / 4 : ℝ) * r ^ 2 ≤ shiftedRadiusNoExt T r τ ^ 2 ∧
        Icc (splittingStart τ (2 * δ) (shiftedRadiusNoExt T r τ))
            (splittingEnd τ (2 * δ) (shiftedRadiusNoExt T r τ)) ⊆ Icc u v ∧
        splittingStart τ (2 * δ) (shiftedRadiusNoExt T r τ) < T - r ^ 2 ∧
        τ - shiftedRadiusNoExt T r τ ^ 2 = T - r ^ 2 := by
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hsmall]⟩
  have hδone : δ < 1 := by linarith only [hsmall]
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hstartgap : splittingStart T δ r < splittingStart T (2 * δ) r := by
    have hh := (inv_lt_inv₀ hε.1 hδ).mpr (by linarith only [hδ] : δ < 2 * δ)
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right hh hr2) T
  have hendgap : splittingEnd T (2 * δ) r < splittingEnd T δ r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right (by linarith only [hδ] : δ < 2 * δ) hr2) T
  let u := (splittingStart T δ r + splittingStart T (2 * δ) r) / 2
  let v := (splittingEnd T (2 * δ) r + splittingEnd T δ r) / 2
  have hu : splittingStart T δ r < u ∧ u < splittingStart T (2 * δ) r := by
    dsimp only [u]; constructor <;> linarith only [hstartgap]
  have hv : splittingEnd T (2 * δ) r < v ∧ v < splittingEnd T δ r := by
    dsimp only [v]; constructor <;> linarith only [hendgap]
  have hvT : v < T := hv.2.trans (splitting_time_order (T := T) hδ hδone hr).2
  have hrT : shiftedRadiusNoExt T r T = r := by
    simp only [shiftedRadiusNoExt, sub_sub_cancel, Real.sqrt_sq hr.le]
  have hstartref : splittingStart T (2 * δ) r < T - r ^ 2 := by
    have hh := (one_lt_inv₀ hε.1).mpr hε.2
    simp only [splittingStart]
    nlinarith only [hh, hr2]
  have hscont : Continuous (fun τ => splittingStart τ (2 * δ) (shiftedRadiusNoExt T r τ)) := by
    unfold splittingStart shiftedRadiusNoExt
    fun_prop
  have hecont : Continuous (fun τ => splittingEnd τ (2 * δ) (shiftedRadiusNoExt T r τ)) := by
    unfold splittingEnd shiftedRadiusNoExt
    fun_prop
  have hsnear : ∀ᶠ τ in 𝓝 T, u < splittingStart τ (2 * δ) (shiftedRadiusNoExt T r τ) :=
    hscont.continuousAt.eventually (eventually_gt_nhds (by simpa only [hrT] using hu.2))
  have henear : ∀ᶠ τ in 𝓝 T, splittingEnd τ (2 * δ) (shiftedRadiusNoExt T r τ) < v :=
    hecont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hv.1))
  have hrefnear : ∀ᶠ τ in 𝓝 T,
      splittingStart τ (2 * δ) (shiftedRadiusNoExt T r τ) < T - r ^ 2 :=
    hscont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hstartref))
  refine ⟨u, v, hu.1, hv.2, hvT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsnear, nhdsWithin_le_nhds henear,
    nhdsWithin_le_nhds hrefnear,
    nhdsWithin_le_nhds (eventually_gt_nhds
      (sub_lt_self T (by positivity : (0 : ℝ) < r ^ 2 / 4))), self_mem_nhdsWithin]
    with τ hsτ heτ hrefτ hnearτ hτT
  change τ < T at hτT
  have harg : 0 < τ - (T - r ^ 2) := by linarith only [hnearτ, hr2]
  have hrpos : 0 < shiftedRadiusNoExt T r τ := Real.sqrt_pos.mpr harg
  have hrsq : shiftedRadiusNoExt T r τ ^ 2 = τ - (T - r ^ 2) := Real.sq_sqrt harg.le
  have hrle : shiftedRadiusNoExt T r τ ≤ r := by
    calc
      shiftedRadiusNoExt T r τ ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hτT])
      _ = r := Real.sqrt_sq hr.le
  refine ⟨⟨hrpos, hrle⟩, ?_, Icc_subset_Icc hsτ.le heτ.le, hrefτ, ?_⟩
  · linarith only [hrsq, hnearτ]
  · linarith only [hrsq]

/-! ## The native frame gives Prop 16.1 for analytic solutions with slab kernels -/

section Slab
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Prop 16.1 for analytic solutions with a slab kernel**, from the native frame
alone, at every scale and every tolerance below the threshold. No extension of the
flow past a final time is used. -/
theorem nativeCodimTwo_slab_bound' [NeZero (Module.finrank ℝ E)]
    (hnat : NativeCodimTwoRegularity.{u} E) (Y : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M] (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D), IsSolutionOn S →
        OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
        ∀ (K : KernelFunction M) (a T r : ℝ) (p : M), 0 < r →
          Icc (splittingStart T ε r) T ⊆ D.carrier → a ≤ splittingStart T ε r →
          IsEvolvingHeatKernel S.base.metric a T K →
          -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
          IsStronglySplit S.base.metric K T ε r p ((Module.finrank ℝ E : ℤ) - 1) →
          ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T := by
  obtain ⟨ε₁, hε₁, H⟩ := hnat (Y + 1)
  refine ⟨min (1 / 8) (ε₁ / 4), lt_min (by norm_num) (by linarith [hε₁.1]), ?_⟩
  intro ε hεI M _ _ _ _ _ _ D S hS hD hreg K a T r p hr hwin ha hK hN hsplit
  have hε : 0 < ε := hεI.1
  have hsmall : ε < 1 / 4 := (hεI.2.trans (min_le_left _ _)).trans_lt (by norm_num)
  have h2ε : 2 * ε ≤ ε₁ / 2 := by linarith [hεI.2.trans (min_le_right _ _)]
  have h2ε₁ : 2 * ε ≤ ε₁ := by linarith [hε₁.1]
  have hε2 : 2 * ε ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hsmall]⟩
  have hε1 : ε < 1 := by linarith only [hsmall]
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set c := splittingStart T ε r with hc
  have hOld := splitting_time_order (T := T) hε hε1 hr
  have hcT : c < T := hOld.1.trans hOld.2
  have hTD : T ∈ D.carrier := hwin ⟨hcT.le, le_rfl⟩
  have hopen : Ioo c T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hwin)).trans hreg
  have hunit : a ≤ T - r ^ 2 := by
    refine ha.trans ?_
    have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
    have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    simp only [hc, splittingStart]
    linarith only [hh]
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ := exists_band_for_shifted_poles_noExt (T := T) hε hsmall hr
  have hdom : ∀ᶠ τ in 𝓝[≤] T, ∀ t ∈ Icc u v,
      conjugateKernelMeasure S.base.metric K τ p t ≤
        ENNReal.ofReal (3 / 2 : ℝ) • conjugateKernelMeasure S.base.metric K T p t :=
    hK.eventually_conjugateKernelMeasure_le_smul_on_compact_band
      (T := T) (u := u) (v := v) (weightFactor := 3 / 2)
      (ha.trans hu.le) hvT le_rfl (by norm_num : (1 : ℝ) < 3 / 2) p
  have hdomPast := Filter.Eventually.filter_mono (nhdsWithin_mono T Iio_subset_Iic_self) hdom
  have hcarrierPast : ∀ᶠ τ in 𝓝[<] T, τ ∈ D.carrier := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hcT), self_mem_nhdsWithin]
      with τ hτa hτT
    exact hwin ⟨hτa.le, hτT.le⟩
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[<] T) (𝓝[D.carrier] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hcarrierPast⟩
  have hRc : ContinuousOn (fun τ => curvatureRadius S p τ) D.carrier :=
    (continuousOn_curvatureRadius S hS hD hreg).comp
      (f := fun τ : ℝ => (τ, p))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)
  have hRlim : Tendsto (fun τ => curvatureRadius S p τ) (𝓝[<] T)
      (𝓝 (curvatureRadius S p T)) := Filter.Tendsto.comp (hRc T hTD) hId
  let cN := T - r ^ 2 / 2
  have hcN : cN < T := by dsimp only [cN]; linarith only [hr2]
  have hscN : T - r ^ 2 < cN := by dsimp only [cN]; linarith only [hr2]
  have hNlim : Tendsto (fun τ => pointedNashEntropy S.base.metric K (T - r ^ 2) τ p)
      (𝓝[<] T) (𝓝 (pointedNashEntropy S.base.metric K (T - r ^ 2) T p)) := by
    have hh := pointedNashEntropy_continuousOn_fixed_earlier_time hK hunit hscN p T
      ⟨hcN.le, le_rfl⟩
    change Tendsto _ (𝓝[Icc cN T] T) _ at hh
    rw [nhdsWithin_Icc_eq_nhdsLE hcN] at hh
    exact hh.mono_left (nhdsWithin_mono T Iio_subset_Iic_self)
  have hNpoint : -(Y + 1) < pointedNashEntropy S.base.metric K (T - r ^ 2) T p := by
    linarith only [hN]
  have hNnear := hNlim.eventually (eventually_gt_nhds hNpoint)
  have hlower : ∀ᶠ τ in 𝓝[<] T, ENNReal.ofReal (ε * r) ≤ curvatureRadius S p τ := by
    filter_upwards [hgeom, hdomPast, hNnear, self_mem_nhdsWithin]
      with τ hgeo hdomτ hNτ hτT
    change τ < T at hτT
    rcases hgeo with ⟨hρ, hρsq, hbandB, hstartref, hreference⟩
    set ρ := shiftedRadiusNoExt T r τ with hρdef
    have horder := splitting_time_order (T := τ) hε2.1 hε2.2 hρ.1
    have hband : Icc (splittingStart τ (2 * ε) ρ) (splittingEnd τ (2 * ε) ρ) ⊆
        Icc (splittingStart T ε r) (splittingEnd T ε r) :=
      hbandB.trans (Icc_subset_Icc hu.le hv.le)
    have hustart : u ≤ splittingStart τ (2 * ε) ρ := (hbandB ⟨le_rfl, horder.1.le⟩).1
    have hcstart : c < splittingStart τ (2 * ε) ρ := hu.trans_le hustart
    have ha' : a ≤ splittingStart τ (2 * ε) ρ := ha.trans hcstart.le
    have hbudget : (3 / 2 : ℝ) * ε * r ^ 2 ≤ (2 * ε) * ρ ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hρsq hε2.1.le
      nlinarith only [hh]
    have hsplitτ : IsStronglySplit S.base.metric K τ (2 * ε) ρ p
        ((Module.finrank ℝ E : ℤ) - 1) :=
      IsStronglySplit.transfer_pole_radius_of_measure_domination hsplit hK ha' hτT.le hε2
        hr hρ.1 (by norm_num) hband (fun t ht => hdomτ t (hbandB ht)) hbudget
    have hsplitτ₁ := hsplitτ.mono hε2.1 h2ε₁
    -- the cut domain of regular times after `c`
    have hε₁order := splitting_time_order (T := τ) hε₁.1 hε₁.2 hρ.1
    set c₁ := splittingStart τ ε₁ ρ with hc₁
    have hstart_le : splittingStart τ (2 * ε) ρ ≤ c₁ := by
      have hh := (inv_le_inv₀ hε₁.1 hε2.1).mpr h2ε₁
      simp only [hc₁, splittingStart]
      nlinarith only [hh, sq_nonneg ρ]
    have hcc₁ : c < c₁ := hcstart.trans_le hstart_le
    have hc₁τ : c₁ < τ := hε₁order.1.trans hε₁order.2
    have hτJ : τ ∈ D.regular ∩ Ioi c :=
      ⟨hopen ⟨hcc₁.trans hc₁τ, hτT⟩, hcc₁.trans hc₁τ⟩
    let D' := codimTwoRegularCutDomain D c τ hτJ
    let S' : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D' := ⟨S.base⟩
    have hJo : IsOpen (D.regular ∩ Ioi c) := D.regular_isOpen.inter isOpen_Ioi
    have hD' : OrdConnected (D.regular ∩ Ioi c) := by
      refine ⟨fun x hx y hy z hz => ⟨?_, hx.2.trans_le hz.1⟩⟩
      rcases eq_or_lt_of_le hz.1 with rfl | hxz
      · exact hx.1
      rcases eq_or_lt_of_le hz.2 with rfl | hzy
      · exact hy.1
      have hxyD : Icc x y ⊆ D.carrier :=
        hD.out (D.regular_subset hx.1) (D.regular_subset hy.1)
      exact hreg ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hxyD)
        ⟨hxz, hzy⟩)
    have hreg' : interior (D.regular ∩ Ioi c) ⊆ D.regular ∩ Ioi c := interior_subset
    have hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric (D.regular ∩ Ioi c) :=
      isRicciFlowOn_of_isOpen_subset_regular hS hJo inter_subset_left
    let K' : KernelFunction M :=
      intervalHeatKernel S.base.metric hD' hflow.metric_local_extension
    have hK' : IsEvolvingHeatKernelOn S.base.metric (D.regular ∩ Ioi c) K' :=
      isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hD' hflow.metric_local_extension
    have hwin₁ : Icc c₁ τ ⊆ D.regular ∩ Ioi c := fun s hs =>
      ⟨hopen ⟨hcc₁.trans_le hs.1, hs.2.trans_lt hτT⟩, hcc₁.trans_le hs.1⟩
    have hK'slab : IsEvolvingHeatKernel S.base.metric c₁ τ K' := hK' c₁ τ hc₁τ hwin₁
    have hrow : ∀ s, c₁ ≤ s → s < τ → ∀ y, K p τ y s = K' p τ y s := fun s hs hsτ y =>
      hK.eqOn_overlap hK'slab (x := ((τ, p), (s, y)))
        ⟨max_le ((ha.trans hcc₁.le).trans hs) hs, hsτ, le_min hτT.le le_rfl⟩
    have hc₁ref : c₁ ≤ T - r ^ 2 := by
      rw [← hreference]
      have hi : 1 ≤ ε₁⁻¹ := (one_le_inv₀ hε₁.1).mpr hε₁.2.le
      have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg ρ)
      simp only [hc₁, splittingStart]
      linarith only [hh]
    have hrefτ : T - r ^ 2 < τ := by
      rw [← hreference]
      exact sub_lt_self _ (sq_pos_of_pos hρ.1)
    have hN' : -(Y + 1) ≤ pointedNashEntropy S.base.metric K' (τ - ρ ^ 2) τ p := by
      rw [hreference, ← pointedNashEntropy_eq_of_kernel_row_eq S.base.metric
        (hrow (T - r ^ 2) hc₁ref hrefτ)]
      exact hNτ.le
    have hsplit' : IsStronglySplit S.base.metric K' τ ε₁ ρ p
        ((Module.finrank ℝ E : ℤ) - 1) :=
      hsplitτ₁.of_kernel_row_eq fun s hs y => hrow s hs.1 (hs.2.trans_lt hε₁order.2) y
    have hb : ENNReal.ofReal (ε₁ * ρ) ≤ curvatureRadius S' p τ :=
      H M D' S' hD' hreg' hflow K' hK' p τ ρ hρ.1 hwin₁ hN' hsplit'
    have hb' : ENNReal.ofReal (ε₁ * ρ) ≤ curvatureRadius S p τ := by
      unfold curvatureRadius at hb ⊢
      refine parabolicBoundRadius_le_of_left_closure (J := D.regular ∩ Ioi c)
        (inter_subset_left.trans D.regular_subset)
        (fun y => hS.continuousOn_riemannNorm_time y) ?_ hb
      intro s hs hst
      have hsq : (ε₁ * ρ) ^ 2 ≤ ε₁⁻¹ * ρ ^ 2 := by
        have hε₁sq : ε₁ ^ 2 ≤ ε₁⁻¹ := by
          have h1 : ε₁ ^ 2 ≤ 1 := by nlinarith [hε₁.1, hε₁.2]
          exact h1.trans ((one_le_inv₀ hε₁.1).mpr hε₁.2.le)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hε₁sq (sq_nonneg ρ)
      have hlow : c < s := by
        have h1 := (abs_le.mp hst).1
        simp only [hc₁, splittingStart] at hcc₁
        linarith only [h1, hsq, hcc₁]
      rcases le_or_gt s τ with hsτ | hτs
      · exact Or.inl ⟨hopen ⟨hlow, hsτ.trans_lt hτT⟩, hlow⟩
      · refine Or.inr ⟨hτs, fun z hz => ⟨?_, (hcc₁.trans hc₁τ).trans hz.1⟩⟩
        have hτsD : Icc τ s ⊆ D.carrier := hD.out (D.regular_subset hτJ.1) hs
        exact hreg ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hτsD) hz)
    have hρr : r ≤ 2 * ρ := by nlinarith only [hρsq, hρ.1, hr]
    calc
      ENNReal.ofReal (ε * r) ≤ ENNReal.ofReal (ε₁ * ρ) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_le_mul_of_nonneg_left hρr hε.le, h2ε₁, hρ.1]
      _ ≤ curvatureRadius S p τ := hb'
  exact ge_of_tendsto hRlim hlower

/-- **Prop 16.1 in the receiver frame**, from the native frame alone. -/
theorem closedPastThreeSplitUnitRegularity_of_native' {N : Type u} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (hnat : Module.finrank ℝ E = 4 → NativeCodimTwoRegularity.{u} E) :
    ClosedPastThreeSplitUnitRegularityStatement E N := by
  intro _ _ hdim A _
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ε₀, hε₀, H⟩ := nativeCodimTwo_slab_bound' (hnat hdim) A
  refine ⟨ε₀, hε₀, fun η hη D S hS hD hreg K a T p hwin ha hK hN hsplit => ?_⟩
  have hk : ((Module.finrank ℝ E : ℕ) : ℤ) - 1 = 3 := by rw [hdim]; norm_num
  have hN1 : -A ≤ pointedNashEntropy S.base.metric K (T - 1 ^ 2) T p := by
    rw [one_pow]
    exact hN
  have h := H η hη N D S hS hD hreg K a T 1 p one_pos hwin ha hK hN1
    (by rw [hk]; exact hsplit)
  rw [mul_one] at h
  exact (ENNReal.ofReal_le_ofReal (by linarith [hη.1])).trans h

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Prop 16.1 on closed unit sources** (`EpsRegCodimTwoDomainStatement`), from the
native frame alone. -/
theorem epsRegCodimTwoDomain_of_native' [NeZero (Module.finrank ℝ E)]
    (hnat : NativeCodimTwoRegularity.{u} E) : EpsRegCodimTwoDomainStatement.{u} E := by
  intro Y
  obtain ⟨ε₀, hε₀, H⟩ := nativeCodimTwo_slab_bound' hnat Y
  refine ⟨ε₀, hε₀, fun ε hε X r hr hstart hwin hN hsplit => ?_⟩
  exact H ε hε X.data.M X.domain X.data.S X.data.isSolution X.interval X.regular X.kernel
    X.kernelStart X.time r X.data.basepoint hr hwin hstart X.isKernel hN hsplit

/-- **Cor 16.2 on closed unit sources** (`WorkingAssumptionStatement 2`), from the
native frame alone. -/
theorem workingAssumptionTwo_of_native' [NeZero (Module.finrank ℝ E)]
    (hnat : NativeCodimTwoRegularity.{u} E) : WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children (epsRegCodimTwoDomain_of_native' hnat)

/-! ## Over the children of Prop 16.1, without the pole child -/

/-- **Prop 16.1 in the receiver frame over its children**, without the pole child. -/
theorem closedPastThreeSplitUnitRegularity_of_children' {N : Type u} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    ClosedPastThreeSplitUnitRegularityStatement E N :=
  closedPastThreeSplitUnitRegularity_of_native' fun hdim =>
    hTransport hdim (canonicalCodimTwoRegularity_of_geometric_children hStatic hCone)

/-- **Prop 16.1 on closed unit sources over its children**, in dimension four, without
the pole child. -/
theorem epsRegCodimTwoDomain_of_children' (hdim : Module.finrank ℝ E = 4)
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    EpsRegCodimTwoDomainStatement.{u} E :=
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  epsRegCodimTwoDomain_of_native'
    (hTransport hdim (canonicalCodimTwoRegularity_of_geometric_children hStatic hCone))

/-- **Cor 16.2 on closed unit sources over the children**, in dimension four, without
the pole child. -/
theorem workingAssumptionTwo_of_codimTwo_children' (hdim : Module.finrank ℝ E = 4)
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children
    (epsRegCodimTwoDomain_of_children' hdim hTransport hStatic hCone)

end Slab

/-- **Prop 16.1 in the receiver frame with the canonical model**, over the two
geometric children of Prop 16.1 only; neither model transport nor the pole child is
needed. -/
theorem closedPastThreeSplitUnitRegularity_euclidean_of_children' {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ N] [T2Space N]
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    ClosedPastThreeSplitUnitRegularityStatement (EuclideanSpace ℝ (Fin 4)) N :=
  closedPastThreeSplitUnitRegularity_of_native' fun _ =>
    nativeCodimTwoRegularity_euclidean 4
      (canonicalCodimTwoRegularity_of_geometric_children hStatic hCone)

end RicciFlow.Bamler.Structure
