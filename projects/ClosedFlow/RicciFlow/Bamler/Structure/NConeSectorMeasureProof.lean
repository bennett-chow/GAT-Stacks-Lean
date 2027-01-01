/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeSectorGen
import RicciFlow.Bamler.Structure.ConeLimitConeLinkMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # The cone-measure identity through the cone sector map

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5777), as used at line 7316.

This file proves `NConeSectorMeasureStatementGen E n`. Write `Φ = cone ∘ (γ × id)`.

* `lintegral_cone_sector_eq` (generic): if `γ` is continuous and `ℓ`-periodic and carries
  Lebesgue measure on `[0, ℓ)` to the link measure restricted to `range γ`, the cone map is
  injective and continuous off the vertex and pushes the cone measure with density `ρ₀(r, u)`
  to `ν` on its image, then integrating `f ∘ Φ` against the sector density `1_{[0,ℓ)×(0,∞)} ρ₀`
  is integrating `f` against `ν` on `Φ '' sector`. The image `cone '' (range γ × (0, ∞) × ℝᵏ)`
  is measurable as a countable union of compact sets.
* `nConeSectorMeasureGen_proved`: the frozen statement, with `ρ₀ = splitConeDensityGen n 1` and
  the identity `nSplitConeDensity (n - 2) = 1_{sector} · splitConeDensityGen n 1`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **Generic cone-sector measure transfer.** See the module docstring. -/
theorem lintegral_cone_sector_eq {L Lim : Type*} [TopologicalSpace L] [MeasurableSpace L]
    [BorelSpace L] [T2Space L] [TopologicalSpace Lim] [MeasurableSpace Lim] [BorelSpace Lim]
    [T2Space Lim] {k : ℕ} (μL : Measure L) [SFinite μL] (ν : Measure Lim) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {γ : ℝ → L} (hγc : Continuous γ) (hper : Function.Periodic γ ℓ)
    (hvol : μL.restrict (range γ) = Measure.map γ (volume.restrict (Ico 0 ℓ)))
    {cone : L × ℝ × EuclideanSpace ℝ (Fin k) → Lim} (hinj : InjOn cone {p | 0 < p.2.1})
    (hcont : ContinuousOn cone {p | 0 < p.2.1})
    {ρ0 : ℝ × EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hρ0 : Measurable ρ0)
    (hcm : Measure.map cone
        (((μL.prod volume).withDensity fun p => ρ0 p.2).restrict {p | 0 < p.2.1}) =
      ν.restrict (cone '' {p | 0 < p.2.1}))
    {δ : NSplitConeModel k → ℝ≥0∞}
    (hδ : ∀ p, δ p = (Ico 0 ℓ ×ˢ (Ioi 0 ×ˢ univ)).indicator (fun p => ρ0 p.2) p)
    {f : Lim → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (cone (γ p.1, p.2.1, p.2.2)) ∂(volume.withDensity δ) =
      ∫⁻ x in (fun p : NSplitConeModel k => cone (γ p.1, p.2.1, p.2.2)) '' nConeSector k ℓ,
        f x ∂ν := by
  obtain ⟨A, hA⟩ : ∃ A : Set (ℝ × EuclideanSpace ℝ (Fin k)), A = Ioi 0 ×ˢ univ := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ measurableSet_Ioi.prod MeasurableSet.univ
  have hRc : IsCompact (range γ) := by
    rw [← hper.image_Icc hℓ 0, zero_add]
    exact isCompact_Icc.image hγc
  have hRm : MeasurableSet (range γ) := hRc.isClosed.measurableSet
  obtain ⟨P, hP⟩ : ∃ P : Set (L × ℝ × EuclideanSpace ℝ (Fin k)), P = {p | 0 < p.2.1} :=
    ⟨_, rfl⟩
  have hPm : MeasurableSet P :=
    hP ▸ measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  rw [← hP] at hinj hcont hcm
  obtain ⟨T, hT⟩ : ∃ T : Set (L × ℝ × EuclideanSpace ℝ (Fin k)), T = range γ ×ˢ A :=
    ⟨_, rfl⟩
  have hTm : MeasurableSet T := hT ▸ hRm.prod hAm
  have hTP : T ⊆ P := by
    rintro p hp
    rw [hT, hA] at hp
    rw [hP]
    exact hp.2.1
  have hgm : Measurable (Prod.map γ (id : ℝ × EuclideanSpace ℝ (Fin k) → _)) :=
    hγc.measurable.prodMap measurable_id
  obtain ⟨W, hW⟩ : ∃ W : Measure (L × ℝ × EuclideanSpace ℝ (Fin k)),
      W = (μL.prod volume).withDensity fun p => ρ0 p.2 := ⟨_, rfl⟩
  rw [← hW] at hcm
  -- the sector measure
  have hμ : (volume.withDensity δ : Measure (NSplitConeModel k)) =
      ((volume.restrict (Ico 0 ℓ)).prod (volume.restrict A)).withDensity
        (fun p => ρ0 p.2) := by
    have hδf : δ = (Ico 0 ℓ ×ˢ A).indicator (fun p => ρ0 p.2) := by
      rw [hA]
      exact funext hδ
    rw [hδf, withDensity_indicator (measurableSet_Ico.prod hAm),
      Measure.volume_eq_prod ℝ (ℝ × EuclideanSpace ℝ (Fin k)), Measure.prod_restrict]
  -- pushing forward by `γ × id`
  have hmapg : Measure.map (Prod.map γ id) (volume.withDensity δ) = W.restrict T := by
    rw [hμ]
    have h1 : (fun p : NSplitConeModel k => ρ0 p.2) =
        (fun p : L × ℝ × EuclideanSpace ℝ (Fin k) => ρ0 p.2) ∘ Prod.map γ id := rfl
    have hρm : Measurable fun p : L × ℝ × EuclideanSpace ℝ (Fin k) => ρ0 p.2 :=
      hρ0.comp measurable_snd
    rw [h1, map_withDensity_comp hgm.aemeasurable hρm,
      ← Measure.map_prod_map _ _ hγc.measurable measurable_id, ← hvol, Measure.map_id,
      hW, restrict_withDensity hTm, hT, ← Measure.prod_restrict]
  -- pushing forward by the cone map
  have hcone_ae : AEMeasurable cone (W.restrict P) := hcont.aemeasurable hPm
  have hpre : cone ⁻¹' (cone '' T) ∩ P = T := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, hqp⟩, hp⟩
      rw [← hinj (hTP hq) hp hqp]
      exact hq
    · intro hp
      exact ⟨⟨p, hp, rfl⟩, hTP hp⟩
  have hmeasT : MeasurableSet (cone '' T) := by
    have hTU : T = ⋃ m : ℕ, range γ ×ˢ (Icc ((m + 1 : ℝ))⁻¹ (m + 1) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (m + 1)) := by
      rw [hT, hA]
      ext ⟨x, r, u⟩
      simp only [mem_prod, mem_iUnion, mem_Ioi, mem_univ, and_true, mem_Icc,
        Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨hx, hr⟩
        obtain ⟨m, hm⟩ := exists_nat_ge (max r (max r⁻¹ ‖u‖))
        have h1 : r ≤ m := (le_max_left _ _).trans hm
        have h2 : r⁻¹ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
        have h3 : ‖u‖ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
        refine ⟨m, hx, ⟨?_, by linarith⟩, by linarith⟩
        rw [inv_le_comm₀ (by positivity) hr]
        exact h2.trans (by linarith)
      · rintro ⟨m, hx, ⟨h1, -⟩, -⟩
        exact ⟨hx, lt_of_lt_of_le (by positivity) h1⟩
    rw [hTU, image_iUnion]
    refine MeasurableSet.iUnion fun m => ?_
    refine (IsCompact.image_of_continuousOn (hRc.prod (isCompact_Icc.prod
      (isCompact_closedBall _ _))) (hcont.mono ?_)).isClosed.measurableSet
    rintro p ⟨-, h1, -⟩
    rw [hP]
    exact lt_of_lt_of_le (by positivity) h1.1
  have hB : Measure.map cone (W.restrict T) = ν.restrict (cone '' T) := by
    calc Measure.map cone (W.restrict T)
        = Measure.map cone ((W.restrict P).restrict (cone ⁻¹' (cone '' T))) := by
          rw [Measure.restrict_restrict' hPm, hpre]
      _ = (Measure.map cone (W.restrict P)).restrict (cone '' T) :=
          (Measure.restrict_map_of_aemeasurable hcone_ae hmeasT).symm
      _ = ν.restrict (cone '' T) := by
          rw [hcm, Measure.restrict_restrict_of_subset (image_mono hTP)]
  -- the image of the sector
  have himage : (fun p : NSplitConeModel k => cone (γ p.1, p.2.1, p.2.2)) '' nConeSector k ℓ =
      cone '' T := by
    have hsec : nConeSector k ℓ = {p | 0 < p.2.1} ∩ {p | p.1 ∈ Ico 0 ℓ} := rfl
    rw [hT, hA, hsec]
    ext x
    constructor
    · rintro ⟨⟨θ, r, u⟩, ⟨hr, -⟩, rfl⟩
      exact ⟨(γ θ, r, u), ⟨mem_range_self θ, hr, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨z, r, u⟩, ⟨⟨θ, rfl⟩, hr, -⟩, rfl⟩
      obtain ⟨θ', hθ', hγθ⟩ := hper.exists_mem_Ico₀ hℓ θ
      exact ⟨(θ', r, u), ⟨hr, hθ'⟩, by simp only [hγθ]⟩
  have hc' : AEMeasurable cone (Measure.map (Prod.map γ id) (volume.withDensity δ)) := by
    rw [hmapg]
    exact (hcont.mono hTP).aemeasurable hTm
  have hΦ : AEMeasurable (fun p : NSplitConeModel k => cone (γ p.1, p.2.1, p.2.2))
      (volume.withDensity δ) :=
    hc'.comp_aemeasurable hgm.aemeasurable
  have hmapΦ : Measure.map (fun p : NSplitConeModel k => cone (γ p.1, p.2.1, p.2.2))
      (volume.withDensity δ) = ν.restrict (cone '' T) := by
    have hfun : (fun p : NSplitConeModel k => cone (γ p.1, p.2.1, p.2.2)) =
        cone ∘ Prod.map γ id := rfl
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hc' hgm.aemeasurable, hmapg, hB]
  rw [← lintegral_map' hf.aemeasurable hΦ, hmapΦ, himage]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cone-measure identity through the cone sector map, dimension `n`** (Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777, used at line 7316): the frozen
`NConeSectorMeasureStatementGen E n`. -/
theorem nConeSectorMeasureGen_proved (n : ℕ) : NConeSectorMeasureStatementGen.{u} E n := by
  intro hn X y t S ℓ γ hγ
  let _ : MeasurableSpace S.Link := borel S.Link
  have _ : BorelSpace S.Link := ⟨rfl⟩
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  intro f hf
  have _ : SigmaFinite (riemannianVolumeMeasure (𝓡 1) S.Link S.linkMetric) :=
    riemannianVolumeMeasure_sigmaFinite _
  have hk : ((n - 2 : ℕ) : ℝ) + 2 = n := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  have hτ : 0 < 4 * Real.pi * S.age := by
    have := S.age_pos
    positivity
  have hpow : (4 * Real.pi * S.age) ^ (-(((n - 2 : ℕ) : ℝ) + 2) / 2) =
      (4 * Real.pi * S.age)⁻¹ ^ ((n : ℝ) / 2) := by
    rw [hk, neg_div, Real.rpow_neg hτ.le, Real.inv_rpow hτ.le]
  refine lintegral_cone_sector_eq (k := n - 2)
    (riemannianVolumeMeasure (𝓡 1) S.Link S.linkMetric) _ hγ.length_pos
    hγ.smooth.continuous hγ.periodic hγ.volume_eq S.cone_injOn S.cone_continuousOn
    (ρ0 := fun q => ENNReal.ofReal (splitConeDensityGen n 1 (n - 2) S.entropy S.age q.1 q.2))
    ?_ S.cone_measure
    (δ := fun p => ENNReal.ofReal (nSplitConeDensity (n - 2) ℓ S.entropy S.age p)) ?_ hf
  · refine (Continuous.measurable ?_).ennreal_ofReal
    unfold splitConeDensityGen
    fun_prop
  · rintro ⟨θ, r, u⟩
    by_cases hθ : θ ∈ Ico 0 ℓ
    · by_cases hr : 0 < r
      · rw [indicator_of_mem (show ((θ, r, u) : NSplitConeModel (n - 2)) ∈
          Ico 0 ℓ ×ˢ (Ioi 0 ×ˢ univ) from ⟨hθ, hr, mem_univ _⟩)]
        simp only [nSplitConeDensity, splitConeDensityGen, nSplitConePotential,
          heatNormalizationGen, indicator_of_mem hθ, Pi.one_apply, one_mul, pow_one,
          max_eq_left hr.le]
        rw [hpow, neg_add']
        congr 1
        ring
      · rw [indicator_of_notMem (fun h => hr h.2.1)]
        simp only [nSplitConeDensity, max_eq_right (not_lt.mp hr), mul_zero,
          ENNReal.ofReal_zero]
    · rw [indicator_of_notMem (fun h => hθ h.1)]
      simp only [nSplitConeDensity, indicator_of_notMem hθ, zero_mul, ENNReal.ofReal_zero]

end RicciFlow.Bamler.Structure
