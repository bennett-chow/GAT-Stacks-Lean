/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRadiusW1WindowSurvivalChartSplit
import RicciFlow.Bamler.Structure.LimitRowRadiusW1WindowBaseProof
import RicciFlow.Bamler.Structure.LimitRowWindowLimitDensity
import RicciFlow.Bamler.MetricFlow.RegularSpacetimeTimeRestriction

/-! # `L3-W` over the no-early-death child `L3-W-V`, and `K′` over `L3-W-V` alone

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7262–7286; Bamler II, arXiv:2008.09298v2,
`Thm_conv_parab_nbhd` (Theorem 9.58, `thm924`), clause (b).

`limitRowRadiusW1WindowSurvival'_of_density` proves `L3-W`
(`LimitRowRadiusW1WindowSurvivalStatement'`) from `L3-W-V`
(`LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement`). *Proof.* Suppose
`T* ≤ -a - t₀`. Then `T* < (ρ'/2)²`, the window top `s' = -a/2` exceeds `t₀ + T*`, and clause (b)
at `D' = ρ'/4` with `v^∞ = limitRowStarDensity` (`limitRowWindowLimitDensity`) gives
`v^∞ → 0` along the worldlines of `B(z, ρ'/4)` as `t ↗ t₀ + T*`. The window limit
`lrwcP … none` is `R` restricted to `(Iic 0 ∩ Ioo a₀ 0) ∩ R.times`; its regular part is that of
`R` in the slab (`restrictRegularPartHomeomorph`) and survival agrees in both directions
(`survivesTo_restrictRegularPart_iff`). So the worldline of `y = z` in `R` survives on
`[t₀, t₀ + T*)` (from the unscathed `P°`) and `v^∞(y(t)) → 0` as `t ↗ t₀ + T* < 0`, contradicting
`L3-W-V`.

The corollaries `limitRowRadiusW1WindowSurvivalChart'_of_density` (`L34-W`),
`limitRowRadiusW1PointCapture'_of_density` (`K′-C`) and `limitRowRadiusW1PointKernel'_of_density`
(`K′`) rest on `L3-W-V` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`L3-W` over `L3-W-V`.** See the module docstring. -/
theorem limitRowRadiusW1WindowSurvival'_of_density
    (hV : LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E) :
    LimitRowRadiusW1WindowSurvivalStatement'.{u} E := by
  intro _ Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ a₀ ha₀ M hlt
    hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm
    hb
  by_contra hle
  have hle' : Tstar ≤ -a - t₀ := not_lt.1 hle
  have hTpos : 0 < Tstar := hTs.1
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r' : ℝ, r' ≤ 0 → r' ∈ R.times := fun r' h' => by rw [hR]; exact h'
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hInR : R.times.Nontrivial := by rw [hR]; exact thm1560_nontrivial_Iic
  have hc := thm1560_compat hZ
  -- the window `(Iic 0 ∩ Ioo a₀ 0) ∩ R.times` as an open time restriction of `R`
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ t : ℝ, a₀ < t → t < 0 → t ∈ (Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times :=
    fun t h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem t h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times) : Set R.times) =
        {t : R.times | a₀ < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times) t := by
    intro t
    have h1 : a₀ < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a₀ + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (a₀ + t) / 2 < (t : ℝ) by linarith⟩
  have hcJ := hS.regularPartsCompatible' none
  let eW := restrictRegularPartHomeomorph (F := R.flow)
    (inter_subset_right : (Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times ⊆ R.times) hJ hopen hleft
  let xw : (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times ⊆ R.times)).regularPart := ⟨z, h⟩
  have hyt : ((((eW xw).val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t₀ := hzt
  -- clause (b) at `D' = ρ'/4` for `v^∞ = limitRowStarDensity`
  have hTlt : Tstar < (ρ' / 2) ^ 2 := by linarith
  have hT0 : t₀ + Tstar < 0 := by linarith
  have hguard : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo a₀ 0, (z.time : ℝ) + Tstar < s' :=
    ⟨-a / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
  have hsup := hb hTlt hguard (ρ' / 4) (by linarith) _
    (limitRowWindowLimitDensity (E := E) Y Z (φ ∘ σ) R hR M a₀ ((z.time : ℝ) + Tstar))
  -- survival of `z` in the window on `[t₀, t₀ + T*)`, then in `R`
  have hsurvW : ∀ t ∈ Ico t₀ (t₀ + Tstar), t ∈ (lrwcRS hS hIn).survivalTimes ⟨z, h⟩ := by
    intro t ht
    refine hU.2 ⟨z, h⟩ (RicciFlowSpacetime.mem_sliceBall_self _ (by positivity)) ⟨⟨?_, ?_⟩, ?_⟩
    · change (z.time : ℝ) - (ρ' / 2) ^ 2 < t
      rw [hzt]
      nlinarith [ht.1, pow_pos (half_pos hρ') 2]
    · change t < (z.time : ℝ) + Tstar
      rw [hzt]
      exact ht.2
    · exact hJmem t (by linarith [ht.1]) (by linarith [ht.2])
  have hsurvR : Ico ((((eW xw).val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ)
      (t₀ + Tstar) ⊆ (thm1560Spacetime R.flow hI hInR hc).survivalTimes (eW xw).val := by
    rw [hyt]
    intro t ht
    obtain ⟨zW, hzW⟩ := hsurvW t ht
    exact ⟨(eW zW).val, (survivesTo_restrictRegularPart_iff inter_subset_right hJ hopen hleft
      hI hInR (hIn none) hc hcJ xw zW t).mp hzW⟩
  refine hV Y Z hlim hA φ R C hZ hI hInR hc (eW xw).val (t₀ + Tstar) (by rw [hyt]; linarith) hT0
    hsurvR ?_
  -- `v^∞ → 0` along the worldline of `y` in `R`
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hsup ε hε
  refine ⟨min δ Tstar, lt_min hδ hTpos, fun t ht y' hy' zR hzR => ?_⟩
  rw [mem_singleton_iff] at hy'
  rw [hy'] at hzR
  have hm1 := min_le_left δ Tstar
  have hm2 := min_le_right δ Tstar
  have ht1 : t₀ + Tstar - δ < t := by linarith [ht.1]
  have ht2 : t₀ < t := by linarith [ht.1]
  have ht3 : t < t₀ + Tstar := ht.2
  have htime : ((zR : R.flow.SpaceTime).time : ℝ) = t := hzR.time_eq
  have htJ : ((zR : R.flow.SpaceTime).time : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioo a₀ 0) ∩ R.times := by
    rw [htime]
    exact hJmem t (by linarith) (by linarith)
  have hez : (eW (eW.symm ⟨zR, htJ⟩)).val = zR := congrArg Subtype.val (eW.apply_symm_apply _)
  have hsJ : (lrwcRS hS hIn).SurvivesTo ⟨z, h⟩ t (eW.symm ⟨zR, htJ⟩) := by
    refine (survivesTo_restrictRegularPart_iff inter_subset_right hJ hopen hleft hI hInR (hIn none)
      hc hcJ xw (eW.symm ⟨zR, htJ⟩) t).mpr ?_
    rw [hez]
    exact hzR
  have hval := hd t ⟨by rw [hzt]; exact ht1, by rw [hzt]; exact ht3⟩ ⟨z, h⟩
    (RicciFlowSpacetime.mem_sliceBall_self _ (by positivity)) _ hsJ
  rw [← hez]
  exact hval

/-- **`L34-W` over `L3-W-V`** (`L4a″-W` proved). -/
theorem limitRowRadiusW1WindowSurvivalChart'_of_density
    (hV : LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E) :
    LimitRowRadiusW1WindowSurvivalChartStatement'.{u} E :=
  limitRowRadiusW1WindowSurvivalChart'_of_survival (limitRowRadiusW1WindowSurvival'_of_density hV)

/-- **`K′-C` over `L3-W-V`** (`L1-W` proved). -/
theorem limitRowRadiusW1PointCapture'_of_density
    (hV : LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E) :
    LimitRowRadiusW1PointCaptureStatement'.{u} E :=
  limitRowRadiusW1PointCapture'_of_children limitRowRadiusW1WindowBase'
    (limitRowRadiusW1WindowSurvivalChart'_of_density hV)

/-- **`K′` over `L3-W-V`.** -/
theorem limitRowRadiusW1PointKernel'_of_density
    (hV : LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E) :
    LimitRowRadiusW1PointKernelStatement'.{u} E :=
  limitRowRadiusW1PointKernel'_of_capture (limitRowRadiusW1PointCapture'_of_density hV)

end RicciFlow.Bamler.Structure
