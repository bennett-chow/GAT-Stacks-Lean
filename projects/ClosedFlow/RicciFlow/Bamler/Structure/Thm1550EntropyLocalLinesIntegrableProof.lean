/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesScale
import RicciFlow.Bamler.Structure.NashLowerBoundPiece

/-! # Integrability of the pointed Nash entropy in the scale (Theorem 15.50 (v))

Proof of the child `Thm1550NashIntegrableStatement` (`Thm1550EntropyLocalLinesChildren.lean`),
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX line 5394.

* `thm1550Int_limitNash_anti` (primed setting): at null scales `r ≤ r'` of a limit point,
  `𝒩_z(r'²) ≤ 𝒩_z(r²)`. Take row points `x_k → z`
  (`exists_pointConvergesWithin_of_full_times`); the row entropies converge at both scales
  (`nashTransferEntropyConvergence'`, Theorem 15.45(a)) and are non-increasing in the scale
  (`pointedNashEntropy_antitoneOn_window`, Bamler I Proposition 5.2).
* `thm1550NashIntegrable`: on a window of a far tail (as in `thm1550EntropyScale`), the null
  scales (`thm1550SingularNullAe`, with `ℛ ⊆ ℛ*` from `limitRowRegularStar`) form a measurable
  set `S` of full measure on which `σ ↦ 𝒩_z(σ)` is non-increasing
  (`limitPointedNashRestrict` identifies the window entropy). Hence it is almost everywhere
  measurable on `[τ/2, τ]` (`aemeasurable_restrict_of_antitoneOn`) and bounded there by its
  values at two null scales `σ₀ < τ/2` and `σ₁ ∈ (τ, t(z) - a)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The limit pointed Nash entropy is non-increasing over null scales** (primed setting): for
null scales `0 < r ≤ r'` at a point `z` of the limit, `𝒩_z(r'²) ≤ 𝒩_z(r²)`. -/
theorem thm1550Int_limitNash_anti [NeZero (Module.finrank ℝ E)] {I : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    (τ₀ Y₀ : ℝ) (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T) (z : (P none).flow.SpaceTime) {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hrr : r ^ 2 ≤ r' ^ 2)
    (hb : (z.time : ℝ) - r ^ 2 ∈ (P none).times) (hb' : (z.time : ℝ) - r' ^ 2 ∈ (P none).times)
    (hn : (P none).flow.kernel ⟨_, hb⟩ z.time
        (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
        {y | (⟨⟨_, hb⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (hn' : (P none).flow.kernel ⟨_, hb'⟩ z.time
        (show (z.time : ℝ) - r' ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r')) z.point
        {y | (⟨⟨_, hb'⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) :
    limitPointedNash (P none).flow (Module.finrank ℝ E) z (r' ^ 2) ≤
      limitPointedNash (P none).flow (Module.finrank ℝ E) z (r ^ 2) := by
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated z
  subst hX
  have h0 := nashTransferEntropyConvergence' E P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r' hr' hb'
    hconv hn'
  have h1 := nashTransferEntropyConvergence' E P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r hr hb
    hconv hn
  refine le_of_tendsto_of_tendsto h0 h1 ?_
  filter_upwards [NashSupportRow.eventually_Icc_subset hS (fun k => (ρ k).toNashSupportRow) X
    hb' hconv] with k hIcc
  set tk : ℝ := ((X (some k)).time : ℝ) with htk
  have hanti := pointedNashEntropy_antitoneOn_window (ρ k).isRicciFlowOn (ρ k).isKernel
    (sub_lt_self tk (pow_pos hr' 2)) hIcc ((ρ k).point (X (some k)))
  have hm1 : r ^ 2 ∈ Ioc (0 : ℝ) (tk - (tk - r' ^ 2)) :=
    ⟨pow_pos hr 2, by rw [sub_sub_cancel]; exact hrr⟩
  have hm2 : r' ^ 2 ∈ Ioc (0 : ℝ) (tk - (tk - r' ^ 2)) :=
    ⟨pow_pos hr' 2, by rw [sub_sub_cancel]⟩
  have hmono := hanti hm1 hm2 hrr
  simp only at hmono
  exact hmono

variable (E) in
/-- **`Thm1550NashIntegrableStatement`**, proved. -/
theorem thm1550NashIntegrable : Thm1550NashIntegrableStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS z hz τ hτ hτa
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hR] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have ha0 : a < 0 := hz.2.1.trans hz.2.2
  have hInw := limitRowWindow_nontrivial ha0 hlt hS
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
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
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  have hzw : (z.time : ℝ) ∈ Ioo a 0 := ⟨hz.2.1, hz.2.2⟩
  let zw : (limitRowWindow Z φ R M a none).flow.SpaceTime :=
    limitRowWindowPoint Z φ R M a z.time.2 hzw z.point
  have hstar := limitRowRegularStar E Y Z hlim φ R C hZ a M hS hS.ordConnected_times hInw
    hS.regularPartsCompatible'
  have hnull := thm1550SingularNullAe E Y Z hlim φ R C hZ a M hlt hS z hz
  set f : ℝ → ℝ := fun σ => limitPointedNash R.flow (Module.finrank ℝ E) z σ with hf
  obtain ⟨S, hSae, hSm, hSP⟩ := hnull.exists_measurable_mem
  -- the window form of a null scale, and the identification of the entropy
  have hwin : ∀ r : ℝ, 0 < r → a < (z.time : ℝ) - r ^ 2 → r ^ 2 ∈ S →
      ∃ hbase : (zw.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times,
        (limitRowWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ zw.time
          (show (zw.time : ℝ) - r ^ 2 ≤ zw.time from sub_le_self _ (sq_nonneg r)) zw.point
          {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
              hS.ordConnected_times hInw hS.regularPartsCompatible'} = 0 ∧
        limitPointedNash (limitRowWindow Z φ R M a none).flow (Module.finrank ℝ E) zw
          (r ^ 2) = f (r ^ 2) := by
    intro r hr hra hrS
    have hs : (z.time : ℝ) - r ^ 2 ∈ R.times := hmem _ (by linarith [hz.2.2, sq_nonneg r])
    have hbase : (zw.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
      ⟨⟨by change (z.time : ℝ) - r ^ 2 ≤ 0; linarith [hz.2.2, sq_nonneg r], hra,
        by change (z.time : ℝ) - r ^ 2 < 0; linarith [hz.2.2, pow_pos hr 2]⟩, hs⟩
    refine ⟨hbase, ?_, ?_⟩
    · refine measure_mono_null ?_ (hSP _ hrS (pow_pos hr 2) hra hs)
      intro w hw hreg
      apply hw
      have hregw : (⟨⟨_, hbase⟩, w⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∈
          (limitRowWindow Z φ R M a none).flow.regularPart :=
        (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft _).mpr hreg
      exact hstar hregw
    · exact limitPointedNashRestrict R.flow inter_subset_right hI hIl hJ hopen hleft
        (Module.finrank ℝ E) zw (r ^ 2) hbase
  have hkey : ∀ σ ∈ S, ∀ σ' ∈ S, 0 < σ → σ ≤ σ' → a < (z.time : ℝ) - σ' → f σ' ≤ f σ := by
    intro σ hσS σ' hσ'S hσ0 hσσ' hσ'a
    have hσ'0 : 0 < σ' := hσ0.trans_le hσσ'
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ σ = r ^ 2 :=
      ⟨Real.sqrt σ, Real.sqrt_pos.2 hσ0, (Real.sq_sqrt hσ0.le).symm⟩
    obtain ⟨r', hr', rfl⟩ : ∃ r : ℝ, 0 < r ∧ σ' = r ^ 2 :=
      ⟨Real.sqrt σ', Real.sqrt_pos.2 hσ'0, (Real.sq_sqrt hσ'0.le).symm⟩
    obtain ⟨hb, hn, he⟩ := hwin r hr (by linarith) hσS
    obtain ⟨hb', hn', he'⟩ := hwin r' hr' hσ'a hσ'S
    rw [← he, ← he']
    exact thm1550Int_limitNash_anti E (limitRowWindow Z φ R M a)
      (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hS hInw 1 Y one_pos
      (limitRowWindowNashSupportRow' Z φ R M a) ⟨0, fun _ => le_rfl⟩ zw hr hr' hσσ' hb hb'
      hn hn'
  have hSc : volume Sᶜ = 0 := mem_ae_iff.1 hSae
  have hex : ∀ u v : ℝ, u < v → ∃ σ ∈ S, σ ∈ Ioo u v := by
    intro u v huv
    by_contra! h
    have hsub : Ioo u v ⊆ Sᶜ := fun σ hσ hσS => h σ hσS hσ
    have h0 := measure_mono_null hsub hSc
    rw [Real.volume_Ioo] at h0
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 huv)).ne' h0
  obtain ⟨σ₀, hσ₀S, hσ₀⟩ := hex (τ / 4) (τ / 2) (by linarith)
  obtain ⟨σ₁, hσ₁S, hσ₁⟩ := hex τ ((z.time : ℝ) - a) (by linarith)
  have hbd : ∀ σ ∈ S, σ ∈ Ioc (τ / 2) τ → ‖f σ‖ ≤ |f σ₀| + |f σ₁| := by
    intro σ hσS hσ
    have h1 : f σ ≤ f σ₀ := hkey σ₀ hσ₀S σ hσS (by linarith [hσ₀.1])
      (by linarith [hσ₀.2, hσ.1]) (by linarith [hσ.2])
    have h2 : f σ₁ ≤ f σ := hkey σ hσS σ₁ hσ₁S (by linarith [hσ.1])
      (by linarith [hσ₁.1, hσ.2]) (by linarith [hσ₁.2])
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_abs_self (f σ₀), neg_abs_le (f σ₁), le_abs_self (f σ₁),
      neg_abs_le (f σ₀)]
  have hanti : AntitoneOn f (S ∩ Ioc (τ / 2) τ) := by
    intro σ hσ σ' hσ' hle
    exact hkey σ hσ.1 σ' hσ'.1 (by linarith [hσ.2.1]) hle (by linarith [hσ'.2.2])
  have hmeas : AEMeasurable f (volume.restrict (S ∩ Ioc (τ / 2) τ)) :=
    aemeasurable_restrict_of_antitoneOn (hSm.inter measurableSet_Ioc) hanti
  have hset : (S ∩ Ioc (τ / 2) τ : Set ℝ) =ᵐ[volume] Ioc (τ / 2) τ :=
    inter_ae_eq_right_of_ae_eq_univ (ae_eq_univ.2 hSc)
  rw [Measure.restrict_congr_set hset] at hmeas
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine ⟨hmeas.aestronglyMeasurable,
    HasFiniteIntegral.restrict_of_bounded (C := |f σ₀| + |f σ₁|) measure_Ioc_lt_top ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hSae] with σ hσS hσ using hbd σ hσS hσ

end RicciFlow.Bamler.Structure
