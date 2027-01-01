/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesNullAe
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesChaining

/-! # Theorem 15.45(c), averaged (Theorem 15.50 (v))

Proof of the child `Thm1550EntropyScaleStatement` (`Thm1550EntropyLocalLinesChildren.lean`),
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX line 5394:
`(2/τ') ∫_{τ'/2}^{τ'} 𝒩_x → 0` for `x ∈ ℛ`.

Work in the window `(a, 0)` given by the statement. Theorem 15.45(c)′
(`nashSmallScaleLowerBound'_proved`) gives `δ > 0` with `𝒩_x(r²) ≥ -ε` for `r < δ` when
`ν_{x; t(x) - r²}(𝒮*) = 0`. This holds for almost every `r²`: `ν(𝒮) = 0` almost everywhere
(`thm1550SingularNullAe`) and `ℛ ⊆ ℛ*` (`limitRowRegularStar`), so `𝒮* ⊆ 𝒮` on the window;
`𝒩` is the same in the window (`limitPointedNashRestrict`). For
`τ = min(δ², t(x) - a) / 2`, `𝒩_x ≥ -ε` almost everywhere on `[τ/2, τ]`; the interval integral
is `≥ -ε τ / 2` if `𝒩_x` is integrable there and `0` otherwise.

`thm1550EntropyLocalLines_of_open` closes M2 (`Thm1550EntropyLocalLinesStatement`) over the three
open children `Thm1550NashIntegrableStatement`, `Thm1550EntropyBallStatement` and
`Thm1550LocalUniformLinesStatement`, with the proved `thm1550EntropyScale`,
`thm1550SingularNullAe` and `thm1550CompactLineChaining`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **An interval integral of an almost-everywhere bounded-below function.** If `f ≥ -ε`
almost everywhere on `[c, d]`, `c ≤ d`, `ε ≥ 0`, then `∫_c^d f ≥ -ε (d - c)`, whether or not
`f` is integrable. -/
theorem thm1550_intervalIntegral_ge {f : ℝ → ℝ} {c d ε : ℝ} (hcd : c ≤ d) (hε : 0 ≤ ε)
    (h : ∀ᵐ σ : ℝ, σ ∈ Icc c d → -ε ≤ f σ) : -(ε * (d - c)) ≤ ∫ σ in c..d, f σ := by
  by_cases hf : IntervalIntegrable f volume c d
  · have hae : (fun _ => -ε) ≤ᵐ[volume.restrict (Icc c d)] f := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      exact h
    have hle := intervalIntegral.integral_mono_ae_restrict hcd intervalIntegrable_const hf hae
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  · rw [intervalIntegral.integral_undef hf]
    have : 0 ≤ ε * (d - c) := mul_nonneg hε (by linarith)
    linarith

variable (E) in
/-- **`Thm1550EntropyScaleStatement`**, proved. -/
theorem thm1550EntropyScale : Thm1550EntropyScaleStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS x hx ε hε
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hR] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have ha0 : a < 0 := hx.2.1.trans hx.2.2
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
  have hxw : (x.time : ℝ) ∈ Ioo a 0 := ⟨hx.2.1, hx.2.2⟩
  let xw : (limitRowWindow Z φ R M a none).flow.SpaceTime :=
    limitRowWindowPoint Z φ R M a x.time.2 hxw x.point
  have hxwR : xw ∈ (limitRowWindow Z φ R M a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z φ R hR M a _ hxw _ hx.1
  obtain ⟨δ, hδ, hB⟩ := nashSmallScaleLowerBound'_proved E (limitRowWindow Z φ R M a)
    (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hS hInw 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ R M a) ⟨0, fun _ => le_rfl⟩ xw hxwR
    (limitRowWindow_htop xw) ε hε
  have hstar := limitRowRegularStar E Y Z hlim φ R C hZ a M hS hS.ordConnected_times hInw
    hS.regularPartsCompatible'
  have hnull := thm1550SingularNullAe E Y Z hlim φ R C hZ a M hlt hS x hx
  set τ : ℝ := min (δ ^ 2) ((x.time : ℝ) - a) / 2 with hτ
  have hτ0 : 0 < τ := by
    have : 0 < min (δ ^ 2) ((x.time : ℝ) - a) := lt_min (by positivity) (by linarith [hx.2.1])
    positivity
  have hτδ : τ < δ ^ 2 := by
    have := min_le_left (δ ^ 2) ((x.time : ℝ) - a)
    have : 0 < δ ^ 2 := by positivity
    rw [hτ]
    linarith
  have hτa : τ < (x.time : ℝ) - a := by
    have := min_le_right (δ ^ 2) ((x.time : ℝ) - a)
    have : 0 < (x.time : ℝ) - a := by linarith [hx.2.1]
    rw [hτ]
    linarith
  refine ⟨τ, hτ0, by linarith, ?_⟩
  have hae : ∀ᵐ σ : ℝ, σ ∈ Icc (τ / 2) τ →
      -ε ≤ limitPointedNash R.flow (Module.finrank ℝ E) x σ := by
    filter_upwards [hnull] with σ hσ hmemσ
    have hσ0 : 0 < σ := by linarith [hmemσ.1]
    have hσa : a < (x.time : ℝ) - σ := by linarith [hmemσ.2]
    have hs : (x.time : ℝ) - σ ∈ R.times := hmem _ (by linarith [hx.2.2])
    have h0 := hσ hσ0 hσa hs
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ σ = r ^ 2 :=
      ⟨Real.sqrt σ, Real.sqrt_pos.2 hσ0, (Real.sq_sqrt hσ0.le).symm⟩
    have hrδ : r < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le (by linarith [hmemσ.2])
    have hbase : (xw.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
      ⟨⟨by change (x.time : ℝ) - r ^ 2 ≤ 0; linarith [hx.2.2], hσa,
        by change (x.time : ℝ) - r ^ 2 < 0; linarith [hx.2.2]⟩, hs⟩
    have hnullw : (limitRowWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ xw.time
        (show (xw.time : ℝ) - r ^ 2 ≤ xw.time from sub_le_self _ (sq_nonneg r)) xw.point
        {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
          smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
            hS.ordConnected_times hInw hS.regularPartsCompatible'} = 0 := by
      refine measure_mono_null ?_ h0
      intro w hw hreg
      apply hw
      have hregw : (⟨⟨_, hbase⟩, w⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∈
          (limitRowWindow Z φ R M a none).flow.regularPart :=
        (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft _).mpr hreg
      exact hstar hregw
    have hN := hB r hr hrδ hbase hnullw
    have heq := limitPointedNashRestrict R.flow inter_subset_right hI hIl hJ hopen hleft
      (Module.finrank ℝ E) xw (r ^ 2) hbase
    exact hN.trans_eq heq
  have h : -(ε * (τ - τ / 2)) ≤
      ∫ σ in τ / 2..τ, limitPointedNash R.flow (Module.finrank ℝ E) x σ :=
    thm1550_intervalIntegral_ge (by linarith) hε.le hae
  unfold thm1550IntNash
  have : ε * (τ - τ / 2) ≤ ε * τ := by nlinarith
  linarith

variable (E) in
/-- **M2 (`Thm1550EntropyLocalLinesStatement`) over its three open children.** -/
theorem thm1550EntropyLocalLines_of_open {k : ℕ}
    (hInt : Thm1550NashIntegrableStatement.{u} E)
    (hBall : Thm1550EntropyBallStatement.{u} E)
    (hLoc : Thm1550LocalUniformLinesStatement.{u} E k) :
    Thm1550EntropyLocalLinesStatement.{u} E k :=
  thm1550EntropyLocalLines_of_children E (thm1550EntropyScale E) hInt
    (thm1550SingularNullAe E) hBall hLoc thm1550CompactLineChaining

end RicciFlow.Bamler.Structure
