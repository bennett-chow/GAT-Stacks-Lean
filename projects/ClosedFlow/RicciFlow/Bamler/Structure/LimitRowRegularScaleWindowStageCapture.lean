/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStageExists
import RicciFlow.Bamler.MetricFlow.ParabolicLimitStageIdentification
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # The shared stage capture of Theorem 9.24 at a time past the base

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202), proof of
Claim 9.24.1 (l.6232–6275).

`lrws_exists_stageIdentification` rebuilds, from the hypotheses and the outputs of Theorem 9.24
at a limit point `x_∞` (`thm924`: `P°(x_∞; D, -T⁻, T*)` unscathed and in `R*`), a parabolic stage
(`exists_parabolicStage`) and, along a further subsequence, the stage identification
(`exists_stageIdentification`) on a window `(a, T*')` with `σ₀ < T*'` for a prescribed
`σ₀ ∈ (0, T*)`. Its field `tendsto_within` is Claim 9.24.1(b) at the relative time `σ₀`. It is
the capture lemma shared by the window children `L4a′` and `L3`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The shared stage capture** (Theorem 9.24, Claim 9.24.1, TeX l.6232–6275). In the setting
of Section 9.4, let `x_n → x_∞` within `C` with the row hypotheses of Theorem 9.24, and let
`P°(x_∞; D, -T⁻, T*)` be unscathed and in `R*` (the outputs of `thm924`). For `0 < D' < D`, a
backward time `-T⁻ < a < 0` with room in `I^∞` below `t(x_∞) + a`, a time of `I^∞` at or after
`t(x_∞) + T*` and `0 < σ₀ < T* ≤ T⁺`, there is a stage `St` with a stage identification on
`(a, T*')`, `σ₀ < T*'`, along a further subsequence. -/
theorem lrws_exists_stageIdentification {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp Cc c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hx : xInf ∈ (P none).flow.regularPart) {Tstar : ℝ}
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D Tm Tstar)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
        D Tm Tstar ⊆ smoothSet C J hI hIn hcompat)
    {D' a σ₀ : ℝ} (hD'0 : 0 < D') (hD' : D' < D) (ha : -Tm < a) (ha0 : a < 0)
    (hroom : ∃ s ∈ I none, s < (xInf.time : ℝ) + a)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) + Tstar ≤ s)
    (hσ₀ : 0 < σ₀) (hσT : σ₀ < Tstar) (hTp : Tstar ≤ Tp) :
    ∃ b r : ℝ, ∃ St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r, ∃ Tstar' : ℝ,
      σ₀ < Tstar' ∧ Tstar' < Tstar ∧ ∃ θ : ℕ → ℕ, ∃ hθ : StrictMono θ,
        Nonempty (StageIdentification C J (St.reindex θ hθ) xInf hx D' a Tstar') := by
  set b : ℝ := (σ₀ + Tstar) / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hbT : b < Tstar := by rw [hb]; linarith
  have hσb : σ₀ < b := by rw [hb]; linarith
  obtain ⟨s₁, hs₁, hs₁t⟩ := htop
  have hroom' : ∃ s ∈ I none, (xInf.time : ℝ) + b < s := ⟨s₁, hs₁, by linarith⟩
  have hr0 : 0 < (D' + D) / 2 := by linarith
  have hrD : (D' + D) / 2 < D := by linarith
  obtain ⟨St⟩ := exists_parabolicStage (a := a) (b := b) (r := (D' + D) / 2) hS hI hIn hcompat
    xInf xs hconv hD hc hP ha ha0 hb0 (by linarith) hroom hroom' hr0 hrD
  have hU' : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D' (-a) b :=
    (hU.mono_right hbT.le).mono hD'.le (by linarith)
  have hsub := smoothSet_subset_comp_strictMono (C := C) (J := J) (hI := hI) (hIn := hIn)
    (hcompat := hcompat) (κ := St.sub ∘ id) St.strictMono_sub
  have hR' : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
      D' (-a) b ⊆ smoothSet (P := fun o => P (o.map (St.sub ∘ id)))
        (C.reindex (Option.map (St.sub ∘ id))) J (fun o => hI (o.map (St.sub ∘ id)))
        (fun o => hIn (o.map (St.sub ∘ id))) (fun o => hcompat (o.map (St.sub ∘ id))) :=
    ((image_mono ((RicciFlowSpacetime.openParabolicNbhd_mono_right _ _ hbT.le).trans
      (RicciFlowSpacetime.openParabolicNbhd_mono hD'.le (by linarith)))).trans hR).trans hsub
  obtain ⟨s₀, hs₀, hs₀t⟩ := hroom
  obtain ⟨κ, hκ, hSI⟩ := exists_stageIdentification hS St hconv hx strictMono_id hD'0
    (by linarith) le_rfl ha0 hb0 le_rfl ⟨s₀, hs₀, hs₀t.le⟩ ⟨s₁, hs₁, by linarith⟩ hU' hR'
  exact ⟨b, _, St, b, hσb, hbT, id ∘ κ, strictMono_id.comp hκ, hSI⟩

end RicciFlow.Bamler.Structure
