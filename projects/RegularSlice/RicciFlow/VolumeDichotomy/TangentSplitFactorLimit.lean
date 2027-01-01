/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSplitRealization

/-! Factor compactness in exactly the native time coordinates of the ambient
tangent, with the support pair formed before rescaling. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Native tangent clock on the closed ancient interval. -/
abbrev tangentSplitTimes (c : ℝ≥0) :=
  parabolicTimes (Iic (0 : ℝ)) c (-((c : ℝ) ^ 2 * 0))

@[simp] theorem tangentSplitTimes_eq (c : ℝ≥0) [NeZero c] : tangentSplitTimes c = Iic (0 : ℝ) := by
  ext t
  change (t - (-((c : ℝ) ^ 2 * 0))) / (c : ℝ) ^ 2 ≤ 0 ↔ t ≤ 0
  rw [div_le_iff₀ (sq_scale_pos (c := c))]
  simp

/-- Genuine native rescaling of the original based factor support pair. -/
def AncientGaussianSplit.scaledBasedFactor
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩) (c : ℝ≥0) [NeZero c] :
    MetricFlowPair.{u} (tangentSplitTimes c) :=
  (L.basedFactor z).shiftRescale 0 c

/-- Compactness of the actual scaled support rows, in the same tangent clock
as the original ambient pole. Terminal variance and mass bounds are derived. -/
theorem AncientGaussianSplit.exists_scaledBasedFactor_limit
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    {H : ℝ≥0} (hP : P.IsHConcentrated H) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)),
      Q.times = Iic (0 : ℝ) ∧ Q.CompactnessBounds (Iic (0 : ℝ)) H 0 (fun _ => 1) 1 ∧
      ∃ C : Correspondence.{u,u}
          (fun o => (varyingFamily (I := fun n => tangentSplitTimes (scale (φ n)))
            (fun n => L.scaledBasedFactor z (scale (φ n))) Q o).flow) (Iic (0 : ℝ)),
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        ConvergesWithinOnCompacts (varyingFamily
          (fun n => L.scaledBasedFactor z (scale (φ n))) Q) C ∅ ∧
        ∀ t : ℝ, t ≤ 0 → ConvergesWithinOnCompacts (varyingFamily
          (fun n => L.scaledBasedFactor z (scale (φ n))) Q) C {t} := by
  let R := fun n => L.scaledBasedFactor z (scale n)
  have hF := L.factor_concentrated hP
  have hb : (L.basedFactor z).flow.IsHConcentrated H :=
    hF.restrictSupport (L.factor.conjugateHeatKernelOfGreatest isGreatest_Iic z)
  have hpole : (L.basedFactor z).HasSingletonSlice 0 :=
    hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest isGreatest_Iic z
  have hp (n : ℕ) : (R n).HasSingletonSlice 0 := by
    have hh := ((L.basedFactor z).hasSingletonSlice_parabolicRescale_iff (scale n)
      (-((scale n : ℝ) ^ 2 * 0)) 0).mpr hpole
    have he : (scale n : ℝ) ^ 2 * 0 + (-((scale n : ℝ) ^ 2 * 0)) = 0 := by ring
    exact he ▸ hh
  have hc (n : ℕ) : (R n).flow.IsHConcentrated H :=
    (((L.basedFactor z).flow).isHConcentrated_parabolicRescale_iff
      (scale n) (-((scale n : ℝ) ^ 2 * 0)) H).mpr hb
  have hg (n : ℕ) : IsGreatest (tangentSplitTimes (scale n)) 0 := by
    rw [tangentSplitTimes_eq]
    exact isGreatest_Iic
  have hbound (n : ℕ) : (R n).CompactnessBounds
      (Iic (0 : ℝ) ∩ {sSup (Iic (0 : ℝ))}) H 0 (fun _ => 1) 1 := by
    simpa only [csSup_Iic, inter_singleton_of_mem (by simp : (0 : ℝ) ∈ Iic 0)] using
      tangent_compactnessBounds_of_singleton_terminal (R n) (hg n) (hp n) (hc n)
  obtain ⟨φ,hφ,Q,hQ,hQb,_,_,_,C,hCc,hCs,_,h0,h1,_,_⟩ :=
    exists_timewise_limit_of_varying_intervals
      (fun n => by rw [tangentSplitTimes_eq]; exact ordConnected_Iic)
      ordConnected_Iic bddAbove_Iic
      (fun n t ht => by rw [csSup_Iic]; exact (hg n).2 ht)
      (fun t => by simp only [tangentSplitTimes_eq, mem_Iic, eventually_const])
      zero_lt_one (fun _ _ => zero_lt_one) R (fun _ => Subset.rfl) hbound
  exact ⟨φ,hφ,Q,hQ,hQb,C,hCc,hCs,h0,h1⟩

end RicciFlow.VolumeDichotomy
