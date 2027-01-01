/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentStandardFamily
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit
import RicciFlow.Bamler.MetricFlow.PairVaryingIncreasingLimit

/-! # Recognizing an actual tangent from convergence of the original based pairs -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- The genuine based rescaling at zero, with its equal ambient domain
written literally as the standard closed ancient half-line. -/
def closedTangentSourcePair (G : MetricFlow.{u} (Iic (0 : ℝ)))
    (z : G.Slice ⟨0, by simp⟩) (c : ℝ≥0) [NeZero c] :
    MetricFlowPair.{u} (Iic (0 : ℝ)) :=
  equalAmbientPair (G.rescaledPointedPair ⟨0, by simp⟩ z c) (tangentDomains_zero_eq c)

/-- Restricting to the same actual window removes an equal ambient
relabelling exactly, including its native kernels and probabilities. -/
theorem equalAmbientPair_restrict {I J W : Set ℝ} (P : MetricFlowPair.{u} I)
    (hIJ : I = J) (hWI : W ⊆ I) (hWJ : W ⊆ J) :
    (equalAmbientPair P hIJ).restrict hWJ = P.restrict hWI := by
  rfl

/-- Compact-time convergence of the original based source pairs to a
singleton-pole target gives the actual native tangent property. It neither
selects a replacement tangent nor assumes smooth or measure comparison. -/
theorem isTangentFlowAlong_of_closedTangentSource_convergence
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (hpole : T.HasSingletonSlice 0)
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] {A : Set ℝ}
    (C : Correspondence.{u, v}
      (fun o => (varyingFamily (fun n => closedTangentSourcePair G z (scale n)) T o).flow) A)
    (hconv : ConvergesWithinOnCompacts
      (varyingFamily (fun n => closedTangentSourcePair G z (scale n)) T) C ∅) :
    G.IsTangentFlowAlong ⟨0, by simp⟩ z T scale := by
  refine ⟨hpole, ?_, ?_⟩
  · intro depth _
    have hsub : Icc (-depth) 0 ⊆ Iic (0 : ℝ) := fun _ ht => ht.2
    have H := hconv (-depth) 0 hsub
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [H.2.2.eventually_lt_const hε] with n hn
    have hres : Icc (-depth) 0 ⊆
        parabolicTimes (Iic (0 : ℝ) ∩ Iic 0) (scale n) (-((scale n : ℝ) ^ 2 * 0)) := by
      rw [tangentDomains_zero_eq]
      exact hsub
    have heq : G.tangentDistance ⟨0, by simp⟩ z T (scale n) depth =
        fDistance ((closedTangentSourcePair G z (scale n)).restrict hsub)
          (T.restrict hsub) ∅ := by
      unfold MetricFlow.tangentDistance
      rw [fDistance_restrict_congr_window _ _ _ _ hres hsub
        (tangentWindow_eq_Icc (fun _ ht => ht.2)) ∅]
      rw [closedTangentSourcePair, equalAmbientPair_restrict _ _ hres hsub]
    rw [heq]
    have hd := fDistance_restrict_le_fDistanceWithin (J := ∅)
      (varyingFamily (fun n => closedTangentSourcePair G z (scale n)) T)
      C n hsub hsub H.1
    simpa only [empty_inter] using! (hd.trans_lt hn).le
  · intro depth _
    exact tendsto_volume_diff_tangentWindow
      (Eventually.of_forall (fun _ _ ht => ht.2))

end RicciFlow.VolumeDichotomy
