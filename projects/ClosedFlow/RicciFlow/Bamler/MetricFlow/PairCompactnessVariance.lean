/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessClass
import RicciFlow.MeasureTheory.Measure.ConullInterval
/-! # Derive actual past variance bounds from Definition 7.1 -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} {P : MetricFlowPair.{u} I} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- BOTH exact Definition7.1 alternatives imply Var(mu_t)<=V*r^2+H*(sup I-t)
at every actual strict-past time. The retained-top case uses reproduction and
the actual terminal bound; the other case derives cofinal actual times from
the conull interval and uses the stipulated left limsup. Empty/singleton ambient
sets are allowed; no separate nonemptiness or future-completion input is assumed. -/
theorem CompactnessBounds.variance_le_of_lt
    (h : P.CompactnessBounds J H V b r) (hI : OrdConnected I) (hbounded : BddAbove I)
    (t : P.times) (ht : (t : ℝ) < sSup I) :
    P.conjugate.variance t ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t)) := by
  have hB : 0 ≤ (V : ℝ) * r ^ 2 := mul_nonneg V.property (sq_nonneg r)
  by_cases hT : sSup I ∈ J
  · let T : P.times := ⟨sSup I, h.fully hT⟩
    have hb := (h.terminal hT).1
    calc
      _ ≤ P.conjugate.variance T + ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - t)) :=
        P.flow.variance_le h.concentrated P.conjugate P.conjugate t T ht.le
      _ ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2) +
          ENNReal.ofReal ((H : ℝ) * (sSup I - t)) := add_le_add hb le_rfl
      _ = _ := (ENNReal.ofReal_add hB (mul_nonneg H.property (sub_nonneg.mpr ht.le))).symm
  · have hsup : IsLUB I (sSup I) := isLUB_csSup ⟨t, P.subset t.2⟩ hbounded
    let : NeBot (comap (Subtype.val : P.times → ℝ) (𝓝[<] sSup I)) :=
      hI.comap_coe_nhdsLT_neBot_of_conull hsup (P.subset t.2) ht P.null_compl
    exact P.conjugate.variance_le_of_left_limsup h.concentrated hB (h.left_limit hT) t ht
end Bamler.MetricFlowPair
