/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge

/-! # Transport (c3) of the row bridge: a metric soliton reaches `L`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the extension `𝒳_0 = {x_max}` of
Subsection 2.3 (l.647–648) and its use in the proof of Theorem 2.18.

* `rowBridgeSolitonTransport`: the frozen statement `RowBridgeSolitonTransportStatement`, with
  no children. By `subset` and `neg_mem` of `RowBridgeIdentification`, the times of
  `R_{<0}` and of `L.limit` agree as sets; the soliton model of `(R_{<0}, R.conjugate)` composed
  with the inverse of the flow isometry is a soliton model of `(L.flow, μ_∞)`, the kernels being
  carried by `FlowIsometry.map_kernel` and the measures by `map_probability`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf}
  {R : MetricFlowPair.{0} (Iic (0 : ℝ))}

/-- The times of `L.limit` are those of `R_{<0}`. -/
private theorem times_eq_thm1569Neg (ι : RowBridgeIdentification L R) :
    L.limit.times = (thm1569Neg R).times := by
  ext t
  exact ⟨fun ht => ⟨(L.limit.subset ht).1, ι.subset ht⟩, fun ht => ι.neg_mem t ht.2 ht.1⟩

/-- A time of `L.limit` as a time of `R_{<0}`. -/
private def negTime (ι : RowBridgeIdentification L R) (t : L.limit.times) :
    (thm1569Neg R).times :=
  ⟨t, (times_eq_thm1569Neg ι).subset t.2⟩

/-- The soliton model of `R_{<0}` composed with the inverse of the identification. -/
private def transportModel (ι : RowBridgeIdentification L R)
    {hI : IsSolitonTimes (thm1569Neg R).times} (hI' : IsSolitonTimes L.limit.times)
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI (thm1569Neg R).flow (thm1569Neg R).conjugate X) :
    SolitonModel hI' L.flow L.limit.conjugate X where
  slice t := (ι.iso.slice t).symm.trans (S.slice (negTime ι t))
  potential := S.potential
  map_probability t := by
    have hc : (fun x => ((ι.iso.slice t).symm.trans (S.slice (negTime ι t)) x).val) ∘
        ι.iso.slice t = S.phi (negTime ι t) := by
      funext y
      exact congrArg (fun z => (S.slice (negTime ι t) z).val)
        ((ι.iso.slice t).symm_apply_apply y)
    have hm : Measurable
        (fun x => ((ι.iso.slice t).symm.trans (S.slice (negTime ι t)) x).val) :=
      (S.measurable_phi (negTime ι t)).comp (ι.iso.slice t).symm.continuous.measurable
    exact ((congrArg (Measure.map
        (fun x => ((ι.iso.slice t).symm.trans (S.slice (negTime ι t)) x).val))
        (ι.map_probability t)).symm.trans
      ((Measure.map_map hm (ι.iso.measurable_slice t)).trans
        (congrArg (fun g => Measure.map g
          (R.conjugate.probability ⟨t, ι.subset t.2⟩ : Measure (R.flow.Slice ⟨t, _⟩))) hc))).trans
      (S.map_probability (negTime ι t))
  measure := S.measure
  map_kernel s t hst x := by
    have hk := ι.iso.symm.map_kernel s t hst x
    have h2 := S.map_kernel (negTime ι s) (negTime ι t) hst ((ι.iso.slice t).symm x)
    have hm := Measure.map_map (μ := L.flow.kernel s t hst x)
      (S.measurable_phi (negTime ι s)) (ι.iso.symm.measurable_slice s)
    exact hm.symm.trans ((congrArg (Measure.map (S.phi (negTime ι s))) hk).trans h2)

/-- **(c3) A metric soliton reaches `L`** (`RowBridgeSolitonTransportStatement`), with no
children. -/
theorem rowBridgeSolitonTransport : RowBridgeSolitonTransportStatement n := by
  intro Y₀ τ₀ Tinf L R ι hsol
  obtain ⟨hI, X, _, _, _, ⟨S⟩⟩ := hsol
  have hI' : IsSolitonTimes L.limit.times := by
    rw [times_eq_thm1569Neg ι]
    exact hI
  exact ⟨hI', X, _, _, _, ⟨transportModel ι hI' S⟩⟩

end RicciFlow.Bamler.Structure
