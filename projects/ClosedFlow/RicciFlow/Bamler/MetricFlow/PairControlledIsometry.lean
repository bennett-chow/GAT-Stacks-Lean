/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessVariance
import RicciFlow.Bamler.Compactness.Stability
import RicciFlow.Bamler.MetricFlow.PairIsometryTimes
import RicciFlow.MeasureTheory.Measure.ConullRightLimitClosure
/-! # Exact controlled bounds under concentrated pair isometries -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
variable {I J : Set ℝ} {P Q : MetricFlowPair.{u} I}
/-- The actual common-time isometry preserves distinguished self-variance exactly. -/
theorem AEIsometry.variance_eq (e : P.AEIsometry Q) (t : e.times) :
    P.conjugate.variance ⟨t,e.subset_left t.2⟩ =
      Q.conjugate.variance ⟨t,e.subset_right t.2⟩ := by
  let f : P.flow.Slice ⟨t,e.subset_left t.2⟩ ≃ᵢ
      Q.flow.Slice ⟨t,e.subset_right t.2⟩ := e.iso.slice t
  have hm : (P.conjugate.probability ⟨t,e.subset_left t.2⟩ :
      Measure (P.flow.Slice ⟨t,e.subset_left t.2⟩)).map f =
      (Q.conjugate.probability ⟨t,e.subset_right t.2⟩ :
        Measure (Q.flow.Slice ⟨t,e.subset_right t.2⟩)) := e.map_probability t
  unfold MetricFlow.ConjugateHeatFlow.variance
  rw [← hm, metricVariance_map_isometry _ _ f.isometry]

/-- Exact Definition7.1 bounds transfer through a J-retaining almost-always
isometry when the target also has the same H-concentration bound. This preserves
the terminal mass profile and actual left-limit bound, including missing times. -/
theorem CompactnessBounds.of_concentrated_aeIsometry
    {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hP : P.CompactnessBounds J H V b r)
    (hI : OrdConnected I) (hbounded : BddAbove I)
    (e : P.AEIsometry Q) (he : e.IsFullyDefinedOn J)
    (hQ : Q.flow.IsHConcentrated H) : Q.CompactnessBounds J H V b r := by
  refine ⟨he.trans e.subset_right,hQ,?_,?_⟩
  · intro hT
    let t : e.times := ⟨sSup I,he hT⟩
    let f : P.flow.Slice ⟨sSup I,hP.fully hT⟩ ≃ᵢ
        Q.flow.Slice ⟨sSup I,e.subset_right (he hT)⟩ := e.iso.slice t
    have hm : (P.conjugate.probability ⟨sSup I,hP.fully hT⟩).map f =
        Q.conjugate.probability ⟨sSup I,e.subset_right (he hT)⟩ := by
      apply Subtype.ext
      exact e.map_probability t
    have h := (Compactness.hasVarianceMassBounds_map_isometry _ f.isometry r V b).mpr
      (hP.terminal hT)
    rw [hm] at h
    exact h
  · intro _hT
    apply Q.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H)
    intro s hs
    have hsI : (s : ℝ) ∈ I \ {sSup I} := ⟨Q.subset s.2, ne_of_lt hs⟩
    have hscl := hI.sdiff_top_subset_rightLimitClosure_of_conull hbounded e.null_ambient_left hsI
    obtain ⟨t,ht,hst,htT⟩ := mem_rightLimitClosure_iff.mp hscl (sSup I-s) (sub_pos.mpr hs)
    have htT' : t < sSup I := by linarith
    let tE : e.times := ⟨t,ht⟩
    let tQ : Q.times := ⟨t,e.subset_right ht⟩
    let tP : P.times := ⟨t,e.subset_left ht⟩
    calc
      _ ≤ Q.conjugate.variance tQ + ENNReal.ofReal ((H : ℝ) * (t-s)) :=
        Q.flow.variance_le hQ Q.conjugate Q.conjugate s tQ hst
      _ = P.conjugate.variance tP + ENNReal.ofReal ((H : ℝ) * (t-s)) := by
        rw [← e.variance_eq tE]
      _ ≤ ENNReal.ofReal ((V : ℝ) * r^2 + (H : ℝ) * (sSup I-t)) +
          ENNReal.ofReal ((H : ℝ) * (t-s)) :=
        add_le_add (hP.variance_le_of_lt hI hbounded tP htT') le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (V : ℝ) * r^2 + (H : ℝ) * (sSup I-t))
          (by positivity : 0 ≤ (H : ℝ) * (t-s))]
        congr 1
        ring
end Bamler.MetricFlowPair
