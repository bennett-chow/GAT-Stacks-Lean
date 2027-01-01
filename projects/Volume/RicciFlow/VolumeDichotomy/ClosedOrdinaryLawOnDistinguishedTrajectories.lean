/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryToDistinguishedDensityRatio
import RicciFlow.VolumeDichotomy.ClosedRegularKernelCore
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Recovering the entire ordinary transition law on a common trajectory space -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- If a family of regular trajectories realizes the distinguished probability at a
physical time, weighting that same family by the actual density ratio realizes the
entire ordinary heat law of every later pole. Only the trajectory endpoint must be
measurable. The family need not admit a measurable inverse. -/
theorem closedSlice_ordinary_law_on_distinguished_trajectories
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) (ord : Q.times.OrdConnected)
    (non : Q.times.Nontrivial) (past : ∀ t ∈ Q.times, ∃ s ∈ Q.times, s < t)
    (p : Q.flow.SpaceTime) (t : Q.times) (ht : (t : ℝ) ∈ interior Q.times)
    (before : (t : ℝ) < p.time) (n : ℕ)
    {U : Type*} [MeasurableSpace U] (law : Measure U)
    (e : U → SliceManifold Q.flow t n) (me : Measurable e) :
    let i := SliceManifold.toSlice (F := Q.flow) (n := n) t.2
    let w (x : SliceManifold Q.flow t n) :=
      Q.flow.regularPartHeatKernel p (x : Q.flow.regularPart) /
        nonterminalDensity ord Q.conjugate (x : Q.flow.regularPart)
    law.map (i ∘ e) = (Q.conjugate.probability t : Measure _) →
      (law.withDensity (fun a => ENNReal.ofReal (w (e a)))).map (i ∘ e) =
        Q.flow.kernel t p.time before.le p.point := by
  intro i w mass
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  let μ : Measure (Q.flow.Slice t) := Q.conjugate.probability t
  let ν := Q.flow.kernel t p.time before.le p.point
  have emb := SliceManifold.measurableEmbedding_toSlice (F := Q.flow) (n := n) ord non t.2
  have split : (law.map e).map i = μ := (Measure.map_map emb.measurable me).trans mass
  have comap : law.map e = μ.comap i := by
    rw [← split,emb.comap_map]
  have hit : ∀ᵐ x ∂μ, x ∈ range i := by
    rw [← split]
    exact emb.ae_map_iff.mpr (.of_forall mem_range_self)
  have ac :=
    original_kernel_absolutelyContinuous_conjugate Q.flow Q.conjugate t p.time before p.point
  have live : ∀ᵐ x ∂ν, x ∈ range i := hit.filter_mono ac.ae_le
  obtain ⟨cont,changeWeight⟩ := closedRegularSlice_ordinary_to_distinguished_density_ratio
    Q ord non past p t ht before n
  have mw : Measurable (fun x => ENNReal.ofReal (w x)) := cont.measurable.ennreal_ofReal
  have weighted : (law.withDensity (fun a => ENNReal.ofReal (w (e a)))).map e = ν.comap i := by
    rw [changeWeight,← comap]
    ext B hB
    rw [Measure.map_apply me hB,withDensity_apply _ (me hB),withDensity_apply _ hB,
      setLIntegral_map hB mw me]
  rw [← Measure.map_map emb.measurable me,weighted,emb.map_comap,
    Measure.restrict_eq_self_of_ae_mem (s := range i) live]

end RicciFlow.VolumeDichotomy
