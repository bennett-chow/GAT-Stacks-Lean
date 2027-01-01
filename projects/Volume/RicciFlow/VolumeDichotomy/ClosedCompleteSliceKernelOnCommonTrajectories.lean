/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryLawOnDistinguishedTrajectories

/-! # Ordinary kernel transport on the complete slices of a common trajectory family -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- A measurable map of the complete metric slices transports the full ordinary law
when its values on a single family of regular paths have the prescribed endpoints and
the ordinary and distinguished densities share their Jacobian there. The comparison
only requires distinguished-almost-every path and does not require a path inverse. -/
theorem complete_slice_kernel_transport_on_common_trajectories
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) (ord : Q.times.OrdConnected)
    (non : Q.times.Nontrivial) (past : ∀ t ∈ Q.times, ∃ s ∈ Q.times, s < t)
    (p q : Q.flow.SpaceTime) (s t : Q.times)
    (hs : (s : ℝ) ∈ interior Q.times) (ht : (t : ℝ) ∈ interior Q.times)
    (sp : (s : ℝ) < p.time) (tq : (t : ℝ) < q.time) (n : ℕ)
    {U : Type*} [MeasurableSpace U] (law : Measure U)
    (e : U → SliceManifold Q.flow s n) (j : U → SliceManifold Q.flow t n)
    (me : Measurable e) (mj : Measurable j)
    (D : Q.flow.Slice s → Q.flow.Slice t) (mD : Measurable D) :
    let a := SliceManifold.toSlice (F := Q.flow) (n := n) s.2
    let b := SliceManifold.toSlice (F := Q.flow) (n := n) t.2
    let d := nonterminalDensity ord Q.conjugate
    law.map (a ∘ e) = (Q.conjugate.probability s : Measure _) →
    law.map (b ∘ j) = (Q.conjugate.probability t : Measure _) →
    (∀ᵐ z ∂law, D (a (e z)) = b (j z)) →
    (∀ᵐ z ∂law, ∃ c : ℝ, 0 < c ∧
      Q.flow.regularPartHeatKernel p (e z : Q.flow.regularPart) =
        c * Q.flow.regularPartHeatKernel q (j z : Q.flow.regularPart) ∧
      d (e z : Q.flow.regularPart) = c * d (j z : Q.flow.regularPart)) →
    (Q.flow.kernel s p.time sp.le p.point).map D = Q.flow.kernel t q.time tq.le q.point := by
  intro a b d source target endpoints densities
  let w (z : U) := ENNReal.ofReal (Q.flow.regularPartHeatKernel p (e z : Q.flow.regularPart) /
    d (e z : Q.flow.regularPart))
  let v (z : U) := ENNReal.ofReal (Q.flow.regularPartHeatKernel q (j z : Q.flow.regularPart) /
    d (j z : Q.flow.regularPart))
  have equal : w =ᵐ[law] v := by
    filter_upwards [densities] with z hz
    obtain ⟨c,positive,ordinary,distinguished⟩ := hz
    exact congrArg ENNReal.ofReal (by
      rw [ordinary,distinguished,mul_div_mul_left _ _ positive.ne'])
  have left := closedSlice_ordinary_law_on_distinguished_trajectories Q ord non past p s hs sp
    n law e me source
  have right := closedSlice_ordinary_law_on_distinguished_trajectories Q ord non past q t ht tq
    n law j mj target
  change (law.withDensity w).map (a ∘ e) = _ at left
  change (law.withDensity v).map (b ∘ j) = _ at right
  let : BorelSpace (SliceManifold Q.flow s n) := borelSpace_borelOf _
  have ma := (SliceManifold.measurableEmbedding_toSlice (F := Q.flow) (n := n) ord non
    s.2).measurable.comp me
  rw [← left,Measure.map_map mD ma]
  have hit := endpoints.filter_mono (withDensity_absolutelyContinuous law w).ae_le
  exact (Measure.map_congr hit).trans
    ((congrArg (fun m : Measure U => m.map (b ∘ j)) (withDensity_congr_ae equal)).trans right)

end RicciFlow.VolumeDichotomy
