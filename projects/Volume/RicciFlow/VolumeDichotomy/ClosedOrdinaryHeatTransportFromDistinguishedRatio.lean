/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryToDistinguishedDensityRatio
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Transporting ordinary rows along a conull distinguished characteristic map -/
noncomputable section
open Set Function Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- Before extending the characteristic maps to the completed metric slices, one
can transport the ordinary rows on the native manifolds. It suffices to compare
the physical density ratios on distinguished-almost-every trajectory. -/
theorem closedRegularSlice_ordinary_transport_of_distinguished_ratio
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) (ord : Q.times.OrdConnected)
    (non : Q.times.Nontrivial) (past : ∀ t ∈ Q.times, ∃ s ∈ Q.times, s < t)
    (p q : Q.flow.SpaceTime) (s t : Q.times)
    (hs : (s : ℝ) ∈ interior Q.times) (ht : (t : ℝ) ∈ interior Q.times)
    (sp : (s : ℝ) < p.time) (tq : (t : ℝ) < q.time) (n : ℕ)
    (f : SliceManifold Q.flow s n → SliceManifold Q.flow t n) (mf : Measurable f) :
    let e := SliceManifold.toSlice (F := Q.flow) (n := n) s.2
    let j := SliceManifold.toSlice (F := Q.flow) (n := n) t.2
    let μ := (Q.conjugate.probability s : Measure _).comap e
    let ν := (Q.conjugate.probability t : Measure _).comap j
    let g (x : SliceManifold Q.flow s n) :=
      Q.flow.regularPartHeatKernel p (x : Q.flow.regularPart) /
        nonterminalDensity ord Q.conjugate (x : Q.flow.regularPart)
    let h (y : SliceManifold Q.flow t n) :=
      Q.flow.regularPartHeatKernel q (y : Q.flow.regularPart) /
        nonterminalDensity ord Q.conjugate (y : Q.flow.regularPart)
    μ.map f = ν → g =ᵐ[μ] h ∘ f →
      ((Q.flow.kernel s p.time sp.le p.point).comap e).map f =
        (Q.flow.kernel t q.time tq.le q.point).comap j := by
  intro e j μ ν g h mass ratio
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  obtain ⟨_,source⟩ := closedRegularSlice_ordinary_to_distinguished_density_ratio
    Q ord non past p s hs sp n
  obtain ⟨cont,dest⟩ := closedRegularSlice_ordinary_to_distinguished_density_ratio
    Q ord non past q t ht tq n
  change _ = μ.withDensity (fun x => ENNReal.ofReal (g x)) at source
  change _ = ν.withDensity (fun y => ENNReal.ofReal (h y)) at dest
  have mh : Measurable (fun y => ENNReal.ofReal (h y)) :=
    (show Continuous h from cont).measurable.ennreal_ofReal
  rw [source,dest,← mass]
  ext B hB
  rw [Measure.map_apply mf hB,withDensity_apply _ (mf hB),withDensity_apply _ hB,
    setLIntegral_map hB mh mf]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (ratio.mono fun _ eqn => congrArg ENNReal.ofReal eqn)

end RicciFlow.VolumeDichotomy
