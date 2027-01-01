/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceActualKernelMeasure
import RicciFlow.VolumeDichotomy.ClosedNativeNonterminalDensityMeasure
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential

/-! # Recovering an ordinary heat row from the actual distinguished density -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- In the same native regular slice, the ordinary law of any later pole is
the distinguished law weighted by the ratio of the two physical densities.
This identifies the exact change of weight at singular as well as regular poles. -/
theorem closedRegularSlice_ordinary_to_distinguished_density_ratio
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) (ord : Q.times.OrdConnected)
    (non : Q.times.Nontrivial) (past : ∀ t ∈ Q.times, ∃ s ∈ Q.times, s < t)
    (p : Q.flow.SpaceTime) (t : Q.times) (ht : (t : ℝ) ∈ interior Q.times)
    (before : (t : ℝ) < p.time) (n : ℕ) :
    let e := SliceManifold.toSlice (F := Q.flow) (n := n) t.2
    let k (x : SliceManifold Q.flow t n) := Q.flow.regularPartHeatKernel p (x : Q.flow.regularPart)
    let v (x : SliceManifold Q.flow t n) :=
      nonterminalDensity ord Q.conjugate (x : Q.flow.regularPart)
    let ratio (x : SliceManifold Q.flow t n) := k x / v x
    Continuous ratio ∧ (Q.flow.kernel t p.time before.le p.point).comap e =
      ((Q.conjugate.probability t : Measure _).comap e).withDensity
        (fun x => ENNReal.ofReal (ratio x)) := by
  intro e k v ratio
  let : SigmaCompactSpace (SliceManifold Q.flow t n) := SliceManifold.sigmaCompactSpace ord non
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  obtain ⟨ck,_,ordinary⟩ := closedRegularSlice_actual_kernel_density ord non past p t before n
  obtain ⟨pos,smooth,_⟩ := nativeSlice_distinguished_density_positive_and_smooth Q ord ht n
  have cv : Continuous v := smooth.continuous
  have rat : Continuous ratio := ck.div cv (fun x => (pos x).ne')
  have source := comap_toSlice_nonterminal_density ord non Q.conjugate t.2
    (fun last => (not_lt_of_ge (last.2 p.time.2)) before) n
  refine ⟨rat,?_⟩
  rw [ordinary,source,← withDensity_mul _ cv.measurable.ennreal_ofReal
    rat.measurable.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal (k x) = ENNReal.ofReal (v x) * ENNReal.ofReal (k x / v x)
  rw [← ENNReal.ofReal_mul (pos x).le]
  congr 1
  change k x = v x * (k x / v x)
  exact (div_mul_cancel₀ (k x) (show v x ≠ 0 from (pos x).ne')).symm.trans
    (mul_comm _ _)

end RicciFlow.VolumeDichotomy
