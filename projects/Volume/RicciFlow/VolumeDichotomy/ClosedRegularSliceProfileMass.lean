/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceActualKernelMeasure

/-! # The ordinary mass and compact profiles of the actual heat density -/
noncomputable section
open Set Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) : BorelSpace V := ⟨rfl⟩


/-- On every open regular slice domain, the ordinary integral of the actual
heat density is exactly the transition mass of the domain's ambient image.
In particular it is at most one, uniformly in the later pole. -/
theorem closedRegularSlice_density_mass_of_open_image
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (p : F.SpaceTime) (t : I) (before : (t : ℝ) < p.time)
    (n : ℕ) (V : Opens (SliceManifold F t n)) [SigmaCompactSpace V] :
    let e := SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : V → _)
    let ν := F.kernel t p.time before.le p.point
    let m := riemannianVolumeMeasure (𝓡 n) V ((SliceManifold.metric F t n).restrictOpen V)
    let k (x : V) := F.regularPartHeatKernel p (x.val : F.regularPart)
    (∀ x, 0 ≤ k x) ∧ Integrable k m ∧ (∫ x, k x ∂m) = ν.real (range e) ∧
      (∫ x, k x ∂m) ≤ 1 := by
  intro e ν m k
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace (SliceManifold F t n) := borelSpace_borelOf _
  let : IsProbabilityMeasure ν := (F.kernelProbability t p.time before.le p.point).property
  have emb : MeasurableEmbedding e := (SliceManifold.measurableEmbedding_toSlice
    (F := F) (n := n) hI hIn t.2).comp V.isOpenEmbedding'.measurableEmbedding
  have data := closedRegularSlice_open_kernel_integral hI hIn hIl p t before n V (fun _ => 1)
  have nonneg := (closedRegularSlice_actual_kernel_density hI hIn hIl p t before n).2.1
  have hi : Integrable (fun _ : V => (1 : ℝ)) (ν.comap e) := integrable_const _
  have eqn : (∫ x, k x ∂m) = ν.real (range e) := by
    calc
      _ = (ν.comap e).real univ := by
        simpa only [mul_one, integral_const, smul_eq_mul] using data.2.symm
      _ = ν.real (range e) := by rw [measureReal_def,measureReal_def,emb.comap_apply,image_univ]
  refine ⟨fun x => nonneg x.val, ?_,eqn,?_⟩
  · simpa only [mul_one] using data.1.mp hi
  · rw [eqn,measureReal_def]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (show ν (range e) ≤ 1 from prob_le_one)

end RicciFlow.VolumeDichotomy
