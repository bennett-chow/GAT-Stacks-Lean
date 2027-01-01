/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactIntegralJets
import DifferentialGeometry.Analysis.Calculus.Smoothness.Closure

/-! # Compact integration retains closed parameter faces -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.Integral.Measure
variable {X E V : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Continuous actual within-jets on a convex regular closed parameter set
commute with compact integration and give smoothness through every boundary face.
No smooth extension of the integrand outside the parameter set is required. -/
theorem contDiffOn_integral_compact_closed
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set E}
    (hS : Convex ℝ S) (hD : UniqueDiffOn ℝ S) (hreg : closure (interior S) = S)
    {f : E → X → V} (hf : ∀ y, ContDiffOn ℝ ∞ (fun x => f x y) S)
    (hj : ∀ k, ContinuousOn (fun p : E × X =>
      iteratedFDerivWithin ℝ k (fun x => f x p.2) S p.1) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, f x y ∂μ) S ∧
      ∀ k, ∀ x ∈ S, iteratedFDerivWithin ℝ k (fun x => ∫ y, f x y ∂μ) S x =
        ∫ y, iteratedFDerivWithin ℝ k (fun x => f x y) S x ∂μ := by
  let g (k : ℕ) (x : E) := ∫ y, iteratedFDerivWithin ℝ k (fun x => f x y) S x ∂μ
  have hg (k : ℕ) : ContinuousOn (g k) S :=
    continuousOn_integral_of_compact_support isCompact_univ (hj k)
      (fun _ y _ hy => (hy (mem_univ y)).elim)
  have he (k : ℕ) (x : E) (hx : x ∈ interior S) (y : X) :
      iteratedFDerivWithin ℝ k (fun z => f z y) S x =
        iteratedFDeriv ℝ k (fun z => f z y) x := by
    exact iteratedFDerivWithin_eq_iteratedFDeriv hD
      ((((hf y).mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hx)).of_le
        (by simp)) (interior_subset hx)
  have hji (k : ℕ) : ContinuousOn (fun p : E × X =>
      iteratedFDeriv ℝ k (fun x => f x p.2) p.1) (interior S ×ˢ univ) := by
    apply ((hj k).mono (Set.prod_mono interior_subset (Subset.refl univ))).congr
    intro p hp
    exact (he k p.1 hp.1 p.2).symm
  have hfi (y : X) := (hf y).mono interior_subset
  have hsm := contDiffOn_integral_compactOn μ isOpen_interior hfi hji
  have hgi (k : ℕ) (x : E) (hx : x ∈ interior S) :
      g k x = iteratedFDerivWithin ℝ k (fun x => ∫ y, f x y ∂μ) (interior S) x := by
    rw [iteratedFDerivWithin_of_isOpen k isOpen_interior hx,
      iteratedFDeriv_integral_compactOn μ isOpen_interior hfi hji k hx]
    exact integral_congr_ae (Eventually.of_forall (fun y => he k x hx y))
  have ht : HasFTaylorSeriesUpToOn ∞ (fun x => ∫ y, f x y ∂μ)
      (fun x k => g k x) (interior S) := by
    exact (hsm.ftaylorSeriesWithin isOpen_interior.uniqueDiffOn).congr_series
      (fun k _ x hx => (hgi k x hx).symm)
  have hu : ContinuousOn (fun x => ∫ y, f x y ∂μ) S := by
    have hc : ContinuousOn (fun p : E × X => f p.1 p.2) (S ×ˢ univ) := by
      simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def,
        LinearIsometryEquiv.apply_symm_apply] using
        (continuousMultilinearCurryFin0 ℝ E V).continuous.comp_continuousOn (hj 0)
    exact continuousOn_integral_of_compact_support isCompact_univ hc
      (fun _ y _ hy => (hy (mem_univ y)).elim)
  have htc : HasFTaylorSeriesUpToOn ∞ (fun x => ∫ y, f x y ∂μ)
      (fun x k => g k x) S := by
    rw [← hreg]
    exact ht.closure_of_continuousOn hS.interior isOpen_interior
      (by simpa only [hreg] using hu) (fun k _ => by simpa only [hreg] using hg k)
  exact ⟨htc.contDiffOn, fun k x hx =>
    (htc.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hD hx).symm⟩

end DifferentialGeometry.Integral.Measure
