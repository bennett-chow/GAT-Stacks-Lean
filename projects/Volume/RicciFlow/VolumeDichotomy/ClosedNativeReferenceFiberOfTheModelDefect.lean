/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDistinguished
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! # Native representatives for the regular kernel tests at physical age one -/

noncomputable section
open Set Function Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- At the reference time every point off the common defect has an original native
representative. Each representative gives the same actual distinguished potential, so it
can be used in the local coordinate tests for any model chart. -/
theorem original_unit_fiber_for_regular_kernel_coordinates
    (full : Q.times = Iic 0) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun m => P.originalOpenPairs (m.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {T : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel T (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (bad : Set X) (pot : X → ℝ) :
    let S := P.originalOpenPairs none
    let b : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨-1,full.ge (by norm_num),by norm_num⟩
    let s : S.times := ⟨b,b.2.2,b.2.1⟩
    let e := SliceManifold.toSlice (F := S.flow) (n := 4) s.2
    let V := P.originalAtlasSliceDomain σ K b 4
    V = ⊤ →
    (S.conjugate.probability s : Measure _) (range fun v : V => e v.val) = 1 →
    A.phiInv b ⁻¹' (range e)ᶜ = bad →
    (∀ z, pot (A.phi b (e z)) = distinguishedUnitPotential (Q := Q) 4 full (e z)) →
    Nonempty (SliceManifold S.flow b 4) ∧
      (∀ x, x ∉ bad → ∃ v : V, A.phi b (e v.val) = x) ∧
      ∀ (x : X) (v : V), A.phi b (e v.val) = x →
        distinguishedUnitPotential (Q := Q) 4 full (e v.val) = pot x := by
  intro S b s e V whole mass defect trace
  obtain ⟨_,v,_⟩ := nonempty_of_measure_ne_zero (ne_of_eq_of_ne mass one_ne_zero)
  refine ⟨⟨v.val⟩,?_,?_⟩
  · intro x regular
    have native : A.phiInv b x ∈ range e := by
      by_contra missing
      exact regular (defect ▸ (show x ∈ A.phiInv b ⁻¹' (range e)ᶜ from missing))
    obtain ⟨z,hz⟩ := native
    refine ⟨⟨z,by rw [whole]; exact mem_univ z⟩,?_⟩
    exact (congrArg (A.phi b) hz).trans (A.phi_phiInv b x)
  · intro x y same
    exact (trace y.val).symm.trans (congrArg pot same)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
