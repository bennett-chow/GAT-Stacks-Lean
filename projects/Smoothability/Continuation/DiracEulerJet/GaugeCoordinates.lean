import Continuation.DiracNativeRadialGauge.FrameCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of the original section family in a supplied smooth gauge. -/
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
variable {V E F G K : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F B I]

/-- Smoothness of the actual coordinates of a family of sections persists under
the inverse of the same supplied smooth family of frame equivalences. -/
theorem contDiffAt_gaugeFrameCoordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I n f x) (he : f x ∈ e.baseSet)
    (T : ∀ y, G →L[ℝ] B y)
    (hT : ∀ u : G, ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, T y u⟩ : TotalSpace F B)) (f x))
    (P : V → K ≃L[ℝ] F)
    (hP : ContDiffAt ℝ n (fun y => (P y).toContinuousLinearMap) x) :
    ContDiffAt ℝ n (fun y => (P y).symm.toContinuousLinearMap.comp
      ((e.continuousLinearMapAt ℝ (f y)).comp (T (f y)))) x := by
  have hQ : ContDiffAt ℝ n (fun y => (P y).symm.toContinuousLinearMap) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      (contDiffAt_map_inverse (P x)).comp x hP
  exact hQ.clm_comp (contDiffAt_chartFrameCoordinates e hf he T hT)

end IndexTheory.Index
