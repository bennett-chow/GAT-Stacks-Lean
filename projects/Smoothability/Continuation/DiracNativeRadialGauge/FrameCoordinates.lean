import Continuation.DiracNativeRadialGauge.LocalEquivalence
import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Smooth coordinates and genuine local equivalences for an original bundle frame. -/
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
variable {V E F G : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F B I]

/-- Pointwise smoothness of an original finite-dimensional family of sections gives
smoothness of its actual coordinates along a smooth parametrization. -/
theorem contDiffAt_chartFrameCoordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I n f x) (he : f x ∈ e.baseSet)
    (T : ∀ y, G →L[ℝ] B y)
    (hT : ∀ u : G, ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, T y u⟩ : TotalSpace F B)) (f x)) :
    ContDiffAt ℝ n (fun y => (e.continuousLinearMapAt ℝ (f y)).comp (T (f y))) x := by
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro u
  have ht := (hT u).comp x hf
  have hc := (e.contMDiffAt_iff (IB := I) (e.mem_source.mpr he)).mp ht
  apply hc.2.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (T (f y) u)

/-- An original smooth frame that is invertible at the center supplies a smooth family
of genuine equivalences with exactly its original coordinate germ. -/
theorem exists_contDiffAt_chartFrameEquiv
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I n f x) (he : f x ∈ e.baseSet)
    (T : ∀ y, G →L[ℝ] B y)
    (hT : ∀ u : G, ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, T y u⟩ : TotalSpace F B)) (f x))
    (hinv : (T (f x)).IsInvertible) :
    ∃ P : V → G ≃L[ℝ] F,
      (fun y => (P y).toContinuousLinearMap) =ᶠ[𝓝 x]
        (fun y => (e.continuousLinearMapAt ℝ (f y)).comp (T (f y))) ∧
      ContDiffAt ℝ n (fun y => (P y).toContinuousLinearMap) x := by
  let : CompleteSpace G := FiniteDimensional.complete ℝ G
  have heinv : (e.continuousLinearMapAt ℝ (f x)).IsInvertible := by
    rw [← e.coe_continuousLinearEquivAt_eq' (R := ℝ) he]
    exact ContinuousLinearMap.isInvertible_equiv
  exact (heinv.comp hinv).exists_contDiffAt_equiv
    (A := fun y => (e.continuousLinearMapAt ℝ (f y)).comp (T (f y))) (x := x)
    (contDiffAt_chartFrameCoordinates e hf he T hT)

end IndexTheory.Index
