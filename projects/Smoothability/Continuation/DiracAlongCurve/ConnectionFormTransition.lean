import Continuation.SpinCCompatibility.Donor.ConnectionForm4
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! Coordinate changes for the original generic connection form. -/
noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem contMDiffAt_trivialization_symmL {n : ℕ∞ω}
    [ContMDiffVectorBundle n F V I]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (v : F) {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun y : M => (⟨y, e.symmL ℝ y v⟩ : TotalSpace F V)) x := by
  rw [e.contMDiffAt_section_iff hx]
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
  exact e.continuousLinearMapAt_symmL hy v

variable [FiniteDimensional ℝ F]

section FirstOrder

variable [ContMDiffVectorBundle 1 F V I]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem coordChangeL_eq
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : M}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (v : F) :
    e'.coordChangeL ℝ e x v =
      e.continuousLinearMapAt ℝ x (e'.symmL ℝ x v) := by
  rw [e'.coordChangeL_apply' e ⟨hx', hx⟩, e.continuousLinearMapAt_apply_of_mem ℝ hx,
    e'.symmL_apply hx', e'.mk_symm hx']

theorem connectionForm_coordChange (cov : CovariantDerivative I F V)
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : M}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet)
    (X : TangentSpace I x) (v : F) :
    e'.coordChangeL ℝ e x (cov.connectionForm e' x X v) =
      mvfderiv I (fun y => e'.coordChangeL ℝ e y v) x X +
        cov.connectionForm e x X (e'.coordChangeL ℝ e x v) := by
  have hv := (contMDiffAt_trivialization_symmL
    (I := I) (n := 1) e' v hx').mdifferentiableAt (by simp)
  have heq : (fun y => e'.coordChangeL ℝ e y v) =ᶠ[𝓝 x]
      (fun y => e.continuousLinearMapAt ℝ y (e'.symmL ℝ y v)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx, e'.open_baseSet.mem_nhds hx'] with y hy hy'
    exact coordChangeL_eq e e' hy hy' v
  have hd : mvfderiv I (fun y => e'.coordChangeL ℝ e y v) x =
      mvfderiv I (fun y => e.continuousLinearMapAt ℝ y (e'.symmL ℝ y v)) x := by
    simp only [mvfderiv, heq.mfderiv_eq]
    rfl
  rw [coordChangeL_eq e e' hx hx', connectionForm_apply cov e' hx',
    e'.symmL_continuousLinearMapAt hx', hd, coordChangeL_eq e e' hx hx']
  exact cov.covariant_derivative_coord e hx hv X

end FirstOrder

end CovariantDerivative
