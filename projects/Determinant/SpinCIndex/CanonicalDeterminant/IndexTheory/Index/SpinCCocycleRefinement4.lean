import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.SpinCCocycleTwist4
import IndexTheory.Index.SpinCBundleDirac4
import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.PositiveMetricCoframe

/-! Actual common refinement of supplied genuine cocycles and supplied positive
metric coframes. No characteristic class or line-realization theorem is assumed. -/
namespace IndexTheory.Index.Spin4.CocycleRefinement4
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1200000

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι κ : Type*} (C : SpinCCocycle4 I M ι)

/-- Actual subordinate open-cover data, including a selected member at each
point. All fields describe the refinement itself. -/
structure CoverRefinement (κ : Type*) where
  baseSet : κ → Set M
  isOpen_baseSet : ∀ a, IsOpen (baseSet a)
  indexAt : M → κ
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  toIndex : κ → ι
  subset_baseSet : ∀ a, baseSet a ⊆ C.baseSet (toIndex a)

namespace CoverRefinement
variable {C} (R : CoverRefinement C κ)

set_option backward.isDefEq.respectTransparency false in
/-- Pull the original genuine group transitions onto the actual finer cover. -/
def cocycle : SpinCCocycle4 I M κ where
  baseSet := R.baseSet
  isOpen_baseSet := R.isOpen_baseSet
  indexAt := R.indexAt
  mem_baseSet_at := R.mem_baseSet_at
  transition a b := C.transition (R.toIndex a) (R.toIndex b)
  transition_self a x hx := C.transition_self (R.toIndex a) x (R.subset_baseSet a hx)
  transition_comp a b c x hx := C.transition_comp (R.toIndex a) (R.toIndex b) (R.toIndex c) x
    ⟨⟨R.subset_baseSet a hx.1.1, R.subset_baseSet b hx.1.2⟩,
      R.subset_baseSet c hx.2⟩
  contMDiffOn_matrix a b := (C.contMDiffOn_matrix _ _).mono
    (fun _ hx => ⟨R.subset_baseSet a hx.1, R.subset_baseSet b hx.2⟩)

@[simp] theorem cocycle_baseSet : R.cocycle.baseSet = R.baseSet := rfl
@[simp] theorem cocycle_indexAt : R.cocycle.indexAt = R.indexAt := rfl
@[simp] theorem cocycle_transition (a b : κ) (x : M) :
    R.cocycle.transition a b x = C.transition (R.toIndex a) (R.toIndex b) x := rfl

/-- Refinement preserves the GIVEN actual coframe match; it does not create
one for an arbitrary bare spin-c cocycle. -/
theorem matchesCoframes
    {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hq : C.MatchesCoframes q) :
    R.cocycle.MatchesCoframes (fun a x => q (R.toIndex a) x) := by
  intro a b x hx
  exact hq _ _ x ⟨R.subset_baseSet a hx.1, R.subset_baseSet b hx.2⟩

/-- An already supplied same-cover line cocycle can itself be refined. -/
def circleCocycle (L : C.CircleCocycleOn) : R.cocycle.CircleCocycleOn where
  transition a b := L.transition (R.toIndex a) (R.toIndex b)
  transition_self a x hx := L.transition_self (R.toIndex a) x (R.subset_baseSet a hx)
  transition_comp a b c x hx := L.transition_comp (R.toIndex a) (R.toIndex b) (R.toIndex c) x
    ⟨⟨R.subset_baseSet a hx.1.1, R.subset_baseSet b hx.1.2⟩,
      R.subset_baseSet c hx.2⟩
  contMDiffOn_scalar a b := (L.contMDiffOn_scalar _ _).mono
    (fun _ hx => ⟨R.subset_baseSet a hx.1, R.subset_baseSet b hx.2⟩)

end CoverRefinement

/-- Independently supplied actual smooth Circle gluing data. The fields are
only cover, group-cocycle and smoothness data, not a class-realization claim. -/
structure SmoothCircleCocycle (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (κ : Type*) where
  baseSet : κ → Set M
  isOpen_baseSet : ∀ a, IsOpen (baseSet a)
  indexAt : M → κ
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  transition : κ → κ → M → Circle
  transition_self : ∀ a, ∀ x ∈ baseSet a, transition a a x = 1
  transition_comp : ∀ a b c, ∀ x ∈ baseSet a ∩ baseSet b ∩ baseSet c,
    transition b c x * transition a b x = transition a c x
  contMDiffOn_scalar : ∀ a b, ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun x => (transition a b x : ℂ)) (baseSet a ∩ baseSet b)

namespace SmoothCircleCocycle
variable (L : SmoothCircleCocycle I M κ)

/-- The literal intersection cover, with both original selected indices. -/
def commonRefinement : CoverRefinement C (ι × κ) where
  baseSet p := C.baseSet p.1 ∩ L.baseSet p.2
  isOpen_baseSet p := (C.isOpen_baseSet p.1).inter (L.isOpen_baseSet p.2)
  indexAt x := (C.indexAt x, L.indexAt x)
  mem_baseSet_at x := ⟨C.mem_baseSet_at x, L.mem_baseSet_at x⟩
  toIndex := Prod.fst
  subset_baseSet _ := inter_subset_left

/-- The independent line cocycle now lives on exactly the refined spin-c cover. -/
def onCommonRefinement : (L.commonRefinement C).cocycle.CircleCocycleOn where
  transition p q := L.transition p.2 q.2
  transition_self p x hx := L.transition_self p.2 x hx.2
  transition_comp p q r x hx := L.transition_comp p.2 q.2 r.2 x
    ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩
  contMDiffOn_scalar p q := (L.contMDiffOn_scalar p.2 q.2).mono
    (fun _ hx => ⟨hx.1.2, hx.2.2⟩)

@[simp] theorem commonRefinement_baseSet (p : ι × κ) :
    (L.commonRefinement C).baseSet p = C.baseSet p.1 ∩ L.baseSet p.2 := rfl

@[simp] theorem onCommonRefinement_transition (p q : ι × κ) (x : M) :
    (L.onCommonRefinement C).transition p q x = L.transition p.2 q.2 x := rfl

/-- The previously proved twist now applies to independently covered data. -/
def twistedCocycle : SpinCCocycle4 I M (ι × κ) :=
  (L.commonRefinement C).cocycle.twist (L.onCommonRefinement C)

/-- Exact determinant weight two on the common cover, with the original order. -/
theorem twistedCocycle_determinant (p q : ι × κ) (x : M) :
    spinCDeterminant ((L.twistedCocycle C).transition p q x) =
      L.transition p.2 q.2 x ^ 2 * spinCDeterminant (C.transition p.1 q.1 x) :=
  (L.commonRefinement C).cocycle.twist_determinant (L.onCommonRefinement C) p q x

end SmoothCircleCocycle
end General

section Metric
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι κ : Type*} {C : SpinCCocycle4 I M ι}
  (R : CoverRefinement C κ) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

set_option backward.isDefEq.respectTransparency false in
theorem CoverRefinement.matchesMetricCoframes
    (hq : MatchesMetricCoframes (C := C) g q) :
    MatchesMetricCoframes (C := R.cocycle) g (fun a x => q (R.toIndex a) x) := by
  intro a b x hx
  exact hq _ _ x ⟨R.subset_baseSet a hx.1, R.subset_baseSet b hx.2⟩

/-- Smoothness is restricted only to the genuine finer open domains. -/
theorem CoverRefinement.smooth_metricCoframes
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, ((q i x).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i)) :
    ∀ a, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, ((q (R.toIndex a) x).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (R.cocycle.baseSet a) := by
  intro a v
  exact (hq (R.toIndex a) v).mono (R.subset_baseSet a)

/-- The actual supplied smooth manifold orientation is preserved, not inferred
from pairwise positive transitions. -/
theorem CoverRefinement.positive_metricCoframes
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E4)) ℝ E4)
    (o : SmoothOrientation I M)
    (hq : ∀ i, ∀ x ∈ C.baseSet i,
      (metricCoframeBasis b.toBasis g (q i x)).orientation = o.val x) :
    ∀ a, ∀ x ∈ R.cocycle.baseSet a,
      (metricCoframeBasis b.toBasis g (q (R.toIndex a) x)).orientation = o.val x := by
  intro a x hx
  exact hq (R.toIndex a) x (R.subset_baseSet a hx)

set_option backward.isDefEq.respectTransparency false in
/-- Independently supplied line gluing preserves the original actual tangent
match after intersection refinement and twisting. -/
theorem SmoothCircleCocycle.twistedCocycle_matchesMetricCoframes
    (L : SmoothCircleCocycle I M κ)
    (hq : MatchesMetricCoframes (C := C) g q) :
    MatchesMetricCoframes (C := L.twistedCocycle C) g (fun p x => q p.1 x) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact ((L.commonRefinement C).cocycle.twist_matchesCoframes_iff
    (L.onCommonRefinement C) (fun p x => q p.1 x)).mpr
      ((L.commonRefinement C).matchesMetricCoframes g q hq)

/-- Twisting on the common cover keeps the same actual smooth frame columns. -/
theorem SmoothCircleCocycle.twistedCocycle_smooth_metricCoframes
    (L : SmoothCircleCocycle I M κ)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, ((q i x).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i)) :
    ∀ p, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, ((q p.1 x).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      ((L.twistedCocycle C).baseSet p) :=
  (L.commonRefinement C).smooth_metricCoframes g q hq

/-- Twisting preserves the GIVEN absolute smooth orientation on the finer cover. -/
theorem SmoothCircleCocycle.twistedCocycle_positive_metricCoframes
    (L : SmoothCircleCocycle I M κ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E4)) ℝ E4)
    (o : SmoothOrientation I M)
    (hq : ∀ i, ∀ x ∈ C.baseSet i,
      (metricCoframeBasis b.toBasis g (q i x)).orientation = o.val x) :
    ∀ p, ∀ x ∈ (L.twistedCocycle C).baseSet p,
      (metricCoframeBasis b.toBasis g (q p.1 x)).orientation = o.val x :=
  (L.commonRefinement C).positive_metricCoframes g q b o hq

end Metric
end
end IndexTheory.Index.Spin4.CocycleRefinement4
