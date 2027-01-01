module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Analysis.Normed.Module.Trace

/-! Regularity of intrinsic trace, with the original bundle and its chosen topology. -/
public section
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul 𝕜 (V b)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : WithTop ℕ∞} {b : M → B} {A : ∀ x, V (b x) →L[𝕜] V (b x)}
  {s : Set M} {x : M}

/-- Intrinsic trace preserves relative regularity of an endomorphism-valued bundle map.
Only the model fibre is normed; the original fibre topologies are retained. -/
theorem ContMDiffWithinAt.trace_bundle
    (hA : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F →L[𝕜] F)
        (fun z => V z →L[𝕜] V z))) s x) :
    ContMDiffWithinAt IM 𝓘(𝕜) n
      (fun y => LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) s x := by
  have hc := (contMDiffWithinAt_hom_bundle (F₁ := F) (F₂ := F)
    (E₁ := V) (E₂ := V) _).mp hA
  let e := trivializationAt F V (b x)
  have he : b x ∈ e.baseSet := mem_baseSet_trivializationAt F V (b x)
  let Q : M → F →L[𝕜] F := fun y =>
    ContinuousLinearMap.inCoordinates F V F V (b x) (b y) (b x) (b y) (A y)
  have hQ : ContMDiffWithinAt IM 𝓘(𝕜, F →L[𝕜] F) n Q s x := hc.2
  have htr (y : M) (hy : b y ∈ e.baseSet) :
      LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap = TauCeti.traceCLM 𝕜 F (Q y) := by
    have hm : (Q y).toLinearMap =
        (e.continuousLinearEquivAt 𝕜 (b y) hy).toLinearEquiv.conj (A y).toLinearMap := by
      ext v
      change e.continuousLinearMapAt 𝕜 (b y) (A y (e.symmL 𝕜 (b y) v)) =
        e.continuousLinearEquivAt 𝕜 (b y) hy
          (A y ((e.continuousLinearEquivAt 𝕜 (b y) hy).symm v))
      rw [e.coe_continuousLinearEquivAt_eq hy, e.symm_continuousLinearEquivAt_eq hy]
    rw [TauCeti.traceCLM_apply, hm, LinearMap.trace_conj']
  apply ((TauCeti.traceCLM 𝕜 F).contDiff.comp_contMDiffWithinAt hQ).congr_of_eventuallyEq
  · filter_upwards [hc.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with y hy
    exact htr y hy
  · exact htr x he

/-- Intrinsic trace preserves pointwise regularity of a bundle endomorphism. -/
theorem ContMDiffAt.trace_bundle
    (hA : ContMDiffAt IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F →L[𝕜] F)
        (fun z => V z →L[𝕜] V z))) x) :
    ContMDiffAt IM 𝓘(𝕜) n
      (fun y => LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) x :=
  hA.contMDiffWithinAt.trace_bundle (s := univ)

/-- Intrinsic trace preserves regularity on any set. -/
theorem ContMDiffOn.trace_bundle
    (hA : ContMDiffOn IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F →L[𝕜] F)
        (fun z => V z →L[𝕜] V z))) s) :
    ContMDiffOn IM 𝓘(𝕜) n
      (fun y => LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) s :=
  fun y hy => (hA y hy).trace_bundle

/-- Intrinsic trace preserves global regularity of a bundle endomorphism. -/
theorem ContMDiff.trace_bundle
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F →L[𝕜] F)
        (fun z => V z →L[𝕜] V z)))) :
    ContMDiff IM 𝓘(𝕜) n (fun y => LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) :=
  fun y => (hA y).trace_bundle
