module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Composition preserves regularity in the original hom bundles. -/
public section
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {V₁ V₂ V₃ : B → Type*}
  [∀ b, AddCommGroup (V₁ b)] [∀ b, Module 𝕜 (V₁ b)]
  [∀ b, TopologicalSpace (V₁ b)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ b, AddCommGroup (V₂ b)] [∀ b, Module 𝕜 (V₂ b)]
  [∀ b, TopologicalSpace (V₂ b)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ b, AddCommGroup (V₃ b)] [∀ b, Module 𝕜 (V₃ b)]
  [∀ b, TopologicalSpace (V₃ b)] [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ b, IsTopologicalAddGroup (V₂ b)] [∀ b, ContinuousSMul 𝕜 (V₂ b)]
  [∀ b, IsTopologicalAddGroup (V₃ b)] [∀ b, ContinuousSMul 𝕜 (V₃ b)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : WithTop ℕ∞} {b : M → B}
  {A : ∀ x, V₂ (b x) →L[𝕜] V₃ (b x)}
  {C : ∀ x, V₁ (b x) →L[𝕜] V₂ (b x)} {s : Set M} {x : M}

/-- Composition preserves relative regularity of maps into hom bundles, with arbitrary
original fibre topologies and no finite-dimensionality assumption. -/
theorem ContMDiffWithinAt.clm_bundle_comp
    (hA : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F₂ →L[𝕜] F₃)
        (fun z => V₂ z →L[𝕜] V₃ z))) s x)
    (hC : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y => (⟨b y, C y⟩ : TotalSpace (F₁ →L[𝕜] F₂)
        (fun z => V₁ z →L[𝕜] V₂ z))) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y => (⟨b y, (A y).comp (C y)⟩ : TotalSpace (F₁ →L[𝕜] F₃)
        (fun z => V₁ z →L[𝕜] V₃ z))) s x := by
  have ha := (contMDiffWithinAt_hom_bundle _).mp hA
  have hc := (contMDiffWithinAt_hom_bundle _).mp hC
  apply (contMDiffWithinAt_hom_bundle _).mpr
  refine ⟨ha.1, ?_⟩
  let e := trivializationAt F₂ V₂ (b x)
  have he : b x ∈ e.baseSet := mem_baseSet_trivializationAt F₂ V₂ (b x)
  have heq (y : M) (hy : b y ∈ e.baseSet) :
      ContinuousLinearMap.inCoordinates F₁ V₁ F₃ V₃ (b x) (b y) (b x) (b y)
          ((A y).comp (C y)) =
        (ContinuousLinearMap.inCoordinates F₂ V₂ F₃ V₃ (b x) (b y) (b x) (b y)
          (A y)).comp
        (ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ (b x) (b y) (b x) (b y)
          (C y)) := by
    ext v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [e.symmL_continuousLinearMapAt hy]
  apply (ha.2.clm_comp hc.2).congr_of_eventuallyEq
  · filter_upwards [ha.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with y hy
    exact heq y hy
  · exact heq x he

/-- Composition preserves pointwise regularity of maps into hom bundles. -/
theorem ContMDiffAt.clm_bundle_comp
    (hA : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F₂ →L[𝕜] F₃)
        (fun z => V₂ z →L[𝕜] V₃ z))) x)
    (hC : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y => (⟨b y, C y⟩ : TotalSpace (F₁ →L[𝕜] F₂)
        (fun z => V₁ z →L[𝕜] V₂ z))) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y => (⟨b y, (A y).comp (C y)⟩ : TotalSpace (F₁ →L[𝕜] F₃)
        (fun z => V₁ z →L[𝕜] V₃ z))) x :=
  hA.contMDiffWithinAt.clm_bundle_comp (s := univ) hC.contMDiffWithinAt

/-- Composition preserves regularity on arbitrary sets in hom bundles. -/
theorem ContMDiffOn.clm_bundle_comp
    (hA : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F₂ →L[𝕜] F₃)
        (fun z => V₂ z →L[𝕜] V₃ z))) s)
    (hC : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y => (⟨b y, C y⟩ : TotalSpace (F₁ →L[𝕜] F₂)
        (fun z => V₁ z →L[𝕜] V₂ z))) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y => (⟨b y, (A y).comp (C y)⟩ : TotalSpace (F₁ →L[𝕜] F₃)
        (fun z => V₁ z →L[𝕜] V₃ z))) s :=
  fun y hy => (hA y hy).clm_bundle_comp (hC y hy)

/-- Composition preserves global regularity of maps into hom bundles. -/
theorem ContMDiff.clm_bundle_comp
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y => (⟨b y, A y⟩ : TotalSpace (F₂ →L[𝕜] F₃)
        (fun z => V₂ z →L[𝕜] V₃ z))))
    (hC : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y => (⟨b y, C y⟩ : TotalSpace (F₁ →L[𝕜] F₂)
        (fun z => V₁ z →L[𝕜] V₂ z)))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y => (⟨b y, (A y).comp (C y)⟩ : TotalSpace (F₁ →L[𝕜] F₃)
        (fun z => V₁ z →L[𝕜] V₃ z))) :=
  fun y => (hA y).clm_bundle_comp (hC y)
