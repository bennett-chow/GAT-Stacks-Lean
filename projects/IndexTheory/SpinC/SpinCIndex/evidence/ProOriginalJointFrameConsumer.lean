import SpinCIndex.evidence.ProOriginalCenterTransportConsumer
import SpinCIndex.evidence.ProCocycleFamilyConsumer
import SpinCIndex.evidence.ProJointOutputFrameConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer

/-! Construct ONE joint radial transport and both smooth output evaluation
maps on each ORIGINAL chiral bundle. The prescribed source coframe is the
SAME canonical cocycle chart. Preserve every transport witness and the actual
inverse's center/output equations. Compact covers, cutoffs and estimates are
not supplied; original global connection smoothness remains a Pro input. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProOriginalCenterTransportConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProCocycleFamilyConsumer
open IndexTheory.SpinCIndex.ProJointOutputFrameConsumer
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProOriginalJointFrameConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance : NormedSpace ℝ positiveSpinors :=
  NormedSpace.restrictScalars ℝ ℂ positiveSpinors
private local instance : ∀ x, NormedSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  NormedSpace.restrictScalars ℝ ℂ (C.positiveCore.Fiber x)
private local instance : NormedSpace ℝ negativeSpinors :=
  NormedSpace.restrictScalars ℝ ℂ negativeSpinors
private local instance : ∀ x, NormedSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  NormedSpace.restrictScalars ℝ ℂ (C.negativeCore.Fiber x)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

private def originalPositiveOutputFrameStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (hzero : ∀ p ∈ S, Φ p 0 = p)
    (i : ι) (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
    (T : ∀ t : ℝ, ∀ a : S × U,
      C.positiveCore.Fiber (Φ a.1 ((0 : ℝ) • (a.2 : Model4))) ≃L[ℝ]
        C.positiveCore.Fiber (Φ a.1 (t • (a.2 : Model4)))) : Prop :=
    ∃ q : M → ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × (M × positiveSpinors) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
        {z | (z.1, z.2.1) ∈ D} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × TotalSpace positiveSpinors C.positiveCore.Fiber => (z.2.proj, q z.1 z.2.proj z.2.snd))
        {z | (z.1, z.2.proj) ∈ D} ∧
      (∀ z : D, ∀ ξ : positiveSpinors, HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero (positiveChartCoframe C i) (Ψ z)).symm ξ)) ∧
        HEq ((centerInitialCoframe S U Φ hzero (positiveChartCoframe C i) (Ψ z)).symm ξ)
          (((positiveChartCoframe C i) (z : M × M).1).symm ξ))

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem originalPositiveSourceFrame_joint_on
    (S : TopologicalSpace.Opens M) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i) : ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : M × positiveSpinors =>
        (⟨z.1, (positiveChartCoframe C i z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      ((S : Set M) ×ˢ univ) :=
    (positiveChartCoframe_inverse_joint C i).mono (fun _ hz => ⟨hSi hz.1, hz.2⟩)

omit [I.Boundaryless] in
private theorem originalPositiveOutputFrame_core
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (hzero : ∀ p ∈ S, Φ p 0 = p)
    (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : D, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : D, ((Ψ z).1 : M) = (z : M × M).1)
    (T : ∀ t : ℝ, ∀ a : S × U,
      C.positiveCore.Fiber (Φ a.1 ((0 : ℝ) • (a.2 : Model4))) ≃L[ℝ]
        C.positiveCore.Fiber (Φ a.1 (t • (a.2 : Model4))))
    (hc : ∀ a : S × U, ∀ b : ℂ, ∀ v, T 1 a (b • v) = b • T 1 a v)
    (hh : ∀ a : S × U, ∀ v w, inner ℂ (T 1 a v) (T 1 a w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization positiveSpinors
        (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e], ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, positiveSpinors))
      (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (ℝ × (S × U)) × positiveSpinors =>
        (⟨Φ z.1.2.1 (z.1.1 • (z.1.2.2 : Model4)), T z.1.1 z.1.2
          (e.symmL ℝ (Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : Model4))) z.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | z.1.1 ∈ Icc 0 1 ∧ Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : Model4)) ∈ e.baseSet}) :
    originalPositiveOutputFrameStatement S U Φ hzero i D Ψ T := by
  let : TopologicalSpace (TotalSpace positiveSpinors C.positiveCore.Fiber) :=
    C.positiveCore.toFiberBundleCore.toTopologicalSpace
  let : FiberBundle positiveSpinors C.positiveCore.Fiber :=
    C.positiveCore.toFiberBundleCore.fiberBundle
  let : VectorBundle ℝ positiveSpinors C.positiveCore.Fiber := C.positiveRealVectorBundle
  let e := C.positiveRealCore.localTriv i
  have houtput := @exists_jointOutputCoframe Model4 H M positiveSpinors
    inferInstance inferInstance inferInstance I inferInstance inferInstance
    inferInstance inferInstance C.positiveCore.Fiber
    C.positiveFiberNormedAddCommGroup C.positiveFiberInnerProductSpace
    S U Φ hzero (positiveChartCoframe C i)
    C.positiveCore.toFiberBundleCore.toTopologicalSpace
    C.positiveCore.toFiberBundleCore.fiberBundle C.positiveRealVectorBundle
    C.positiveContMDiffVectorBundle inferInstance (originalPositiveRealMetric (C := C))
    D Ψ hΨ hout hcenter T hc hh e ⟨⟨i, rfl⟩⟩ hSi
  have hsource := originalPositiveSourceFrame_joint_on (C := C) S i hSi
  exact houtput hsource (@hTf e ⟨⟨i, rfl⟩⟩)

/-- Transparent full original-family contract; the existence proof below
constructs every field. This is a proposition, not an assumed producer. -/
def OriginalPositiveJointFrameStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι)
    (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U) : Prop :=
    let γ : ℝ → (S × U) → M := fun t z => Φ z.1 (t • (z.2 : Model4))
    ∃ T : ∀ t : ℝ, ∀ z : S × U, C.positiveCore.Fiber (γ 0 z) ≃L[ℝ] C.positiveCore.Fiber (γ t z),
      (∀ z : S × U, γ 0 z = (z.1 : M)) ∧
      (∀ z : S × U, γ 1 z = Φ z.1 z.2) ∧
      (∀ z : S × U, ∀ v : C.positiveCore.Fiber (γ 0 z), T 0 z v = v) ∧
      (∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, positiveSpinors))
          (I.prod 𝓘(ℝ, positiveSpinors)) ∞
          (fun z : (ℝ × (S × U)) × positiveSpinors =>
            (⟨γ z.1.1 z.1.2, T z.1.1 z.1.2 (e.symmL ℝ (γ 0 z.1.2) z.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ 0 z.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, positiveSpinors))
          (I.prod 𝓘(ℝ, positiveSpinors)) ∞
          (fun z : (ℝ × (S × U)) × positiveSpinors =>
            (⟨γ 0 z.1.2, (T z.1.1 z.1.2).symm
              (e.symmL ℝ (γ z.1.1 z.1.2) z.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ z.1.1 z.1.2 ∈ e.baseSet}) ∧
      (∀ z : S × U, ∀ v : C.positiveCore.Fiber (γ 0 z), ∀ t ∈ Icc 0 1,
        A.positiveCovariantDerivative.derivAlongWithin (fun t => γ t z) (fun t => T t z v) (Icc 0 1) t = 0) ∧
      (∀ z : S × U, ∀ v : C.positiveCore.Fiber (γ 0 z), A.positiveCovariantDerivative.IsPiecewiseParallelOn
        (fun t => γ t z) (fun t => T t z v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ a : ℂ, ∀ v : C.positiveCore.Fiber (γ 0 z),
        T t z (a • v) = a • T t z v) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ v w : C.positiveCore.Fiber (γ 0 z),
        inner ℂ (T t z v) (T t z w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : Model4) ∈ U, ∀ p : S, ∀ t ∈ Icc 0 1,
        ∀ v : C.positiveCore.Fiber (γ 0 (p, ⟨0, h₀⟩)), HEq (T t (p, ⟨0, h₀⟩) v) v) ∧
    ∃ q : M → ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × (M × positiveSpinors) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
        {z | (z.1, z.2.1) ∈ D} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × TotalSpace positiveSpinors C.positiveCore.Fiber => (z.2.proj, q z.1 z.2.proj z.2.snd))
        {z | (z.1, z.2.proj) ∈ D} ∧
      (∀ z : D, ∀ ξ : positiveSpinors, HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero (positiveChartCoframe C i) (Ψ z)).symm ξ)) ∧
        HEq ((centerInitialCoframe S U Φ hzero (positiveChartCoframe C i) (Ψ z)).symm ξ)
          (((positiveChartCoframe C i) (z : M × M).1).symm ξ))

#check @OriginalPositiveJointFrameStatement
#print OriginalPositiveJointFrameStatement
#print axioms OriginalPositiveJointFrameStatement

/-- The actual positive connection and canonical source frame construct
one joint radial frame family with retained original source/output fibers. -/
theorem originalPositiveJointFrame_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : D, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : D, ((Ψ z).1 : M) = (z : M × M).1) :
    OriginalPositiveJointFrameStatement A S U Φ hzero i D Ψ := by
  unfold OriginalPositiveJointFrameStatement
  dsimp only
  obtain ⟨T, hTzero, hTend, hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh, hTcentral⟩ :=
    originalPositiveCenterTransport_exists A hcov S U hU Φ hΦ hzero
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  obtain ⟨q, hqinverse, hqforward, hqendpoint⟩ :=
    originalPositiveOutputFrame_core (C := C) S U Φ hzero i hSi D Ψ hΨ hout hcenter
      T (hTc 1 h₁) (hTh 1 h₁) (fun e he => @hTf e he)
  exact ⟨T, hTzero, hTend, hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh, hTcentral,
    q, hqinverse, hqforward, hqendpoint⟩

#check @originalPositiveJointFrame_exists
#print axioms originalPositiveJointFrame_exists

private def originalNegativeOutputFrameStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (hzero : ∀ p ∈ S, Φ p 0 = p)
    (i : ι) (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
    (T : ∀ t : ℝ, ∀ a : S × U,
      C.negativeCore.Fiber (Φ a.1 ((0 : ℝ) • (a.2 : Model4))) ≃L[ℝ]
        C.negativeCore.Fiber (Φ a.1 (t • (a.2 : Model4)))) : Prop :=
    ∃ q : M → ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × (M × negativeSpinors) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
        {z | (z.1, z.2.1) ∈ D} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × TotalSpace negativeSpinors C.negativeCore.Fiber => (z.2.proj, q z.1 z.2.proj z.2.snd))
        {z | (z.1, z.2.proj) ∈ D} ∧
      (∀ z : D, ∀ ξ : negativeSpinors, HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero (negativeChartCoframe C i) (Ψ z)).symm ξ)) ∧
        HEq ((centerInitialCoframe S U Φ hzero (negativeChartCoframe C i) (Ψ z)).symm ξ)
          (((negativeChartCoframe C i) (z : M × M).1).symm ξ))

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem originalNegativeSourceFrame_joint_on
    (S : TopologicalSpace.Opens M) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i) : ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : M × negativeSpinors =>
        (⟨z.1, (negativeChartCoframe C i z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      ((S : Set M) ×ˢ univ) :=
    (negativeChartCoframe_inverse_joint C i).mono (fun _ hz => ⟨hSi hz.1, hz.2⟩)

omit [I.Boundaryless] in
private theorem originalNegativeOutputFrame_core
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (hzero : ∀ p ∈ S, Φ p 0 = p)
    (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : D, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : D, ((Ψ z).1 : M) = (z : M × M).1)
    (T : ∀ t : ℝ, ∀ a : S × U,
      C.negativeCore.Fiber (Φ a.1 ((0 : ℝ) • (a.2 : Model4))) ≃L[ℝ]
        C.negativeCore.Fiber (Φ a.1 (t • (a.2 : Model4))))
    (hc : ∀ a : S × U, ∀ b : ℂ, ∀ v, T 1 a (b • v) = b • T 1 a v)
    (hh : ∀ a : S × U, ∀ v w, inner ℂ (T 1 a v) (T 1 a w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization negativeSpinors
        (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e], ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, negativeSpinors))
      (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (ℝ × (S × U)) × negativeSpinors =>
        (⟨Φ z.1.2.1 (z.1.1 • (z.1.2.2 : Model4)), T z.1.1 z.1.2
          (e.symmL ℝ (Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : Model4))) z.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | z.1.1 ∈ Icc 0 1 ∧ Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : Model4)) ∈ e.baseSet}) :
    originalNegativeOutputFrameStatement S U Φ hzero i D Ψ T := by
  let : TopologicalSpace (TotalSpace negativeSpinors C.negativeCore.Fiber) :=
    C.negativeCore.toFiberBundleCore.toTopologicalSpace
  let : FiberBundle negativeSpinors C.negativeCore.Fiber :=
    C.negativeCore.toFiberBundleCore.fiberBundle
  let : VectorBundle ℝ negativeSpinors C.negativeCore.Fiber := C.negativeRealVectorBundle
  let e := C.negativeRealCore.localTriv i
  have houtput := @exists_jointOutputCoframe Model4 H M negativeSpinors
    inferInstance inferInstance inferInstance I inferInstance inferInstance
    inferInstance inferInstance C.negativeCore.Fiber
    C.negativeFiberNormedAddCommGroup C.negativeFiberInnerProductSpace
    S U Φ hzero (negativeChartCoframe C i)
    C.negativeCore.toFiberBundleCore.toTopologicalSpace
    C.negativeCore.toFiberBundleCore.fiberBundle C.negativeRealVectorBundle
    C.negativeContMDiffVectorBundle inferInstance (originalNegativeRealMetric (C := C))
    D Ψ hΨ hout hcenter T hc hh e ⟨⟨i, rfl⟩⟩ hSi
  have hsource := originalNegativeSourceFrame_joint_on (C := C) S i hSi
  exact houtput hsource (@hTf e ⟨⟨i, rfl⟩⟩)

/-- Transparent full original-family contract; the existence proof below
constructs every field. This is a proposition, not an assumed producer. -/
def OriginalNegativeJointFrameStatement
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (Φ : M → Model4 → M) (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι)
    (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U) : Prop :=
    let γ : ℝ → (S × U) → M := fun t z => Φ z.1 (t • (z.2 : Model4))
    ∃ T : ∀ t : ℝ, ∀ z : S × U, C.negativeCore.Fiber (γ 0 z) ≃L[ℝ] C.negativeCore.Fiber (γ t z),
      (∀ z : S × U, γ 0 z = (z.1 : M)) ∧
      (∀ z : S × U, γ 1 z = Φ z.1 z.2) ∧
      (∀ z : S × U, ∀ v : C.negativeCore.Fiber (γ 0 z), T 0 z v = v) ∧
      (∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, negativeSpinors))
          (I.prod 𝓘(ℝ, negativeSpinors)) ∞
          (fun z : (ℝ × (S × U)) × negativeSpinors =>
            (⟨γ z.1.1 z.1.2, T z.1.1 z.1.2 (e.symmL ℝ (γ 0 z.1.2) z.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ 0 z.1.2 ∈ e.baseSet}) ∧
      (∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
        ∀ [MemTrivializationAtlas e],
        ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Model4))).prod 𝓘(ℝ, negativeSpinors))
          (I.prod 𝓘(ℝ, negativeSpinors)) ∞
          (fun z : (ℝ × (S × U)) × negativeSpinors =>
            (⟨γ 0 z.1.2, (T z.1.1 z.1.2).symm
              (e.symmL ℝ (γ z.1.1 z.1.2) z.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
          {z | z.1.1 ∈ Icc 0 1 ∧ γ z.1.1 z.1.2 ∈ e.baseSet}) ∧
      (∀ z : S × U, ∀ v : C.negativeCore.Fiber (γ 0 z), ∀ t ∈ Icc 0 1,
        A.negativeCovariantDerivative.derivAlongWithin (fun t => γ t z) (fun t => T t z v) (Icc 0 1) t = 0) ∧
      (∀ z : S × U, ∀ v : C.negativeCore.Fiber (γ 0 z), A.negativeCovariantDerivative.IsPiecewiseParallelOn
        (fun t => γ t z) (fun t => T t z v) 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ a : ℂ, ∀ v : C.negativeCore.Fiber (γ 0 z),
        T t z (a • v) = a • T t z v) ∧
      (∀ t ∈ Icc 0 1, ∀ z : S × U, ∀ v w : C.negativeCore.Fiber (γ 0 z),
        inner ℂ (T t z v) (T t z w) = inner ℂ v w) ∧
      (∀ h₀ : (0 : Model4) ∈ U, ∀ p : S, ∀ t ∈ Icc 0 1,
        ∀ v : C.negativeCore.Fiber (γ 0 (p, ⟨0, h₀⟩)), HEq (T t (p, ⟨0, h₀⟩) v) v) ∧
    ∃ q : M → ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × (M × negativeSpinors) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
        {z | (z.1, z.2.1) ∈ D} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × TotalSpace negativeSpinors C.negativeCore.Fiber => (z.2.proj, q z.1 z.2.proj z.2.snd))
        {z | (z.1, z.2.proj) ∈ D} ∧
      (∀ z : D, ∀ ξ : negativeSpinors, HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero (negativeChartCoframe C i) (Ψ z)).symm ξ)) ∧
        HEq ((centerInitialCoframe S U Φ hzero (negativeChartCoframe C i) (Ψ z)).symm ξ)
          (((negativeChartCoframe C i) (z : M × M).1).symm ξ))

#check @OriginalNegativeJointFrameStatement
#print OriginalNegativeJointFrameStatement
#print axioms OriginalNegativeJointFrameStatement

/-- The actual negative connection and canonical source frame construct
one joint radial frame family with retained original source/output fibers. -/
theorem originalNegativeJointFrame_exists
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens Model4)
    (hU : StarConvex ℝ 0 (U : Set Model4)) (Φ : M → Model4 → M)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set Model4)))
    (hzero : ∀ p ∈ S, Φ p 0 = p) (i : ι) (hSi : (S : Set M) ⊆ C.baseSet i)
    (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, Model4)) ∞ Ψ)
    (hout : ∀ z : D, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : D, ((Ψ z).1 : M) = (z : M × M).1) :
    OriginalNegativeJointFrameStatement A S U Φ hzero i D Ψ := by
  unfold OriginalNegativeJointFrameStatement
  dsimp only
  obtain ⟨T, hTzero, hTend, hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh, hTcentral⟩ :=
    originalNegativeCenterTransport_exists A hcov S U hU Φ hΦ hzero
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  obtain ⟨q, hqinverse, hqforward, hqendpoint⟩ :=
    originalNegativeOutputFrame_core (C := C) S U Φ hzero i hSi D Ψ hΨ hout hcenter
      T (hTc 1 h₁) (hTh 1 h₁) (fun e he => @hTf e he)
  exact ⟨T, hTzero, hTend, hT₀, hTf, hTi, hTpar, hTpiece, hTc, hTh, hTcentral,
    q, hqinverse, hqforward, hqendpoint⟩

#check @originalNegativeJointFrame_exists
#print axioms originalNegativeJointFrame_exists

end IndexTheory.SpinCIndex.ProOriginalJointFrameConsumer
