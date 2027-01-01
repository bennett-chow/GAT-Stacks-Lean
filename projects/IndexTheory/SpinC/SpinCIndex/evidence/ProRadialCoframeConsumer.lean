import SpinCIndex.evidence.ProHermitianMetricConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer
import IndexTheory.SpinCIndex.RadialParallelTransport
import IndexTheory.SpinCIndex.ConnectionCurveReparam
import IndexTheory.SpinCIndex.RadialConnectionGauge
import SpinCIndex.evidence.ProRadialCoherenceConsumer
import IndexTheory.SpinCIndex.RadialCoframe

/-! Constructed radial coframes on both original chiral bundles. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProRadialCoframeConsumer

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
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric


omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem originalPositiveRadialCoframe_core
    (U : TopologicalSpace.Opens Model4)
    {Φ : Model4 → M}
    (S : Set M) (Ψ : M → U)
    (hinv : ∀ y ∈ S, Φ (Ψ y : Model4) = y)
    (hmap : ∀ p : U, Φ (p : Model4) ∈ S) (hleft : ∀ p : U, Ψ (Φ (p : Model4)) = p)
    (hΨ : ContMDiffOn I 𝓘(ℝ, Model4) ∞ Ψ S)
    (q₀ : C.positiveCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] positiveSpinors)
    (T : ∀ t : ℝ, ∀ p : U, C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ]
      C.positiveCore.Fiber (Φ (t • (p : Model4))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun q : (ℝ × U) × positiveSpinors =>
          (⟨Φ (q.1.1 • (q.1.2 : Model4)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : Model4))) q.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : Model4)) ∈ e.baseSet})
    :
    let e := trivializationAt positiveSpinors C.positiveCore.Fiber (Φ 0)
    let η := fun (p : U) (ξ : positiveSpinors) =>
      e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
        (e.continuousLinearMapAt ℝ (Φ 0) (q₀.symm ξ))
    ∃ q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      (∀ p : U, ∀ ξ : positiveSpinors, HEq ((q (Φ (p : Model4))).symm ξ) (T 1 p (η p ξ))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × positiveSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (S ×ˢ univ) := by
  dsimp only
  exact exists_radialCoframeOnChart (I := I) (V := C.positiveCore.Fiber) (F := positiveSpinors)
    U S Ψ hinv hmap hleft hΨ q₀ T hc hh (fun e he => @hTf e he)
    (fun _ => LinearIsometryEquiv.refl ℂ positiveSpinors)
    (trivializationAt positiveSpinors C.positiveCore.Fiber (Φ 0))
    (mem_baseSet_trivializationAt positiveSpinors C.positiveCore.Fiber (Φ 0))

omit [I.Boundaryless] in
/-- Construct the SAME original unitary radial coframe and derive its endpoint
formula, joint inverse-frame smoothness, prescribed center value and actual
defined radial gauge. No endpoint-coframe or parallel-frame conclusion is an input. -/
theorem originalPositiveRadialCoframe_exists
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    (h₀ : (0 : Model4) ∈ U) {Φ : Model4 → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, Model4) I ∞ Φ U)
    (S : Set M) (hS : IsOpen S) (Ψ : M → U)
    (hinv : ∀ y ∈ S, Φ (Ψ y : Model4) = y)
    (hmap : ∀ p : U, Φ (p : Model4) ∈ S) (hleft : ∀ p : U, Ψ (Φ (p : Model4)) = p)
    (hΨ : ContMDiffOn I 𝓘(ℝ, Model4) ∞ Ψ S)
    (q₀ : C.positiveCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] positiveSpinors)
    (T : ∀ t : ℝ, ∀ p : U, C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ]
      C.positiveCore.Fiber (Φ (t • (p : Model4))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization positiveSpinors (TotalSpace.proj : TotalSpace positiveSpinors C.positiveCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun q : (ℝ × U) × positiveSpinors =>
          (⟨Φ (q.1.1 • (q.1.2 : Model4)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : Model4))) q.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : Model4)) ∈ e.baseSet})
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
      (w : C.positiveCore.Fiber (Φ ((0 : ℝ) • (r • (p : Model4))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (hTpar : ∀ p : U, ∀ v : C.positiveCore.Fiber (Φ ((0 : ℝ) • (p : Model4))),
      ∀ t ∈ Icc 0 1, A.positiveCovariantDerivative.derivAlongWithin
        (fun s : ℝ => Φ (s • (p : Model4))) (fun s => T s p v) (Icc 0 1) t = 0)
    (hcenter : ∀ v : C.positiveCore.Fiber (Φ ((0 : ℝ) • (0 : Model4))),
      HEq (T 1 ⟨0, h₀⟩ v) v) :
    let e := trivializationAt positiveSpinors C.positiveCore.Fiber (Φ 0)
    let η := fun (p : U) (ξ : positiveSpinors) =>
      e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
        (e.continuousLinearMapAt ℝ (Φ 0) (q₀.symm ξ))
    ∃ q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors,
      (∀ p : U, ∀ ξ : positiveSpinors, HEq ((q (Φ (p : Model4))).symm ξ) (T 1 p (η p ξ))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : M × positiveSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (S ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, positiveSpinors)) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun v : TotalSpace positiveSpinors C.positiveCore.Fiber => (v.proj, q v.proj v.2))
        (TotalSpace.proj ⁻¹' S) ∧
      (∀ ξ : positiveSpinors, (q (Φ 0)).symm ξ = q₀.symm ξ) ∧
      (∀ p : U, pulledColumnConnectionForm A.positiveCovariantDerivative
        (realUnitaryCoframe q) Φ (p : Model4) (p : Model4) = 0) := by
  dsimp only
  let e := trivializationAt positiveSpinors C.positiveCore.Fiber (Φ 0)
  have he : Φ 0 ∈ e.baseSet := mem_baseSet_trivializationAt positiveSpinors C.positiveCore.Fiber (Φ 0)
  let η := fun (p : U) (ξ : positiveSpinors) =>
    e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
      (e.continuousLinearMapAt ℝ (Φ 0) (q₀.symm ξ))
  obtain ⟨q, hept, hsmooth⟩ := originalPositiveRadialCoframe_core
    U S Ψ hinv hmap hleft hΨ q₀ T hc hh hTf
  have hsections (ξ : positiveSpinors) :
      ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) S :=
    hsmooth.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  refine ⟨q, hept, hsmooth, ?_, ?_, ?_⟩
  · exact LinearIsometryEquiv.contMDiffOn_coframe (I := I) (V := C.positiveCore.Fiber)
      (F := positiveSpinors) (q := realUnitaryCoframe q) hsections
  · intro ξ
    exact eq_of_heq ((hept ⟨0, h₀⟩ ξ).trans ((hcenter (η ⟨0, h₀⟩ ξ)).trans
      (initialVector_in_radial_source_heq e he (0 : Model4) (q₀.symm ξ))))
  · intro p
    apply ProRadialCoherenceConsumer.originalPositiveRadialGauge_of_endpoint_transport
      A q U hU T hscale η
    · intro r s ξ
      exact (initialVector_in_radial_source_heq e he (r : Model4) (q₀.symm ξ)).trans
        (initialVector_in_radial_source_heq e he (s : Model4) (q₀.symm ξ)).symm
    · exact hept
    · intro r ξ t ht
      exact hTpar r (η r ξ) t ht
    · intro ξ
      exact ((hsections ξ).contMDiffAt (hS.mem_nhds (hmap p))).of_le (by simp)
    · exact (hΦ.contMDiffAt (U.isOpen.mem_nhds p.property)).mdifferentiableAt (by simp)

#check @originalPositiveRadialCoframe_exists
#print axioms originalPositiveRadialCoframe_exists

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem originalNegativeRadialCoframe_core
    (U : TopologicalSpace.Opens Model4)
    {Φ : Model4 → M}
    (S : Set M) (Ψ : M → U)
    (hinv : ∀ y ∈ S, Φ (Ψ y : Model4) = y)
    (hmap : ∀ p : U, Φ (p : Model4) ∈ S) (hleft : ∀ p : U, Ψ (Φ (p : Model4)) = p)
    (hΨ : ContMDiffOn I 𝓘(ℝ, Model4) ∞ Ψ S)
    (q₀ : C.negativeCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] negativeSpinors)
    (T : ∀ t : ℝ, ∀ p : U, C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ]
      C.negativeCore.Fiber (Φ (t • (p : Model4))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun q : (ℝ × U) × negativeSpinors =>
          (⟨Φ (q.1.1 • (q.1.2 : Model4)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : Model4))) q.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : Model4)) ∈ e.baseSet})
    :
    let e := trivializationAt negativeSpinors C.negativeCore.Fiber (Φ 0)
    let η := fun (p : U) (ξ : negativeSpinors) =>
      e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
        (e.continuousLinearMapAt ℝ (Φ 0) (q₀.symm ξ))
    ∃ q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      (∀ p : U, ∀ ξ : negativeSpinors, HEq ((q (Φ (p : Model4))).symm ξ) (T 1 p (η p ξ))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × negativeSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (S ×ˢ univ) := by
  dsimp only
  exact exists_radialCoframeOnChart (I := I) (V := C.negativeCore.Fiber) (F := negativeSpinors)
    U S Ψ hinv hmap hleft hΨ q₀ T hc hh (fun e he => @hTf e he)
    (fun _ => LinearIsometryEquiv.refl ℂ negativeSpinors)
    (trivializationAt negativeSpinors C.negativeCore.Fiber (Φ 0))
    (mem_baseSet_trivializationAt negativeSpinors C.negativeCore.Fiber (Φ 0))

omit [I.Boundaryless] in
/-- Construct the SAME original unitary radial coframe and derive its endpoint
formula, joint inverse-frame smoothness, prescribed center value and actual
defined radial gauge. No endpoint-coframe or parallel-frame conclusion is an input. -/
theorem originalNegativeRadialCoframe_exists
    (U : TopologicalSpace.Opens Model4) (hU : StarConvex ℝ 0 (U : Set Model4))
    (h₀ : (0 : Model4) ∈ U) {Φ : Model4 → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, Model4) I ∞ Φ U)
    (S : Set M) (hS : IsOpen S) (Ψ : M → U)
    (hinv : ∀ y ∈ S, Φ (Ψ y : Model4) = y)
    (hmap : ∀ p : U, Φ (p : Model4) ∈ S) (hleft : ∀ p : U, Ψ (Φ (p : Model4)) = p)
    (hΨ : ContMDiffOn I 𝓘(ℝ, Model4) ∞ Ψ S)
    (q₀ : C.negativeCore.Fiber (Φ 0) ≃ₗᵢ[ℂ] negativeSpinors)
    (T : ∀ t : ℝ, ∀ p : U, C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))) ≃L[ℝ]
      C.negativeCore.Fiber (Φ (t • (p : Model4))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization negativeSpinors (TotalSpace.proj : TotalSpace negativeSpinors C.negativeCore.Fiber → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model4)).prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun q : (ℝ × U) × negativeSpinors =>
          (⟨Φ (q.1.1 • (q.1.2 : Model4)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : Model4))) q.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : Model4)) ∈ e.baseSet})
    (hscale : ∀ (p : U) (r : ℝ) (hr : r ∈ Icc 0 1)
      (v : C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))))
      (w : C.negativeCore.Fiber (Φ ((0 : ℝ) • (r • (p : Model4))))), HEq w v → ∀ t ∈ Icc 0 1,
      HEq (T t ⟨r • (p : Model4), hU.smul_mem p.property hr.1 hr.2⟩ w) (T (r * t) p v))
    (hTpar : ∀ p : U, ∀ v : C.negativeCore.Fiber (Φ ((0 : ℝ) • (p : Model4))),
      ∀ t ∈ Icc 0 1, A.negativeCovariantDerivative.derivAlongWithin
        (fun s : ℝ => Φ (s • (p : Model4))) (fun s => T s p v) (Icc 0 1) t = 0)
    (hcenter : ∀ v : C.negativeCore.Fiber (Φ ((0 : ℝ) • (0 : Model4))),
      HEq (T 1 ⟨0, h₀⟩ v) v) :
    let e := trivializationAt negativeSpinors C.negativeCore.Fiber (Φ 0)
    let η := fun (p : U) (ξ : negativeSpinors) =>
      e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
        (e.continuousLinearMapAt ℝ (Φ 0) (q₀.symm ξ))
    ∃ q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors,
      (∀ p : U, ∀ ξ : negativeSpinors, HEq ((q (Φ (p : Model4))).symm ξ) (T 1 p (η p ξ))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : M × negativeSpinors =>
          (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (S ×ˢ univ) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, negativeSpinors)) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun v : TotalSpace negativeSpinors C.negativeCore.Fiber => (v.proj, q v.proj v.2))
        (TotalSpace.proj ⁻¹' S) ∧
      (∀ ξ : negativeSpinors, (q (Φ 0)).symm ξ = q₀.symm ξ) ∧
      (∀ p : U, pulledColumnConnectionForm A.negativeCovariantDerivative
        (realUnitaryCoframe q) Φ (p : Model4) (p : Model4) = 0) := by
  dsimp only
  let e := trivializationAt negativeSpinors C.negativeCore.Fiber (Φ 0)
  have he : Φ 0 ∈ e.baseSet := mem_baseSet_trivializationAt negativeSpinors C.negativeCore.Fiber (Φ 0)
  let η := fun (p : U) (ξ : negativeSpinors) =>
    e.symmL ℝ (Φ ((0 : ℝ) • (p : Model4)))
      (e.continuousLinearMapAt ℝ (Φ 0) (q₀.symm ξ))
  obtain ⟨q, hept, hsmooth⟩ := originalNegativeRadialCoframe_core
    U S Ψ hinv hmap hleft hΨ q₀ T hc hh hTf
  have hsections (ξ : negativeSpinors) :
      ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) S :=
    hsmooth.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)
  refine ⟨q, hept, hsmooth, ?_, ?_, ?_⟩
  · exact LinearIsometryEquiv.contMDiffOn_coframe (I := I) (V := C.negativeCore.Fiber)
      (F := negativeSpinors) (q := realUnitaryCoframe q) hsections
  · intro ξ
    exact eq_of_heq ((hept ⟨0, h₀⟩ ξ).trans ((hcenter (η ⟨0, h₀⟩ ξ)).trans
      (initialVector_in_radial_source_heq e he (0 : Model4) (q₀.symm ξ))))
  · intro p
    apply ProRadialCoherenceConsumer.originalNegativeRadialGauge_of_endpoint_transport
      A q U hU T hscale η
    · intro r s ξ
      exact (initialVector_in_radial_source_heq e he (r : Model4) (q₀.symm ξ)).trans
        (initialVector_in_radial_source_heq e he (s : Model4) (q₀.symm ξ)).symm
    · exact hept
    · intro r ξ t ht
      exact hTpar r (η r ξ) t ht
    · intro ξ
      exact ((hsections ξ).contMDiffAt (hS.mem_nhds (hmap p))).of_le (by simp)
    · exact (hΦ.contMDiffAt (U.isOpen.mem_nhds p.property)).mdifferentiableAt (by simp)

#check @originalNegativeRadialCoframe_exists
#print axioms originalNegativeRadialCoframe_exists

end IndexTheory.SpinCIndex.ProRadialCoframeConsumer
