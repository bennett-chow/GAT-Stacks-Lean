import IndexTheory.SpinCIndex.RadialCoframe
import SpinCIndex.evidence.ProParameterUnitaryCoframeConsumer

/-! Construct the actual transported unitary coframe and its joint inverse map.
Then descend that SAME frame to the actual open parameter/output domain.
Only proved equal base fibers are transported; outside-domain values have no
smoothness claim. These are conditional engines, not compact family estimates. -/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProTransportedFrameConsumer

variable {M F P : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℂ (V y)]
  {s t : P → M}

/-- The same time-one transport and prescribed source coframe define the output
coframe. No new independent inverse transport is selected. -/
def transportedCoframe (q₀ : ∀ p, V (s p) ≃ₗᵢ[ℂ] F)
    (T : ∀ p, V (s p) ≃L[ℝ] V (t p))
    (hc : ∀ p, ∀ a : ℂ, ∀ v, T p (a • v) = a • T p v)
    (hh : ∀ p, ∀ v w, inner ℂ (T p v) (T p w) = inner ℂ v w)
    (p : P) : V (t p) ≃ₗᵢ[ℂ] F :=
  (complexUnitaryOfRealEquiv (T p) (hc p) (hh p)).symm.trans (q₀ p)

/-- The inverse coframe is literally the original transported source vector. -/
theorem transportedCoframe_inverse (q₀ : ∀ p, V (s p) ≃ₗᵢ[ℂ] F)
    (T : ∀ p, V (s p) ≃L[ℝ] V (t p))
    (hc : ∀ p, ∀ a : ℂ, ∀ v, T p (a • v) = a • T p v)
    (hh : ∀ p, ∀ v w, inner ℂ (T p v) (T p w) = inner ℂ v w)
    (p : P) (ξ : F) :
    (transportedCoframe q₀ T hc hh p).symm ξ = T p ((q₀ p).symm ξ) := rfl

/-- Retain a prescribed source coframe under a proved equality of base points. -/
def sourceCoframeAlongEqualBase {b : P → M} (hbase : ∀ p, s p = b p)
    (q : ∀ p, V (b p) ≃ₗᵢ[ℂ] F) (p : P) : V (s p) ≃ₗᵢ[ℂ] F :=
  (fiberEqUnitary (V := V) (hbase p)).trans (q p)

theorem sourceCoframeAlongEqualBase_inverse_heq {b : P → M}
    (hbase : ∀ p, s p = b p) (q : ∀ p, V (b p) ≃ₗᵢ[ℂ] F) (p : P) (ξ : F) :
    HEq ((sourceCoframeAlongEqualBase hbase q p).symm ξ) ((q p).symm ξ) := by
  simp only [sourceCoframeAlongEqualBase, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, fiberEqUnitary_symm]
  exact fiberEqUnitary_apply_heq _ _

section SmoothTransport
variable {E H EP HP : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Compose the actual joint source vectors with the SAME transport atlas law.
One original source chart covers the parameter family; no global base frame
or smoothness of unrelated fixed-center choices is assumed. -/
theorem contMDiff_transportedCoframe_inverse
    (q₀ : ∀ p, V (s p) ≃ₗᵢ[ℂ] F)
    (T : ∀ p, V (s p) ≃L[ℝ] V (t p))
    (hc : ∀ p, ∀ a : ℂ, ∀ v, T p (a • v) = a • T p v)
    (hh : ∀ p, ∀ v w, inner ℂ (T p v) (T p w) = inner ℂ v w)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : ∀ p, s p ∈ e.baseSet)
    (hq₀ : ContMDiff (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F => (⟨s z.1, (q₀ z.1).symm z.2⟩ : TotalSpace F V)))
    (hT : ContMDiffOn (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F => (⟨t z.1, T z.1 (e.symmL ℝ (s z.1) z.2)⟩ : TotalSpace F V))
      {z | s z.1 ∈ e.baseSet}) :
    ContMDiff (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F =>
        (⟨t z.1, (transportedCoframe q₀ T hc hh z.1).symm z.2⟩ : TotalSpace F V)) := by
  have hcoord := (e.contMDiff_iff (IB := I) (fun z : P × F => e.mem_source.mpr (he z.1))).mp hq₀
  have harg := contMDiff_fst.prodMk hcoord.2
  have h := hT.comp_contMDiff harg (fun z => he z.1)
  apply h.congr
  intro z
  apply TotalSpace.mk_inj.mpr
  rw [transportedCoframe_inverse]
  change T z.1 ((q₀ z.1).symm z.2) = T z.1
    (e.symmL ℝ (s z.1) (e (⟨s z.1, (q₀ z.1).symm z.2⟩ : TotalSpace F V)).2)
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ (he z.1)]
  rw [e.symmL_continuousLinearMapAt (he z.1)]

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- The original joint source-frame regularity survives the ACTUAL initial
base equality. No independent smoothness of a cast family is postulated. -/
theorem contMDiff_sourceCoframeAlongEqualBase_inverse {b : P → M}
    (hbase : ∀ p, s p = b p) (q : ∀ p, V (b p) ≃ₗᵢ[ℂ] F)
    (hq : ContMDiff (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F => (⟨b z.1, (q z.1).symm z.2⟩ : TotalSpace F V))) :
    ContMDiff (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F => (⟨s z.1,
        (sourceCoframeAlongEqualBase hbase q z.1).symm z.2⟩ : TotalSpace F V)) := by
  apply hq.congr
  intro z
  exact TotalSpace.ext (hbase z.1) (sourceCoframeAlongEqualBase_inverse_heq hbase q z.1 z.2)

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- The SAME joint transport gives its time-one atlas law on the whole open
parameter domain, despite time one being an endpoint of the closed interval. -/
theorem contMDiffOn_transport_time_one
    (γ : ℝ → P → M) (T : ∀ a : ℝ, ∀ p, V (γ 0 p) ≃L[ℝ] V (γ a p))
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [e.IsLinear ℝ]
    (hT : ContMDiffOn ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (ℝ × P) × F => (⟨γ z.1.1 z.1.2,
        T z.1.1 z.1.2 (e.symmL ℝ (γ 0 z.1.2) z.2)⟩ : TotalSpace F V))
      {z | z.1.1 ∈ Icc 0 1 ∧ γ 0 z.1.2 ∈ e.baseSet}) :
    ContMDiffOn (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F => (⟨γ 1 z.1,
        T 1 z.1 (e.symmL ℝ (γ 0 z.1) z.2)⟩ : TotalSpace F V))
      {z | γ 0 z.1 ∈ e.baseSet} := by
  exact hT.comp
    ((contMDiffOn_const.prodMk contMDiffOn_fst).prodMk contMDiffOn_snd)
    (fun _ hz => ⟨by constructor <;> norm_num, hz⟩)

end SmoothTransport

section Domain
variable {Q : Type*} [TopologicalSpace Q] [TopologicalSpace M]
  (D : TopologicalSpace.Opens (Q × M)) (Ψ : D → P)
  (hout : ∀ z : D, t (Ψ z) = (z : Q × M).2)
  (qP : ∀ p, V (t p) ≃ₗᵢ[ℂ] F)
  (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F)

/-- Transport a coframe from its true endpoint to the equal original output
fiber. The arbitrary pointwise outside frame only makes this function total. -/
def coframeOnParameterDomain (p : Q) (y : M) : V y ≃ₗᵢ[ℂ] F := by
  classical
  exact if h : (p, y) ∈ D then
    (fiberEqUnitary (V := V) (hout ⟨(p, y), h⟩).symm).trans (qP (Ψ ⟨(p, y), h⟩))
    else qoutside y

/-- The output inverse coframe has the SAME endpoint vector on the actual domain. -/
theorem coframeOnParameterDomain_inverse_heq (z : D) (ξ : F) :
    HEq ((coframeOnParameterDomain D Ψ hout qP qoutside (z : Q × M).1
      (z : Q × M).2).symm ξ) ((qP (Ψ z)).symm ξ) := by
  classical
  simp only [coframeOnParameterDomain, dite_eq_left z.property,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, fiberEqUnitary_symm]
  exact fiberEqUnitary_apply_heq _ _

/-- The descended output vector is the SAME actual transported source vector.
The dependent-fiber comparison is retained explicitly. -/
theorem coframeOnParameterDomain_transported_inverse_heq
    (q₀ : ∀ p, V (s p) ≃ₗᵢ[ℂ] F)
    (T : ∀ p, V (s p) ≃L[ℝ] V (t p))
    (hc : ∀ p, ∀ a : ℂ, ∀ v, T p (a • v) = a • T p v)
    (hh : ∀ p, ∀ v w, inner ℂ (T p v) (T p w) = inner ℂ v w)
    (z : D) (ξ : F) :
    HEq ((coframeOnParameterDomain D Ψ hout (transportedCoframe q₀ T hc hh) qoutside
      (z : Q × M).1 (z : Q × M).2).symm ξ) (T (Ψ z) ((q₀ (Ψ z)).symm ξ)) := by
  exact (coframeOnParameterDomain_inverse_heq D Ψ hout
    (transportedCoframe q₀ T hc hh) qoutside z ξ).trans
      (heq_of_eq (transportedCoframe_inverse q₀ T hc hh (Ψ z) ξ))

/-- Along an actual constant central ray, the output inverse coframe retains
its original prescribed source vector. This does not choose another frame. -/
theorem coframeOnParameterDomain_center_inverse_heq
    (q₀ : ∀ p, V (s p) ≃ₗᵢ[ℂ] F)
    (T : ∀ p, V (s p) ≃L[ℝ] V (t p))
    (hc : ∀ p, ∀ a : ℂ, ∀ v, T p (a • v) = a • T p v)
    (hh : ∀ p, ∀ v w, inner ℂ (T p v) (T p w) = inner ℂ v w)
    (z : D) (hcenter : ∀ v, HEq (T (Ψ z) v) v) (ξ : F) :
    HEq ((coframeOnParameterDomain D Ψ hout (transportedCoframe q₀ T hc hh) qoutside
      (z : Q × M).1 (z : Q × M).2).symm ξ) ((q₀ (Ψ z)).symm ξ) := by
  exact (coframeOnParameterDomain_transported_inverse_heq D Ψ hout qoutside
    q₀ T hc hh z ξ).trans (hcenter _)

variable {E H EP HP EQ HQ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [ChartedSpace HQ Q]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [VectorBundle ℝ F V] in
/-- The SAME coframe descends along the actual smooth joint inverse to the
original open center/output domain, preserving joint fiber-vector smoothness. -/
theorem contMDiffOn_coframeOnParameterDomain_inverse
    (hΨ : ContMDiff (IQ.prod I) IP ∞ Ψ)
    (hqP : ContMDiff (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F => (⟨t z.1, (qP z.1).symm z.2⟩ : TotalSpace F V))) :
    ContMDiffOn (IQ.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : Q × (M × F) =>
        (⟨z.2.1, (coframeOnParameterDomain D Ψ hout qP qoutside z.1 z.2.1).symm z.2.2⟩ :
          TotalSpace F V)) {z | (z.1, z.2.1) ∈ D} := by
  let W : TopologicalSpace.Opens (Q × (M × F)) :=
    ⟨{z | (z.1, z.2.1) ∈ D}, D.isOpen.preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))⟩
  let d : W → D := fun z => ⟨((z : Q × (M × F)).1, (z : Q × (M × F)).2.1), z.property⟩
  have hd₀ : ContMDiff (IQ.prod (I.prod 𝓘(ℝ, F))) (IQ.prod I) ∞
      (fun z : W => ((z : Q × (M × F)).1, (z : Q × (M × F)).2.1)) :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).comp contMDiff_subtype_val
  have hd : ContMDiff (IQ.prod (I.prod 𝓘(ℝ, F))) (IQ.prod I) ∞ d :=
    (ContMDiff.subtypeVal_comp_iff D d).mp hd₀
  have hξ : ContMDiff (IQ.prod (I.prod 𝓘(ℝ, F))) 𝓘(ℝ, F) ∞
      (fun z : W => (z : Q × (M × F)).2.2) :=
    (contMDiff_snd.comp contMDiff_snd).comp contMDiff_subtype_val
  have h := hqP.comp ((hΨ.comp hd).prodMk hξ)
  have hlocal : ContMDiff (IQ.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : W =>
        (⟨(z : Q × (M × F)).2.1,
          (coframeOnParameterDomain D Ψ hout qP qoutside (z : Q × (M × F)).1
            (z : Q × (M × F)).2.1).symm (z : Q × (M × F)).2.2⟩ : TotalSpace F V)) := by
    apply h.congr
    intro z
    apply TotalSpace.ext
    · exact (hout (d z)).symm
    · exact coframeOnParameterDomain_inverse_heq D Ψ hout qP qoutside (d z)
        (z : Q × (M × F)).2.2
  intro z hz
  exact ((contMDiffAt_subtype_iff (x := (⟨z, hz⟩ : W))).mp (hlocal ⟨z, hz⟩)).contMDiffWithinAt

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)

variable [FiniteDimensional ℝ F] [IsContMDiffRiemannianBundle I ∞ F V]

/-- The original smooth metric derives the SAME forward evaluation map from
the constructed joint inverse frame. No extra forward regularity is assumed. -/
theorem contMDiffOn_coframeOnParameterDomain_forward
    (hΨ : ContMDiff (IQ.prod I) IP ∞ Ψ)
    (hqP : ContMDiff (IP.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : P × F => (⟨t z.1, (qP z.1).symm z.2⟩ : TotalSpace F V))) :
    ContMDiffOn (IQ.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : Q × TotalSpace F V =>
        (z.2.proj, coframeOnParameterDomain D Ψ hout qP qoutside z.1 z.2.proj z.2.snd))
      {z | (z.1, z.2.proj) ∈ D} := by
  exact ProParameterUnitaryCoframeConsumer.contMDiffOn_parameterUnitaryCoframe_of_inverse_map
    (fun p => realUnitaryCoframe (coframeOnParameterDomain D Ψ hout qP qoutside p))
    (contMDiffOn_coframeOnParameterDomain_inverse D Ψ hout qP qoutside hΨ hqP)

end Domain

#check @transportedCoframe
#print axioms transportedCoframe
#check @transportedCoframe_inverse
#print axioms transportedCoframe_inverse
#check @contMDiff_transportedCoframe_inverse
#print axioms contMDiff_transportedCoframe_inverse
#check @coframeOnParameterDomain
#print axioms coframeOnParameterDomain
#check @coframeOnParameterDomain_inverse_heq
#print axioms coframeOnParameterDomain_inverse_heq
#check @contMDiffOn_coframeOnParameterDomain_inverse
#print axioms contMDiffOn_coframeOnParameterDomain_inverse
#check @coframeOnParameterDomain_transported_inverse_heq
#print axioms coframeOnParameterDomain_transported_inverse_heq
#check @coframeOnParameterDomain_center_inverse_heq
#print axioms coframeOnParameterDomain_center_inverse_heq
#check @contMDiffOn_coframeOnParameterDomain_forward
#print axioms contMDiffOn_coframeOnParameterDomain_forward
#check @sourceCoframeAlongEqualBase
#print axioms sourceCoframeAlongEqualBase
#check @sourceCoframeAlongEqualBase_inverse_heq
#print axioms sourceCoframeAlongEqualBase_inverse_heq
#check @contMDiff_sourceCoframeAlongEqualBase_inverse
#print axioms contMDiff_sourceCoframeAlongEqualBase_inverse
#check @contMDiffOn_transport_time_one
#print axioms contMDiffOn_transport_time_one
end IndexTheory.SpinCIndex.ProTransportedFrameConsumer
