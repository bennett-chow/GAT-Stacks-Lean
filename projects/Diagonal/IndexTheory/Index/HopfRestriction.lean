import IndexTheory.Index.HopfAssociatedQuotient
import IndexTheory.Index.AssociatedEquivariantMap
import IndexTheory.Index.AssociatedFiberEvaluation

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.HopfRestriction
open Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitAssociatedQuotient
open IndexTheory.Donaldson.ComplexProjectiveLink (UnitSphere)
open IndexTheory.Donaldson
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [MulAction Circle Y]
  (h : C(UnitSphere E,Y)) (heq : ∀ (z : Circle) x, h (z • x)=z • h x)

/-- The actual projective map induced by the original equivariant sphere map. -/
def baseMap : Projectivization ℂ E → QuotientBase (X := Y) :=
  AssociatedEquivariantMap.baseMap h heq ∘ ComplexProjectiveLink.quotientHomeomorph.symm

@[simp] theorem baseMap_projection (x : UnitSphere E) :
    baseMap h heq (ComplexProjectiveLink.projection x)=projection (h x) := by
  rw [← ComplexProjectiveLink.quotientHomeomorph_mk x]
  change AssociatedEquivariantMap.baseMap h heq
    (ComplexProjectiveLink.quotientHomeomorph.symm (ComplexProjectiveLink.quotientHomeomorph (Quotient.mk _ x)))=_
  rw [Homeomorph.symm_apply_apply,AssociatedEquivariantMap.baseMap_mk]

theorem continuous_baseMap : Continuous (baseMap h heq) := by
  have hc : Continuous (AssociatedEquivariantMap.baseMap h heq) :=
    (continuous_quot_mk.comp h.continuous).quotient_lift _
  exact hc.comp ComplexProjectiveLink.quotientHomeomorph.continuous_symm

def fiberMap (q : Projectivization ℂ E) (x : ComplexHopfAtlas.Fiber q) : Fiber (baseMap h heq q) :=
  ⟨h x.val,by rw [← baseMap_projection h heq,x.property]⟩

theorem fiberMap_equivariant (q : Projectivization ℂ E) (z : Circle) (x : ComplexHopfAtlas.Fiber q) :
    fiberMap h heq q (z • x)=z • fiberMap h heq q x := Subtype.ext (heq z x.val)

variable [IsCancelSMul Circle Y]

def linePullback (n : ℤ) (q : Projectivization ℂ E) :
    Line n (baseMap h heq q) ≃L[ℂ] ComplexHopfAtlas.AssociatedLine n q :=
  (evaluation n _ (fiberMap h heq q ⟨ComplexHopfAtlas.sphereRep q,ComplexHopfAtlas.projection_sphereRep q⟩)).trans
    (ComplexHopfAtlas.associatedLineEval n q ⟨ComplexHopfAtlas.sphereRep q,ComplexHopfAtlas.projection_sphereRep q⟩).symm

theorem linePullback_apply (n : ℤ) (q : Projectivization ℂ E)
    (f : Line n (baseMap h heq q)) (x : ComplexHopfAtlas.Fiber q) :
    linePullback h heq n q f x=f (fiberMap h heq q x) := by
  let x0 : ComplexHopfAtlas.Fiber q := ⟨ComplexHopfAtlas.sphereRep q,ComplexHopfAtlas.projection_sphereRep q⟩
  have hx : x=(x /ₛ x0) • x0 := (sdiv_smul x x0).symm
  rw [hx,fiberMap_equivariant,map_smulₛₗ,map_smulₛₗ]
  congr 1
  exact (ComplexHopfAtlas.associatedLineEval n q x0).apply_symm_apply (f (fiberMap h heq q x0))

variable [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]

def totalMap (n : ℤ) : TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := E) n) → TotalSpace ℂ (Line (X := Y) n) :=
  OrbitAssociatedQuotientTopology.quotientHomeomorph n ∘ AssociatedEquivariantMap.associatedMap h heq n ∘
    (HopfAssociatedQuotient.quotientHomeomorph n).symm

theorem continuous_totalMap (n : ℤ) : Continuous (totalMap h heq n) :=
  (OrbitAssociatedQuotientTopology.quotientHomeomorph n).continuous.comp
    ((AssociatedEquivariantMap.continuous_associatedMap h heq h.continuous n).comp
      (HopfAssociatedQuotient.quotientHomeomorph n).continuous_symm)

theorem totalMap_classOf (n : ℤ) (p : Pair (UnitSphere E) n) :
    totalMap h heq n (HopfAssociatedQuotient.classOf n p)=OrbitAssociatedQuotient.classOf n (h p.1,p.2) := by
  change OrbitAssociatedQuotientTopology.quotientHomeomorph n
    (AssociatedEquivariantMap.associatedMap h heq n ((HopfAssociatedQuotient.quotientHomeomorph n).symm
      (HopfAssociatedQuotient.quotientHomeomorph n (Quotient.mk _ p))))=_
  rw [Homeomorph.symm_apply_apply,AssociatedEquivariantMap.associatedMap_mk,
    OrbitAssociatedQuotientTopology.quotientHomeomorph_mk]

theorem totalMap_fiber (n : ℤ) (q : Projectivization ℂ E) (f : ComplexHopfAtlas.AssociatedLine n q) :
    totalMap h heq n ⟨q,f⟩=⟨baseMap h heq q,(linePullback h heq n q).symm f⟩ := by
  let x : ComplexHopfAtlas.Fiber q := ⟨ComplexHopfAtlas.sphereRep q,ComplexHopfAtlas.projection_sphereRep q⟩
  have hf : (⟨q,f⟩:TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine n))=HopfAssociatedQuotient.classOf n (x.val,f x) := by
    rw [HopfAssociatedQuotient.classOf_fiber]
    congr 1
    exact ((ComplexHopfAtlas.associatedLineEval n q x).symm_apply_apply f).symm
  calc
    totalMap h heq n ⟨q,f⟩=totalMap h heq n (HopfAssociatedQuotient.classOf n (x.val,f x)) := congrArg (totalMap h heq n) hf
    _=OrbitAssociatedQuotient.classOf n (h x.val,f x) := totalMap_classOf h heq n (show Pair (UnitSphere E) n from (x.val,f x))
    _=⟨baseMap h heq q,(linePullback h heq n q).symm f⟩ := ?_
  change OrbitAssociatedQuotient.classOf n ((fiberMap h heq q x).val,f x)=_
  rw [OrbitAssociatedQuotient.classOf_fiber]
  congr 1

/-- Exact native pullback carrier, retaining the genuine accepted Hopf line. -/
def pullbackEquiv (n : ℤ) : TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := E) n) ≃
    TotalSpace ℂ ((baseMap h heq) *ᵖ (Line (X := Y) n)) where
  toFun z := ⟨z.proj,(linePullback h heq n z.proj).symm z.snd⟩
  invFun z := ⟨z.proj,linePullback h heq n z.proj z.snd⟩
  left_inv z := by cases z; simp
  right_inv z := by
    cases z with
    | mk q f => exact congrArg (TotalSpace.mk q) ((linePullback h heq n q).symm_apply_apply f)

theorem continuous_pullbackForward (n : ℤ) : Continuous (pullbackEquiv h heq n) := by
  apply (inducing_pullbackTotalSpaceEmbedding ℂ (Line (X := Y) n) (baseMap h heq)).continuous_iff.mpr
  have ht := (FiberBundle.continuous_proj ℂ (ComplexHopfAtlas.AssociatedLine (E := E) n)).prodMk (continuous_totalMap h heq n)
  apply ht.congr
  intro z
  apply Prod.ext
  · rfl
  · exact totalMap_fiber h heq n z.proj z.snd

/-- Continuity of the inverse is proved by evaluation at the genuine local
Hopf section and the actual retained principal-bundle charts. -/
theorem continuous_pullbackInverse (n : ℤ) : Continuous (pullbackEquiv h heq n).symm := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let ℓ := ComplexHopfAtlas.coordinateAt z.proj
  have hz : z.proj ∈ ComplexHopfAtlas.chartDomain ℓ := ComplexHopfAtlas.mem_coordinateAt z.proj
  have hproj := (Pullback.continuous_proj ℂ (Line (X := Y) n) (baseMap h heq)).continuousAt (x := z)
  let p : TotalSpace ℂ ((baseMap h heq) *ᵖ (Line (X := Y) n)) → TotalSpace ℂ (Line (X := Y) n) :=
    Pullback.lift (baseMap h heq)
  let x : TotalSpace ℂ ((baseMap h heq) *ᵖ (Line (X := Y) n)) → Y :=
    fun t => h (ComplexHopfAtlas.localSection ℓ t.proj)
  have hb : ∀ t, projection (x t)=(p t).proj := by
    intro t
    change projection (h (ComplexHopfAtlas.localSection ℓ t.proj))=baseMap h heq t.proj
    rw [← baseMap_projection h heq,ComplexHopfAtlas.projection_localSection]
  have hx : ContinuousAt x z := h.continuous.continuousAt.comp
    ((ComplexHopfAtlas.continuousOn_localSection ℓ).continuousAt ((ComplexHopfAtlas.isOpen_chartDomain ℓ).mem_nhds hz) |>.comp hproj)
  have hp : ContinuousAt p z := (Pullback.continuous_lift ℂ (Line (X := Y) n) (baseMap h heq)).continuousAt
  have hev := AssociatedFiberEvaluation.continuousAt_evaluation n p x hb z hp hx
  apply (ComplexHopfAtlas.associatedLineTrivialization n ℓ).continuousAt_of_comp_left
    (f := (pullbackEquiv h heq n).symm) (x := z) hproj hz
  apply (hproj.prodMk hev).congr_of_eventuallyEq
  have hnear := hproj.preimage_mem_nhds ((ComplexHopfAtlas.isOpen_chartDomain ℓ).mem_nhds hz)
  filter_upwards [hnear] with t ht
  apply Prod.ext
  · rfl
  · change (linePullback h heq n t.proj t.snd) ((ComplexHopfAtlas.bundleTrivialization ℓ).principalSection t.proj)=_
    rw [ComplexHopfAtlas.principalSection_eq ℓ t.proj ht]
    exact linePullback_apply h heq n t.proj t.snd
      ⟨ComplexHopfAtlas.localSection ℓ t.proj,ComplexHopfAtlas.projection_localSection ℓ t.proj⟩

/-- Genuine topological complex-line identification of the retained pullback
with the actual accepted Hopf associated line, at the same character weight. -/
def pullbackHomeomorph (n : ℤ) : TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := E) n) ≃ₜ
    TotalSpace ℂ ((baseMap h heq) *ᵖ (Line (X := Y) n)) where
  toEquiv := pullbackEquiv h heq n
  continuous_toFun := continuous_pullbackForward h heq n
  continuous_invFun := continuous_pullbackInverse h heq n

end IndexTheory.Index.HopfRestriction
#lint- only unusedArguments simpNF synTaut
