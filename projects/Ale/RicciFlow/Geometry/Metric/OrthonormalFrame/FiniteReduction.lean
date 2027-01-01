/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.Atlas
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocalAtTarget

/-! # Reduction of a coframe atlas to a subgroup

The actual transition functions construct a standard `FiberBundleCore` with
fiber the subgroup. Its fibers map injectively to the existing coframe fibers,
and finite subgroups give a covering projection.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace FiberBundle.SmoothCoframeAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι) (K : Subgroup (F ≃ₗᵢ[ℝ] F))
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

private def transition (i j : ι) (x : M) : K := by
  classical
  exact if hx : x ∈ A.domain i ∩ A.domain j then
    ⟨(A.coframe j x).symm.trans (A.coframe i x), hK j i x hx.2 hx.1⟩
  else 1

omit [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem transition_coe (i j : ι) {x : M} (hi : x ∈ A.domain i)
    (hj : x ∈ A.domain j) :
    (A.transition K hK i j x : F ≃ₗᵢ[ℝ] F) =
      (A.coframe j x).symm.trans (A.coframe i x) := by
  simp only [transition, dite_eq_left (show x ∈ A.domain i ∩ A.domain j from ⟨hi, hj⟩)]

private theorem continuousOn_transition (i j : ι) :
    ContinuousOn (A.transition K hK i j) (A.domain i ∩ A.domain j) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have hc := (LinearIsometryEquiv.contMDiffOn_coframe_transition
    (A.smooth j) (A.smooth i)).continuousOn
  exact (hc.mono (by intro x hx; exact ⟨hx.2, hx.1⟩)).congr
    (fun x hx => A.transition_coe K hK i j hx.1 hx.2)

/-- The subgroup bundle obtained from the atlas transition cocycle. Its
coordinate changes multiply on the right, preserving the left principal action. -/
def reductionCore : FiberBundleCore ι M K where
  baseSet := A.domain
  isOpen_baseSet := A.isOpen_domain
  indexAt x := (A.exists_mem x).choose
  mem_baseSet_at x := (A.exists_mem x).choose_spec
  coordChange i j x g := g * A.transition K hK i j x
  coordChange_self i x hx g := by
    suffices A.transition K hK i i x = 1 by rw [this, mul_one]
    apply Subtype.ext
    rw [A.transition_coe K hK i i hx hx]
    ext v
    exact LinearIsometryEquiv.apply_symm_apply _ _
  coordChange_comp i j k x hx g := by
    rw [mul_assoc]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, A.transition_coe K hK i j hx.1.1 hx.1.2,
      A.transition_coe K hK j k hx.1.2 hx.2, A.transition_coe K hK i k hx.1.1 hx.2]
    ext v
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  continuousOn_coordChange i j :=
    continuousOn_snd.mul ((A.continuousOn_transition K hK i j).comp continuousOn_fst
      (fun _ hx => hx.1))

/-- The fiber torsor is the subgroup's left multiplication, transported through
the standard core's fiber type alias. -/
@[instance_reducible]
def reductionFiberTorsor (x : M) : Torsor K ((A.reductionCore K hK).Fiber x) :=
  inferInstanceAs (Torsor K K)

/-- The reduced bundle is principal for the subgroup's actual left action. -/
theorem reductionCore_isPrincipalBundle :
    letI : ∀ x, Torsor K ((A.reductionCore K hK).Fiber x) := A.reductionFiberTorsor K hK
    IsPrincipalBundle (A.reductionCore K hK).Fiber := by
  let : ∀ x, Torsor K ((A.reductionCore K hK).Fiber x) := A.reductionFiberTorsor K hK
  constructor
  intro e he x hx g p
  obtain ⟨i, rfl⟩ := he.out
  change (g * (show K from p)) * A.transition K hK _ i x =
    g * ((show K from p) * A.transition K hK _ i x)
  exact mul_assoc _ _ _

/-- A finite subgroup gives an actual covering map onto the base. -/
theorem reductionCore_isCoveringMap [Finite K] :
    IsCoveringMap (A.reductionCore K hK).proj := FiberBundle.isCoveringMap

/-- Every actual projection fiber has the cardinality of the subgroup. -/
theorem card_reductionCore_fiber (x : M) :
    Nat.card ((A.reductionCore K hK).proj ⁻¹' {x}) = Nat.card K :=
  Nat.card_congr (((A.reductionCore K hK).localTrivAt x).preimageSingletonHomeomorph
    ((A.reductionCore K hK).mem_localTrivAt_baseSet x)).toEquiv

/-- The reduced fiber's actual orthonormal coframe in the original vector bundle. -/
def reductionCoframe (x : M) (g : (A.reductionCore K hK).Fiber x) : V x ≃ₗᵢ[ℝ] F :=
  (A.coframe ((A.reductionCore K hK).indexAt x) x).trans
    ((show K from g) : F ≃ₗᵢ[ℝ] F)

/-- The inclusion intertwines the principal action with the original coframe action. -/
theorem reductionCoframe_smul (x : M) (g : K) (p : (A.reductionCore K hK).Fiber x) :
    letI := A.reductionFiberTorsor K hK x
    A.reductionCoframe K hK x (g • p) =
      (A.reductionCoframe K hK x p).trans (g : F ≃ₗᵢ[ℝ] F) := by
  let := A.reductionFiberTorsor K hK x
  ext v
  rfl

/-- Different elements of a reduced fiber give different original coframes. -/
theorem reductionCoframe_injective (x : M) :
    Function.Injective (A.reductionCoframe K hK x) := by
  intro g h heq
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro v
  have h := congrArg (fun q : V x ≃ₗᵢ[ℝ] F =>
    q ((A.coframe ((A.reductionCore K hK).indexAt x) x).symm v)) heq
  simpa only [reductionCoframe, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply] using h

/-- In each local trivialization the inclusion is the original coframe times
the subgroup coordinate. This identifies the glued bundle with the intended orbits. -/
theorem reductionCoframe_eq_local (i : ι) {x : M} (hx : x ∈ A.domain i)
    (g : (A.reductionCore K hK).Fiber x) :
    A.reductionCoframe K hK x g = (A.coframe i x).trans
      (((A.reductionCore K hK).localTriv i ⟨x, g⟩).2 : F ≃ₗᵢ[ℝ] F) := by
  change (A.coframe ((A.reductionCore K hK).indexAt x) x).trans
      ((show K from g) : F ≃ₗᵢ[ℝ] F) =
    (A.coframe i x).trans
      (((show K from g) * A.transition K hK ((A.reductionCore K hK).indexAt x) i x : K) :
        F ≃ₗᵢ[ℝ] F)
  rw [Subgroup.coe_mul, A.transition_coe K hK _ i
    ((A.reductionCore K hK).mem_baseSet_at x) hx]
  ext v
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The actual bundle map from the subgroup reduction to the original coframe bundle. -/
def reductionMap (p : (A.reductionCore K hK).TotalSpace) :
    TotalSpace (F ≃ₗᵢ[ℝ] F) (fun x => V x ≃ₗᵢ[ℝ] F) :=
  ⟨p.1, A.reductionCoframe K hK p.1 p.2⟩

/-- The reduction map is injective on the entire total space. -/
theorem reductionMap_injective : Function.Injective (A.reductionMap K hK) := by
  rintro ⟨x, g⟩ ⟨y, h⟩ heq
  have hxy := congrArg TotalSpace.proj heq
  change x = y at hxy
  subst y
  have hgh := TotalSpace.mk_inj.mp heq
  exact congrArg (TotalSpace.mk x) (A.reductionCoframe_injective K hK x hgh)

/-- Inverse bundle charts realize the intended subgroup orbit exactly. -/
theorem reductionMap_localTriv_symm (i : ι) (z : M × K) (hz : z.1 ∈ A.domain i) :
    A.reductionMap K hK (((A.reductionCore K hK).localTriv i).toPartialEquiv.symm z) =
      ⟨z.1, (A.coframe i z.1).trans (z.2 : F ≃ₗᵢ[ℝ] F)⟩ := by
  apply TotalSpace.mk_inj.mpr
  change (A.coframe ((A.reductionCore K hK).indexAt z.1) z.1).trans
    ((z.2 * A.transition K hK i ((A.reductionCore K hK).indexAt z.1) z.1 : K) :
      F ≃ₗᵢ[ℝ] F) = _
  rw [Subgroup.coe_mul, A.transition_coe K hK i _ hz
    ((A.reductionCore K hK).mem_baseSet_at z.1)]
  ext v
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Each reduced fiber is precisely the subgroup orbit of any local coframe. -/
theorem range_reductionCoframe (i : ι) {x : M} (hx : x ∈ A.domain i) :
    Set.range (A.reductionCoframe K hK x) =
      Set.range (fun g : K => (A.coframe i x).trans (g : F ≃ₗᵢ[ℝ] F)) := by
  ext q
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨((A.reductionCore K hK).localTriv i ⟨x, g⟩).2,
      (A.reductionCoframe_eq_local K hK i hx g).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(g * A.transition K hK i ((A.reductionCore K hK).indexAt x) x : K), ?_⟩
    exact (TotalSpace.mk_inj (F := F ≃ₗᵢ[ℝ] F)
      (E := fun y => V y ≃ₗᵢ[ℝ] F)).mp
        (A.reductionMap_localTriv_symm K hK i (x, g) hx)

/-- The subgroup bundle maps continuously into the existing orthonormal-frame
bundle, with its pinned topology. -/
theorem continuous_reductionMap :
    letI : IsContinuousRiemannianBundle F V :=
      IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
    letI := (orthonormalFramePrebundle (F := F) V).totalSpaceTopology
    Continuous (A.reductionMap K hK) := by
  let : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  let a := orthonormalFramePrebundle (F := F) V
  let := a.totalSpaceTopology
  let : ∀ x, Nonempty (V x ≃ₗᵢ[ℝ] F) := fun x => ⟨linearIsometryEquivAt (F := F) V x⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  let i := (A.reductionCore K hK).indexAt p.1
  have hi : p.1 ∈ A.domain i := (A.reductionCore K hK).mem_baseSet_at p.1
  let e := (A.reductionCore K hK).localTriv i
  let eF := a.trivializationOfMemPretrivializationAtlas
    ⟨A.domain i, A.isOpen_domain i, A.coframe i,
      (fun v => (A.smooth i v).continuousOn), rfl⟩
  apply e.continuousAt_of_comp_right hi
  have hep : (e p).1 ∈ A.domain i := hi
  have hc : ContinuousAt
      (fun z : M × K => eF.toPartialEquiv.symm (z.1, (z.2 : F ≃ₗᵢ[ℝ] F))) (e p) :=
    (eF.toOpenPartialHomeomorph.symm.continuousAt ⟨hep, mem_univ _⟩).comp
        (continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))
  apply hc.congr_of_eventuallyEq
  filter_upwards [((A.isOpen_domain i).preimage continuous_fst).mem_nhds hep] with z hz
  exact A.reductionMap_localTriv_symm K hK i z hz

/-- The reduction is an embedded principal subgroup bundle inside the original
coframe bundle. The topology is the subspace topology, not merely a continuous
injection with an unrelated source topology. -/
theorem isEmbedding_reductionMap :
    letI : IsContinuousRiemannianBundle F V :=
      IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
    letI := (orthonormalFramePrebundle (F := F) V).totalSpaceTopology
    Topology.IsEmbedding (A.reductionMap K hK) := by
  let : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  let a := orthonormalFramePrebundle (F := F) V
  let := a.totalSpaceTopology
  let := a.toFiberBundle
  let : ∀ x, Nonempty (V x ≃ₗᵢ[ℝ] F) := fun x => ⟨linearIsometryEquivAt (F := F) V x⟩
  let U : ι → TopologicalSpace.Opens
      (TotalSpace (F ≃ₗᵢ[ℝ] F) (fun x => V x ≃ₗᵢ[ℝ] F)) :=
    fun i => ⟨TotalSpace.proj ⁻¹' A.domain i,
      (A.isOpen_domain i).preimage (FiberBundle.continuous_proj _ _)⟩
  let localMap (i : ι) (z : (A.domain i) × K) : (A.reductionCore K hK).TotalSpace :=
    ((A.reductionCore K hK).localTriv i).toPartialEquiv.symm (z.1, z.2)
  have hlocal (i : ι) : Continuous (localMap i) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : ((z.1, z.2) : M × K) ∈ ((A.reductionCore K hK).localTriv i).target :=
      ⟨z.1.property, mem_univ _⟩
    have hc : ContinuousAt (fun w : (A.domain i) × K => ((w.1 : M), w.2)) z :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk continuousAt_snd
    exact (((A.reductionCore K hK).localTriv i).toOpenPartialHomeomorph.symm.continuousAt hz).comp
      (f := fun w : (A.domain i) × K => ((w.1 : M), w.2)) hc
  apply isEmbedding_of_iSup_eq_top_of_preimage_subset_range
    (A.reductionMap K hK) (A.continuous_reductionMap K hK) U ?_
    (fun i => (A.domain i) × K) localMap hlocal ?_ ?_
  · intro p _
    obtain ⟨i, hi⟩ := A.exists_mem p.1
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i p hp
    refine ⟨(⟨p.1, hp⟩, ((A.reductionCore K hK).localTriv i p).2), ?_⟩
    exact ((A.reductionCore K hK).localTriv i).left_inv hp
  · intro i
    let eF := a.trivializationOfMemPretrivializationAtlas
      ⟨A.domain i, A.isOpen_domain i, A.coframe i,
        (fun v => (A.smooth i v).continuousOn), rfl⟩
    let j : (A.domain i) × K → eF.target := fun z =>
      ⟨(z.1, (z.2 : F ≃ₗᵢ[ℝ] F)), ⟨z.1.property, mem_univ _⟩⟩
    have hj : Topology.IsEmbedding j := by
      apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      exact Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
    have hcomp := eF.toOpenPartialHomeomorph.symm.isEmbedding_restrict.comp hj
    have heq : (A.reductionMap K hK ∘ localMap i) =
        (eF.target.domRestrict eF.toPartialEquiv.symm) ∘ j := by
      funext z
      exact A.reductionMap_localTriv_symm K hK i (z.1, z.2) z.1.property
    rw [heq]
    exact hcomp

end FiberBundle.SmoothCoframeAtlas
