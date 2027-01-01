import DifferentialGeometry.Topology.Manifold.InjectiveRegularity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Moving frames and coefficients along a map

A companion to the Foundations of Riemannian Geometry.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342 by Ziyang Qin.

The frame need not arise from a fixed trivialization. We assemble its columns in a
trivialization near a point, then apply Qin's regularity theorem for an injective
family of linear maps. All coefficient functions below are used on the indicated
sets, where the frame is a basis.
-/

noncomputable section
open Bundle Filter Function Module Set
open scoped Topology Bundle Manifold ContDiff

namespace MovingFrames

variable {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Columns

/-- Form a vector with the given coefficients in a finite family of columns. -/
def combine (v : ι → F) : (ι → ℝ) →L[ℝ] F :=
  ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (v i)

theorem combine_apply (v : ι → F) (c : ι → ℝ) :
    combine v c = ∑ i, c i • v i := by
  simp [combine]

variable [FiniteDimensional ℝ F]

/-- In a fixed model fiber the operator depends linearly on the list of columns. -/
def assemble : (ι → F) →L[ℝ] ((ι → ℝ) →L[ℝ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := combine
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro c
        simp only [combine_apply, add_apply, Pi.add_apply, smul_add,
          Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro c
        simp only [combine_apply, smul_apply, Pi.smul_apply, RingHom.id_apply,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }

end Columns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {s : ι → (x : M) → V x} {U : Set M} {n : ℕ∞ω}
  (hs : IsLocalFrameOn I F n s U)

section Basis

omit [VectorBundle ℝ F V]
include hs

theorem reconstruct {x : M} (hx : x ∈ U) (w : V x) :
    w = ∑ i, hs.coeff i x w • s i x := by
  have h := (hs.toBasisAt hx).sum_repr w
  simp only [IsLocalFrameOn.toBasisAt_coe] at h
  simp only [IsLocalFrameOn.coeff, dite_eq_left hx]
  exact h.symm

theorem unique {x : M} (hx : x ∈ U) (w : V x) (a : ι → ℝ)
    (ha : w = ∑ i, a i • s i x) :
    ∀ i, hs.coeff i x w = a i :=
  (Fintype.linearIndependent_iffₛ.mp (hs.linearIndependent hx)) _ _
    ((reconstruct hs hx w).symm.trans ha)

theorem dual [DecidableEq ι] {x : M} (hx : x ∈ U) (i j : ι) :
    hs.coeff i x (s j x) = if i = j then 1 else 0 := by
  apply unique hs hx (s j x) (fun k => if k = j then 1 else 0) _ i
  simp

omit [Fintype ι] in
theorem change {κ : Type*} [Fintype κ] {r : κ → (x : M) → V x}
    (hr : IsLocalFrameOn I F n r U) {x : M} (hx : x ∈ U) (w : V x) (i : ι) :
    hs.coeff i x w = ∑ j, hs.coeff i x (r j x) * hr.coeff j x w := by
  have h := congrArg (hs.coeff i x) (reconstruct hr hx w)
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h

theorem inverse [DecidableEq ι] {κ : Type*} [Fintype κ] {r : κ → (x : M) → V x}
    (hr : IsLocalFrameOn I F n r U) {x : M} (hx : x ∈ U) (i j : ι) :
    ∑ k, hs.coeff i x (r k x) * hr.coeff k x (s j x) = if i = j then 1 else 0 := by
  rw [← change hs hr hx, dual hs hx]

end Basis

section Along

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ G H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {b : P → M} {D : Set P} {p : P}
  (Z : ∀ q, V (b q))

include hs

omit [VectorBundle ℝ F V] [TopologicalSpace P] in
theorem synthesize_at (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [e.IsLinear ℝ] (q : P) (hq : b q ∈ U) (he : b q ∈ e.baseSet) :
    combine (fun i => (e ⟨b q, s i (b q)⟩).2) (fun i => hs.coeff i (b q) (Z q)) =
      (e ⟨b q, Z q⟩).2 := by
  have h := congrArg (e.continuousLinearMapAt ℝ (b q)) (reconstruct hs hq (Z q))
  rw [combine_apply]
  simp only [map_sum, map_smul] at h
  simpa only [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e he] using h.symm

omit [VectorBundle ℝ F V] in
theorem independent_columns (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [e.IsLinear ℝ] {x : M} (hx : x ∈ U) (he : x ∈ e.baseSet) :
    Injective (combine (fun i => (e ⟨x, s i x⟩).2)) := by
  intro a c hac
  have h := congrArg (e.symmL ℝ x) hac
  simp only [combine_apply, map_sum, map_smul,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e he,
    e.symmL_continuousLinearMapAt he] at h
  exact funext (Fintype.linearIndependent_iffₛ.mp (hs.linearIndependent hx) a c h)


variable [FiniteDimensional ℝ F]

theorem along_within (hb : ContMDiffWithinAt J I n b D p) (hd : MapsTo b D U)
    (hp : p ∈ D) :
    ContMDiffWithinAt J (I.prod 𝓘(ℝ, F)) n
      (fun q => TotalSpace.mk' F (E := V) (b q) (Z q)) D p ↔
      ∀ i, ContMDiffWithinAt J 𝓘(ℝ) n (fun q => hs.coeff i (b q) (Z q)) D p := by
  let e := trivializationAt F V (b p)
  let col (q : P) (i : ι) := (e ⟨b q, s i (b q)⟩).2
  let A := fun q => combine (col q)
  let c (q : P) (i : ι) := hs.coeff i (b q) (Z q)
  let z := fun q => (e ⟨b q, Z q⟩).2
  have hep : b p ∈ e.baseSet := mem_baseSet_trivializationAt F V (b p)
  have hcols : ContMDiffWithinAt J 𝓘(ℝ, ι → F) n col D p := by
    apply contMDiffWithinAt_pi_space.mpr
    intro i
    have h := (hs.contMDiffOn i (b p) (hd hp)).comp p hb hd
    exact (contMDiffWithinAt_totalSpace.mp h).2
  have ha : ContMDiffWithinAt J 𝓘(ℝ, (ι → ℝ) →L[ℝ] F) n A D p :=
    (assemble (ι := ι) (F := F)).contMDiff.contMDiffAt.comp_contMDiffWithinAt p hcols
  have hi : Injective (A p) := independent_columns hs e (hd hp) hep
  have hz : (fun q => A q (c q)) =ᶠ[𝓝[D] p] z := by
    filter_upwards [self_mem_nhdsWithin, hb.continuousWithinAt (e.open_baseSet.mem_nhds hep)]
      with q hq he
    exact synthesize_at hs Z e q (hd hq) he
  have hzp : A p (c p) = z p := synthesize_at hs Z e p (hd hp) hep
  rw [contMDiffWithinAt_totalSpace]
  constructor
  · intro h
    have hy : ContMDiffWithinAt J 𝓘(ℝ, F) n (fun q => A q (c q)) D p :=
      h.2.congr_of_eventuallyEq hz hzp
    exact contMDiffWithinAt_pi_space.mp (ha.of_clm_apply_of_injective hy hi)
  · intro h
    have hc : ContMDiffWithinAt J 𝓘(ℝ, ι → ℝ) n c D p := contMDiffWithinAt_pi_space.mpr h
    exact ⟨hb, (ha.clm_apply hc).congr_of_eventuallyEq hz.symm hzp.symm⟩

theorem along_on (hb : ContMDiffOn J I n b D) (hd : MapsTo b D U) :
    ContMDiffOn J (I.prod 𝓘(ℝ, F)) n
      (fun q => TotalSpace.mk' F (E := V) (b q) (Z q)) D ↔
      ∀ i, ContMDiffOn J 𝓘(ℝ) n (fun q => hs.coeff i (b q) (Z q)) D :=
  ⟨fun h i p hp => (along_within hs Z (hb p hp) hd hp).mp (h p hp) i,
   fun h p hp => (along_within hs Z (hb p hp) hd hp).mpr (fun i => h i p hp)⟩

theorem frame_independent {κ : Type*} [Fintype κ] {r : κ → (x : M) → V x}
    {U' : Set M} (hr : IsLocalFrameOn I F n r U')
    (hb : ContMDiffOn J I n b D) (hd : MapsTo b D U) (hd' : MapsTo b D U') :
    (∀ i, ContMDiffOn J 𝓘(ℝ) n (fun q => hs.coeff i (b q) (Z q)) D) ↔
      ∀ j, ContMDiffOn J 𝓘(ℝ) n (fun q => hr.coeff j (b q) (Z q)) D :=
  (along_on hs Z hb hd).symm.trans (along_on hr Z hb hd')

theorem restrict_field (X : ∀ x, V x) (hb : ContMDiffOn J I n b D) (hd : MapsTo b D U)
    (hx : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (fun x => TotalSpace.mk' F x (X x)) U) :
    ∀ i, ContMDiffOn J 𝓘(ℝ) n (fun q => hs.coeff i (b q) (X (b q))) D :=
  (along_on hs (fun q => X (b q)) hb hd).mp (hx.comp hb hd)

end Along

section Fields

variable [FiniteDimensional ℝ F]

theorem field_test (X : (x : M) → V x) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (fun x => TotalSpace.mk' F x (X x)) U ↔
      ∀ i, ContMDiffOn I 𝓘(ℝ) n (fun x => hs.coeff i x (X x)) U :=
  along_on hs (b := id) X contMDiffOn_id (mapsTo_id U)

theorem transition {κ : Type*} {r : κ → (x : M) → V x}
    (hr : IsLocalFrameOn I F n r U) (i : ι) (j : κ) :
    ContMDiffOn I 𝓘(ℝ) n (fun x => hs.coeff i x (r j x)) U :=
  (field_test hs (r j)).mp (hr.contMDiffOn j) i

end Fields

end MovingFrames
