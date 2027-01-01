import Continuation.KirbySiebenmannProjectiveFrames.Line
import Continuation.KirbySiebenmannRealProjectiveBundle.Bundle

/-! Lift a continuous choice of real lines locally in the given vector-bundle total space. -/
noncomputable section
open Set Topology TopologicalSpace Bundle
open scoped Bundle LinearAlgebra.Projectivization
namespace Smoothability.RealProjectiveBundle
variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, ContinuousConstSMul ℝ (E x)]

/-- A continuous projective section determines around each basepoint an actual nonvanishing
vector section spanning its prescribed lines in the original fibers. -/
theorem exists_local_line_generator (l : ∀ x, ℙ ℝ (E x))
    (hl : Continuous (fun x => TotalSpace.mk' (ℙ ℝ F) x (l x))) (p : B) :
    ∃ (U : Opens B), p ∈ U ∧ ∃ v : ∀ x : U, E x.val,
      Continuous (fun x : U => TotalSpace.mk' F x.val (v x)) ∧
      ∀ x : U, ∃ h : v x ≠ 0, Projectivization.mk ℝ (v x) h = l x.val := by
  let a := trivializationAt F E p
  let b := trivializationAt (ℙ ℝ F) (fun x => ℙ ℝ (E x)) p
  let U : Opens B := ⟨a.baseSet, a.open_baseSet⟩
  let z (x : U) : TotalSpace (ℙ ℝ F) (fun y => ℙ ℝ (E y)) := ⟨x.val, l x.val⟩
  have hz : Continuous z := hl.comp continuous_subtype_val
  let k (x : U) := (b (z x)).2
  have hk : Continuous k := continuous_snd.comp
    (b.continuousOn.comp_continuous hz (fun x => b.mem_source.mpr x.property))
  let u : U := ⟨p, mem_baseSet_trivializationAt F E p⟩
  obtain ⟨W, hu, s, hs⟩ := Projectivization.exists_real_local_representative (k u)
  let D : Opens U := ⟨k ⁻¹' W, W.isOpen.preimage hk⟩
  let V : Opens B := ⟨Subtype.val '' (D : Set U),
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ D.isOpen⟩
  have hV (x : V) : x.val ∈ U := by obtain ⟨y, _, hy⟩ := x.property; exact hy ▸ y.property
  let t (x : V) : U := ⟨x.val, hV x⟩
  have ht : Continuous t := continuous_subtype_val.subtype_mk _
  have hW (x : V) : k (t x) ∈ W := by
    obtain ⟨y, hy, he⟩ := x.property
    have h : y = t x := Subtype.ext he
    exact h ▸ hy
  let w (x : V) : W := ⟨k (t x), hW x⟩
  have hw : Continuous w := (hk.comp ht).subtype_mk _
  let v (x : V) := (a.continuousLinearEquivAt ℝ x.val (hV x)).symm (s (w x)).val
  have hne (x : V) : v x ≠ 0 :=
    (a.continuousLinearEquivAt ℝ x.val (hV x)).symm.map_ne_zero_iff.mpr (s (w x)).property
  refine ⟨V, ⟨u, hu, rfl⟩, v, ?_, fun x => ⟨hne x, ?_⟩⟩
  · have hc := a.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk (continuous_subtype_val.comp (s.continuous.comp hw)))
      (fun x : V => a.mk_mem_target.mpr (hV x))
    exact hc.congr (fun x => a.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ (hV x) _)
  · let e := chartLinearEquiv F E p x.val
    apply (Projectivization.realCongr e.toLinearEquiv).injective
    have h := hs (w x)
    change Projectivization.mk ℝ (e (v x)) _ = k (t x)
    have he : e (v x) = (s (w x)).val := by
      change chartLinearEquiv F E p x.val (v x) = _
      rw [chartLinearEquiv_of_mem F E p x.val (hV x)]
      exact (a.continuousLinearEquivAt ℝ x.val (hV x)).apply_symm_apply _
    have hh : Projectivization.mk ℝ (s (w x)).val (s (w x)).property = k (t x) := h
    have hh' : ∀ (y z : F) (hy : y ≠ 0) (hz : z ≠ 0), y = z →
        Projectivization.mk ℝ y hy = Projectivization.mk ℝ z hz :=
      fun _ _ _ _ h => by cases h; rfl
    exact (hh' _ _ _ _ he).trans hh

end Smoothability.RealProjectiveBundle
