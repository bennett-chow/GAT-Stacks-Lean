import Continuation.KirbySiebenmannProjectiveFrames.Bundle
import Continuation.KirbySiebenmannVectorPullback.Pullback

/-! The genuine projective bundle of the pullback has the expected continuous sections. -/
noncomputable section
open CategoryTheory Bundle Topology Set Filter
open scoped Bundle LinearAlgebra.Projectivization
namespace Smoothability.RealProjectiveBundle
variable {A B F : Type} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type) [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (g : C(A, B))

local instance projectivePullbackGroup (x : A) : AddCommGroup (((g : A → B) *ᵖ E) x) :=
  inferInstanceAs (AddCommGroup (E (g x)))

local instance pullbackContinuousConstSMul (x : A) : ContinuousConstSMul ℝ (((g : A → B) *ᵖ E) x) :=
  inferInstanceAs (ContinuousConstSMul ℝ (E (g x)))

/-- In a preferred vector chart over p the projective coordinates of a pulled-back
line and the original line agree on the actual overlap of definition. -/
private theorem projective_pullback_chart (p x : A)
    (hx : g x ∈ (trivializationAt F E (g p)).baseSet)
    (l : ℙ ℝ (E (g x))) :
    (trivializationAt (ℙ ℝ F) (fun y => ℙ ℝ (((g : A → B) *ᵖ E) y)) p ⟨x, l⟩).2 =
      (trivializationAt (ℙ ℝ F) (fun y => ℙ ℝ (E y)) (g p) ⟨g x, l⟩).2 := by
  induction l using Projectivization.ind with
  | h v hv =>
    let D := (g : A → B) *ᵖ E
    let a := trivializationAt F E (g p)
    change (chart F D p ⟨x, Projectivization.mk ℝ v hv⟩).2 =
      (chart F E (g p) ⟨g x, Projectivization.mk ℝ v hv⟩).2
    have hx' : x ∈ (trivializationAt F D p).baseSet := hx
    rw [chart_apply_mk F D p x hx' v hv, chart_apply_mk F E (g p) (g x) hx v hv]
    rfl

/-- Local projective coordinates show that a section in the projectivized pullback bundle
is continuous exactly when its map into the original projective total space is continuous. -/
theorem continuous_projective_pullback_section_iff (l : ∀ x : A, ℙ ℝ (E (g x))) :
    Continuous (fun x => (⟨x, l x⟩ : TotalSpace (ℙ ℝ F)
      (fun y => ℙ ℝ (((g : A → B) *ᵖ E) y)))) ↔
      Continuous (fun x => (⟨g x, l x⟩ : TotalSpace (ℙ ℝ F) (fun b => ℙ ℝ (E b)))) := by
  rw [continuous_iff_continuousAt, continuous_iff_continuousAt]
  apply forall_congr'
  intro p
  let D := (g : A → B) *ᵖ E
  let h (x : A) : ℙ ℝ (D x) := l x
  refine (FiberBundle.continuousAt_section (ℙ ℝ F) (s := h) p).trans ?_
  refine Iff.trans ?_ (FiberBundle.continuousAt_totalSpace (ℙ ℝ F)
    (E := fun b => ℙ ℝ (E b)) (fun x : A => ⟨g x, l x⟩) (x₀ := p)).symm
  refine Iff.trans ?_ (and_iff_right g.continuous.continuousAt).symm
  apply continuousAt_congr
  filter_upwards [g.continuous.continuousAt
    ((trivializationAt F E (g p)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (g p)))]
    with x hx
  exact projective_pullback_chart E g p x hx (l x)

end Smoothability.RealProjectiveBundle
