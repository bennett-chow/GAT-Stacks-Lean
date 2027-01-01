import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Complex.Basic

/-!
# Complex sections over a real smooth base

The existing real-base smooth-section carrier has the pointwise complex module
structure when the very same vector-bundle atlas is complex linear. This bridge
retains its actual fibers, topology, atlas and real smoothness predicate. It does
not construct a Sobolev completion or assert density or Fredholmness.

The local smoothness proof adapts `ContMDiffWithinAt.const_smul_section` from
mathlib's `Geometry/Manifold/VectorBundle/ContMDiffSection.lean` (Apache-2.0,
Heather Macbeth, Floris van Doorn, Michael Rothgang).
-/

noncomputable section
namespace IndexTheory.Index.ComplexSmoothSections
open Bundle Filter Function
open scoped Bundle Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [VectorBundle ℂ F V]

/-- A constant complex scalar preserves the actual real-base smoothness of a
section because the same local trivialization is complex linear. -/
theorem contMDiffWithinAt_complex_smul {s : ∀ x, V x} {u : Set M} {x₀ : M}
    (hs : ContMDiffWithinAt I (I.prod 𝓘(ℝ, F)) n (fun x => TotalSpace.mk' F x (s x)) u x₀)
    (z : ℂ) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F x (z • s x)) u x₀ := by
  rw [contMDiffWithinAt_section] at hs ⊢
  set e := trivializationAt F V x₀
  let L : F →L[ℝ] F := (z • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have hL : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) n L := L.contDiff.contMDiff
  refine ((hL _).comp_contMDiffWithinAt x₀ hs).congr_of_eventuallyEq ?_ ?_
  · apply eventually_of_mem (U := e.baseSet)
    · exact mem_nhdsWithin_of_mem_nhds
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))
    · intro x hx
      exact (e.linear ℂ hx).map_smul z (s x)
  · exact (e.linear ℂ (FiberBundle.mem_baseSet_trivializationAt' x₀)).map_smul z (s x₀)

/-- Constant complex multiplication preserves a globally smooth section. -/
theorem contMDiff_complex_smul {s : ∀ x, V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) n (fun x => TotalSpace.mk' F x (s x)))
    (z : ℂ) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n (fun x => TotalSpace.mk' F x (z • s x)) := by
  intro x
  rw [← contMDiffWithinAt_univ]
  exact contMDiffWithinAt_complex_smul (by simpa only [contMDiffWithinAt_univ] using hs x) z

/-- Pointwise complex scalar multiplication on the existing real-base carrier. -/
scoped instance complexSMul : SMul ℂ (ContMDiffSection I F n V) :=
  ⟨fun z s => ⟨fun x => z • s x, contMDiff_complex_smul s.contMDiff z⟩⟩

open scoped IndexTheory.Index.ComplexSmoothSections

@[simp] theorem complex_smul_apply (z : ℂ) (s : ContMDiffSection I F n V) (x : M) :
    (z • s) x = z • s x := rfl

variable [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [VectorBundle ℝ F V]

/-- The complex module structure uses the same addition and actual section
carrier as mathlib's real module. -/
scoped instance complexModule : Module ℂ (ContMDiffSection I F n V) :=
  ContMDiffSection.coe_injective.module ℂ (ContMDiffSection.coeAddHom I F n V)
    (fun _ _ => rfl)

/-- The complex and existing real actions agree by restriction of scalars. -/
scoped instance realComplexScalarTower : IsScalarTower ℝ ℂ (ContMDiffSection I F n V) where
  smul_assoc a z s := by
    apply ContMDiffSection.ext
    intro x
    exact smul_assoc a z (s x)

/-- Evaluation of the actual section is complex linear. -/
def evaluation (x : M) : ContMDiffSection I F n V →ₗ[ℂ] V x where
  toFun := fun s => s x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

end IndexTheory.Index.ComplexSmoothSections

end
