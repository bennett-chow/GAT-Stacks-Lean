/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-! # KernelBiproduct
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.KernelBiproduct
open CategoryTheory CategoryTheory.Limits
variable {C : Type*} [Category* C] [Abelian C] {X Y X' Y' : C}

/-- The actual sum of the two kernel inclusions kills the actual sum map. -/
theorem inclusion_comp (f : X ⟶ X') (g : Y ⟶ Y') :
    biprod.map (kernel.ι f) (kernel.ι g) ≫ biprod.map f g = 0 := by
  apply biprod.hom_ext
  · simp only
    [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, kernel.condition, comp_zero, zero_comp]
  · simp only
    [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, kernel.condition, comp_zero, zero_comp]

/-- The binary sum of the genuine kernel inclusions satisfies the universal
kernel property for the genuine binary sum map. -/
def isLimit (f : X ⟶ X') (g : Y ⟶ Y') :
    IsLimit (KernelFork.ofι (biprod.map (kernel.ι f) (kernel.ι g)) (inclusion_comp f g)) := by
  apply KernelFork.IsLimit.ofι'
  intro W k hk
  have hf : (k ≫ biprod.fst) ≫ f = 0 := by
    simpa only [Category.assoc, biprod.map_fst, zero_comp] using
      congrArg (fun h => h ≫ (biprod.fst : X' ⊞ Y' ⟶ X')) hk
  have hg : (k ≫ biprod.snd) ≫ g = 0 := by
    simpa only [Category.assoc, biprod.map_snd, zero_comp] using
      congrArg (fun h => h ≫ (biprod.snd : X' ⊞ Y' ⟶ Y')) hk
  refine ⟨biprod.lift (kernel.lift f (k ≫ biprod.fst) hf)
    (kernel.lift g (k ≫ biprod.snd) hg), ?_⟩
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, kernel.lift_ι]
  · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, kernel.lift_ι]

/-- The kernel of the binary sum map is canonically the binary sum of the
kernels, retaining the actual inclusions. -/
def iso (f : X ⟶ X') (g : Y ⟶ Y') : kernel (biprod.map f g) ≅ kernel f ⊞ kernel g :=
  (kernelIsKernel (biprod.map f g)).conePointUniqueUpToIso (isLimit f g)

end IndexTheory.Index.KernelBiproduct
