import IndexTheory.SpinCIndex.Applications.RealKernelShortExact

/-! # Actual kernels of binary cochain sums

The binary kernel identification and both inclusion equations follow from
the genuine universal property. Adapted in a disjoint module from the retained
Pro category argument; no owner files or resource settings are changed.
-/
noncomputable section
namespace IndexTheory.SpinCIndex.RealKernelBiproduct
open CategoryTheory CategoryTheory.Limits
variable {C : Type*} [Category* C] [Abelian C] {X Y X' Y' : C}

/-- The actual sum of the two kernel inclusions kills the actual sum map. -/
theorem inclusion_comp (f : X ⟶ X') (g : Y ⟶ Y') :
    biprod.map (kernel.ι f) (kernel.ι g) ≫ biprod.map f g = 0 := by
  apply biprod.hom_ext
  · simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc,kernel.condition,comp_zero,zero_comp]
  · simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc,kernel.condition,comp_zero,zero_comp]

/-- The binary sum of the genuine kernel inclusions satisfies the universal
kernel property for the genuine binary sum map. -/
def isLimit (f : X ⟶ X') (g : Y ⟶ Y') :
    IsLimit (KernelFork.ofι (biprod.map (kernel.ι f) (kernel.ι g)) (inclusion_comp f g)) := by
  apply KernelFork.IsLimit.ofι'
  intro W k hk
  have hf : (k ≫ biprod.fst) ≫ f=0 := by
    simpa only [Category.assoc,biprod.map_fst,zero_comp] using
      congrArg (fun h => h ≫ (biprod.fst : X' ⊞ Y' ⟶ X')) hk
  have hg : (k ≫ biprod.snd) ≫ g=0 := by
    simpa only [Category.assoc,biprod.map_snd,zero_comp] using
      congrArg (fun h => h ≫ (biprod.snd : X' ⊞ Y' ⟶ Y')) hk
  refine ⟨biprod.lift (kernel.lift f (k ≫ biprod.fst) hf)
    (kernel.lift g (k ≫ biprod.snd) hg),?_⟩
  apply biprod.hom_ext
  · simp only [Category.assoc,biprod.map_fst,biprod.lift_fst_assoc,kernel.lift_ι]
  · simp only [Category.assoc,biprod.map_snd,biprod.lift_snd_assoc,kernel.lift_ι]

/-- The kernel of the binary sum map is canonically the binary sum of the
kernels, retaining the actual inclusions. -/
def iso (f : X ⟶ X') (g : Y ⟶ Y') : kernel (biprod.map f g) ≅ kernel f ⊞ kernel g :=
  (kernelIsKernel (biprod.map f g)).conePointUniqueUpToIso (isLimit f g)

/-- The canonical binary-kernel identification retains its actual inclusion. -/
theorem hom_inclusion (f : X ⟶ X') (g : Y ⟶ Y') :
    (iso f g).hom ≫ biprod.map (kernel.ι f) (kernel.ι g) =
      kernel.ι (biprod.map f g) :=
  (kernelIsKernel (biprod.map f g)).conePointUniqueUpToIso_hom_comp
    (isLimit f g) WalkingParallelPair.zero

@[reassoc]
theorem left_inclusion (f : X ⟶ X') (g : Y ⟶ Y') :
    (iso f g).hom ≫ biprod.fst ≫ kernel.ι f = kernel.ι (biprod.map f g) ≫ biprod.fst := by
  have h := congrArg (fun q => q ≫ (biprod.fst : X ⊞ Y ⟶ X)) (hom_inclusion f g)
  simpa only [Category.assoc,biprod.map_fst] using h

@[reassoc]
theorem right_inclusion (f : X ⟶ X') (g : Y ⟶ Y') :
    (iso f g).hom ≫ biprod.snd ≫ kernel.ι g = kernel.ι (biprod.map f g) ≫ biprod.snd := by
  have h := congrArg (fun q => q ≫ (biprod.snd : X ⊞ Y ⟶ Y)) (hom_inclusion f g)
  simpa only [Category.assoc,biprod.map_snd] using h

end IndexTheory.SpinCIndex.RealKernelBiproduct

