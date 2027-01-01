import IndexTheory.Index.LocalUniformStabilization
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CompactVaryingKernelStabilization
open Set Topology
open scoped ContDiff

section Transport
variable {E₀ E₁ Z : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Transport a genuine augmented right inverse through the actual source
frame, acting identically on its original-target stabilizer coordinate. -/
def transportRightInverse (e : E₀ ≃L[ℝ] E₁) (W : Submodule ℝ Z)
    (R : Z →L[ℝ] E₀ × W) : Z →L[ℝ] E₁ × W :=
  (e.prodCongr (ContinuousLinearEquiv.refl ℝ W)).toContinuousLinearMap.comp R

theorem comp_transportRightInverse (A₀ : E₀ →L[ℝ] Z) (A₁ : E₁ →L[ℝ] Z)
    (e : E₀ ≃L[ℝ] E₁) (h : A₁.comp e.toContinuousLinearMap = A₀)
    (W : Submodule ℝ Z) (R : Z →L[ℝ] E₀ × W)
    (hR : (CompactFredholmStabilization.augmented W A₀).comp R = ContinuousLinearMap.id ℝ Z) :
    (CompactFredholmStabilization.augmented W A₁).comp (transportRightInverse e W R) =
      ContinuousLinearMap.id ℝ Z := by
  have he : (A₁.coprod W.subtypeL).comp
      (e.prodCongr (ContinuousLinearEquiv.refl ℝ W)).toContinuousLinearMap =
        A₀.coprod W.subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    change A₁ (e v.1) + (v.2 : Z) = A₀ v.1 + (v.2 : Z)
    exact congrArg (fun z => z + (v.2 : Z)) (congrArg (fun A : E₀ →L[ℝ] Z => A v.1) h)
  unfold transportRightInverse
  change (A₁.coprod W.subtypeL).comp
    ((e.prodCongr (ContinuousLinearEquiv.refl ℝ W)).toContinuousLinearMap.comp R) = _
  rw [← ContinuousLinearMap.comp_assoc,he]
  exact hR
end Transport

/-- Compactness plus explicit monotonicity under original-target inclusion
turns local finite stabilizers into one genuine finite target subspace. -/
theorem exists_common_of_local {B Z : Type*} [TopologicalSpace B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set B) (hK : IsCompact K) (P : B → Submodule ℝ Z → Prop)
    (hmono : ∀ x V W, V ≤ W → P x V → P x W)
    (hloc : ∀ x ∈ K, ∃ O : Set B, IsOpen O ∧ x ∈ O ∧
      ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧ ∀ y ∈ O, P y W) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧ ∀ x ∈ K, P x W := by
  classical
  choose O hO hx W hW hp using fun x : K => hloc x.val x.property
  have hc : K ⊆ ⋃ x : K, O x := by
    intro x hxK
    exact mem_iUnion.mpr ⟨⟨x,hxK⟩,hx ⟨x,hxK⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O hO hc
  let V : Submodule ℝ Z := s.sup W
  let : ∀ x : K, FiniteDimensional ℝ (W x) := hW
  refine ⟨V,inferInstance,?_⟩
  intro x hxK
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hxK)
  obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
  exact hmono x (W y) V (Finset.le_sup (f := W) hys) (hp y x hxy)

section Curvature
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)] [CompleteSpace Z]

/-- One finite REAL subspace of the original curvature target works on the
entire compact original point set times the full closed homotopy interval.
The source at x is its literal varying tangent kernel ker(dG_x), not a
single artificial global model. Bounded right inverses are produced. -/
theorem exists_common_curvature_stabilizer
    (G : P × E → F) (f1 f2 : P × E → Z)
    (hG : ContDiff ℝ ∞ G) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (K : Set (P × E)) (hK : IsCompact K)
    (hb : ∀ x ∈ K, (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).IsFredholm)
    (hc : ∀ x ∈ K, IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x))
    (hsplit : ∀ x ∈ K, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∀ x ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
          (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f1 f2 x t)).comp R =
              ContinuousLinearMap.id ℝ Z := by
  let S : (P × E) → Submodule ℝ Z → Prop := fun x W =>
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f1 f2 x t)).comp R = ContinuousLinearMap.id ℝ Z
  apply exists_common_of_local K hK S
  · intro x V W hVW hv t ht
    obtain ⟨R,hR⟩ := hv t ht
    exact ⟨CompactFredholmStabilization.enlargeRightInverse hVW R,
      CompactFredholmStabilization.comp_enlargeRightInverse hVW _ R hR⟩
  · intro x₀ hx₀
    obtain ⟨R₀,hR₀⟩ := hsplit x₀ hx₀
    obtain ⟨W,hW,U,hU,hxU,hu⟩ := LocalUniformStabilization.curvature_neighborhood
      G x₀ R₀ hR₀ hG f1 f2 h1 h2 (hb x₀ hx₀) (hc x₀ hx₀)
    refine ⟨Subtype.val '' U,
      (MovingCurvatureHomotopy.isOpen_domain G x₀ R₀ hR₀ hG).isOpenMap_subtype_val U hU,
      ⟨⟨x₀,MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩,hxU,rfl⟩,W,hW,?_⟩
    rintro x ⟨y,hy,rfl⟩ t ht
    obtain ⟨R,hR⟩ := hu y hy t ht
    exact ⟨transportRightInverse (MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ y) W R,
      comp_transportRightInverse _ _ (MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ y)
        (MovingCurvatureHomotopy.family_identification G x₀ R₀ hR₀ f1 f2 (y,t)).symm W R hR⟩

/-- The common original W also retains finite kernels and the exact actual
kernel-minus-cokernel index formula at every original point and time. -/
theorem exists_common_curvature_data
    (G : P × E → F) (f1 f2 : P × E → Z)
    (hG : ContDiff ℝ ∞ G) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (K : Set (P × E)) (hK : IsCompact K)
    (hb : ∀ x ∈ K, (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).IsFredholm)
    (hc : ∀ x ∈ K, IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x))
    (hsplit : ∀ x ∈ K, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∀ x ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
          (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f1 f2 x t)).comp R =
              ContinuousLinearMap.id ℝ Z) ∧
        FiniteDimensional ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f1 f2 x t)).ker ∧
        (Module.finrank ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f1 f2 x t)).ker : ℤ) =
          (LevelSetFredholmCriticalValues.restrictedDerivative G f2 x).toLinearMap.index +
            Module.finrank ℝ W := by
  obtain ⟨W,hW,hw⟩ := exists_common_curvature_stabilizer G f1 f2 hG h1 h2 K hK hb hc hsplit
  let : FiniteDimensional ℝ W := hW
  refine ⟨W,hW,?_⟩
  intro x hx t ht
  obtain ⟨R,hR⟩ := hw x hx t ht
  have hf := RestrictedCurvatureHomotopy.fredholm_index G f1 f2 x (hb x hx) (hc x hx) t
  have hs : Function.Surjective (CompactFredholmStabilization.augmented W
      (RestrictedCurvatureHomotopy.family G f1 f2 x t)) := fun y =>
    ⟨R y,congrArg (fun A : Z →L[ℝ] Z => A y) hR⟩
  refine ⟨⟨R,hR⟩,CompactFredholmStabilization.finiteDimensional_augmented_kernel W _ hf.1,?_⟩
  rw [CompactFredholmStabilization.stabilized_kernel_dimension W _ hf.1 hs,hf.2]
end Curvature
end IndexTheory.Index.CompactVaryingKernelStabilization
#lint- only unusedArguments simpNF synTaut
