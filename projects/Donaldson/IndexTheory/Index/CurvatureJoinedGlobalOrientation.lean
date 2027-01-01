import IndexTheory.Index.CurvatureJoinedInitialOrientation
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CurvatureJoinedGlobalOrientation
open Module Set Topology Bundle
open scoped ContDiff
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

/-- A genuine section of the SAME interval cover with the prescribed initial
value and uniqueness. This contains no Circle descent or boundary orientation. -/
def HasUniqueExtension {B : Type*} [TopologicalSpace B] (n : ℕ)
    (V : VectorBundleCore ℝ (B × Icc (0 : ℝ) 1) (Fin n → ℝ) (B × Icc (0 : ℝ) 1))
    (initial : B → (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace) : Prop :=
  ∃ s : C(B × Icc (0 : ℝ) 1, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace),
    (∀ xt, (KernelOrientationCover.core V (n := n) (by simp)).proj (s xt) = xt) ∧
    (∀ x, s (x,0) = initial x) ∧
    ∀ s' : C(B × Icc (0 : ℝ) 1, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace),
      (∀ xt, (KernelOrientationCover.core V (n := n) (by simp)).proj (s' xt) = xt) →
      (∀ x, s' (x,0) = initial x) → s' = s

/-- Apply genuine covering homotopy lifting to the constructed initial
section, then exchange the two base factors. All projection and initial-value
identities refer to the original supplied cover. -/
theorem extend_initial {B : Type*} [TopologicalSpace B] (n : ℕ)
    (V : VectorBundleCore ℝ (B × Icc (0 : ℝ) 1) (Fin n → ℝ) (B × Icc (0 : ℝ) 1))
    (initial : B → (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace)
    (hc : Continuous initial)
    (hp : ∀ x, (KernelOrientationCover.core V (n := n) (by simp)).proj (initial x) = (x,0)) :
    HasUniqueExtension n V initial := by
  let H : C(unitInterval × B, B × Icc (0 : ℝ) 1) := ⟨Prod.swap,continuous_swap⟩
  let f : C(B, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace) := ⟨initial,hc⟩
  have hf (x : B) : H (0,x) = (KernelOrientationCover.core V (n := n) (by simp)).proj (f x) :=
    (hp x).symm
  obtain ⟨L,hL,h0,hu⟩ := KernelOrientationCover.lift_from_initial V (n := n) (by simp) H f hf
  let s : C(B × Icc (0 : ℝ) 1, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace) :=
    ⟨fun xt => L (xt.2,xt.1),L.continuous.comp continuous_swap⟩
  refine ⟨s,?_,?_,?_⟩
  · intro xt
    exact congrFun hL (xt.2,xt.1)
  · intro x
    exact h0 x
  · intro s' hp' h0'
    let L' : C(unitInterval × B, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace) :=
      ⟨fun tx => s' (tx.2,tx.1),s'.continuous.comp continuous_swap⟩
    have hLP : (KernelOrientationCover.core V (n := n) (by simp)).proj ∘ L' = H := by
      funext tx
      exact hp' (tx.2,tx.1)
    have hL0 (x : B) : L' (0,x) = f x := h0' x
    have heq := hu L' hLP hL0
    apply ContinuousMap.ext
    intro xt
    exact congrArg (fun g : C(unitInterval × B, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace) =>
      g (xt.2,xt.1)) heq

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open CurvatureJoinedInitialOrientation

/-- The original stable data and exact endpoint field now extend uniquely
through the SAME joined interval cover, for every retained orientation of W. -/
def LiftedData (G : P × E → F) (D : P × E → E →L[ℂ] F)
    (f₁ f₂ : P × E → Z) (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z)
    (K : Set (P × E)) (n : ℕ)
    (V : VectorBundleCore ℝ (K × Icc (0 : ℝ) 1) (Fin n → ℝ) (K × Icc (0 : ℝ) 1))
    (φ : ∀ xt : K × Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker) : Prop :=
  ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
  ∃ S : K → F →L[ℂ] E × U,
  ∃ hS : ∀ x : K, (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp (S x) = ContinuousLinearMap.id ℂ F,
  ∃ R : K → F →L[ℝ] E × W,
  ∃ hR : ∀ x : K, (((D x.val).restrictScalars ℝ).coprod
    (CurvatureCoefficient.coupling G T3 W x.val)).comp (R x) = ContinuousLinearMap.id ℝ F,
  ∃ nu r s : ℕ,
  ∃ b : ∀ x : K, Basis (Fin n) ℝ (((D x.val).restrictScalars ℝ).coprod
    (CurvatureCoefficient.coupling G T3 W x.val)).ker,
  ∃ ub : Basis (Fin nu) ℂ U,
  ∃ l : ∀ x : K, Basis (Fin r) ℂ (FiniteComplexStabilizer.complexAugmented U (D x.val)).ker,
  ∃ w : Basis (Fin s) ℝ W,
  ∃ j : (Fin n ⊕ (Fin nu × Fin 2)) ≃ ((Fin r × Fin 2) ⊕ Fin s),
  ∃ q : ∀ x : K, (((D x.val).restrictScalars ℝ).coprod
    (CurvatureCoefficient.coupling G T3 W x.val)).ker ≃L[ℝ]
      (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,0)).ker,
    (∀ x v, (q x v).val = AffineKernelAmbientInverse.reconstruct T3 W v.val) ∧
    ∀ oW : Orientation ℝ W (Fin s),
      HasUniqueExtension n V (GivenKernelOrientationSection.alongSection
        (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val))
        V (actualModel G f₁ f₂ W K n φ) (n := n) (by simp)
        (fun x : K => (x,(0 : Icc (0 : ℝ) 1)))
        (fun x => Orientation.map (Fin n) (q x).toLinearEquiv
          (GlobalKernelOrientation.field
            (fun x : K => D x.val) (fun x : K => CurvatureCoefficient.coupling G T3 W x.val)
            U R S hR hS b ub l w j oW x)))

theorem of_initial_data (G : P × E → F) (D : P × E → E →L[ℂ] F)
    (f₁ f₂ : P × E → Z) (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z)
    (K : Set (P × E)) (n : ℕ)
    (V : VectorBundleCore ℝ (K × Icc (0 : ℝ) 1) (Fin n → ℝ) (K × Icc (0 : ℝ) 1))
    (φ : ∀ xt : K × Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker)
    (h : InitialData G D f₁ f₂ T3 W K n V φ) :
    LiftedData G D f₁ f₂ T3 W K n V φ := by
  obtain ⟨U,hU,S,hS,R,hR,nu,r,s,b,ub,l,w,j,q,hq,hc⟩ := h
  refine ⟨U,hU,S,hS,R,hR,nu,r,s,b,ub,l,w,j,q,hq,?_⟩
  intro oW
  exact extend_initial n V _ (hc oW) (fun _ => rfl)

/-- Actual compact reference geometry, exact original affine reconstruction,
and genuine homotopy lifting produce a section on the whole joined cover. -/
theorem of_pointwise_data
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₁ f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x, (D x).IsFredholm) (hE : CompleteSpace E)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (ind : ℤ) (hi : ∀ x, (D x).toLinearMap.index = ind)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (K : Set (P × E)) (hK : IsCompact K) (hreg : ∀ x ∈ K, u+x.2≠0 ∧ G x=0) (x₀ : K)
    (honto : ∀ x : K, Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x.val).coprod W.subtypeL))
    (n : ℕ)
    (V : VectorBundleCore ℝ (K × Icc (0 : ℝ) 1) (Fin n → ℝ) (K × Icc (0 : ℝ) 1))
    (H : V.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)))
    (φ : ∀ xt : K × Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker)
    (hφ : ∀ xt v, (H ⟨xt,v⟩).val.2 = ((φ xt v).val.1.val,(φ xt v).val.2))
    (hbase : ∀ z, (H z).val.1 = z.1) :
    LiftedData G D f₁ f₂ T3 W K n V φ := by
  exact of_initial_data G D f₁ f₂ T3 W K n V φ
    (CurvatureJoinedInitialOrientation.of_pointwise_data G D u f₁ f₂ L hpoint hD hE hsecond
      ind hi T3 hr hl W K hK hreg x₀ honto n V H φ hφ hbase)

end IndexTheory.Index.CurvatureJoinedGlobalOrientation
#lint- only unusedArguments simpNF checkType synTaut
