import IndexTheory.Index.ContinuousTransferredKernelOrientation
import IndexTheory.Index.JoinedAffineEndpointReconstruction
import IndexTheory.Index.CurvatureCompactOrientation
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CurvatureJoinedInitialOrientation
open Module Set Topology Bundle
open scoped ContDiff
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Compose the supplied original nested-kernel model with the genuine
flattening equivalence. It is the fiber map of the SAME whole bundle witness. -/
def actualModel (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (K : Set (P × E)) (n : ℕ)
    (φ : ∀ xt : K × Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker)
    (xt : K × Icc (0 : ℝ) 1) :
    (Fin n → ℝ) ≃L[ℝ] (JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)).ker :=
  (φ xt).trans (JoinedCurvatureKernelFamily.fiberEquiv G f₁ f₂ W xt.1.val xt.2.val)

theorem actualModel_apply (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (K : Set (P × E)) (n : ℕ)
    (φ : ∀ xt : K × Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker)
    (xt : K × Icc (0 : ℝ) 1) (v : Fin n → ℝ) :
    (actualModel G f₁ f₂ W K n φ xt v).val = ((φ xt v).val.1.val,(φ xt v).val.2) := rfl

/-- Concrete stable-reference data and a continuous initial orientation in
the supplied joined cover, for every orientation of the SAME original real W. -/
def InitialData (G : P × E → F) (D : P × E → E →L[ℂ] F)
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
      Continuous (GivenKernelOrientationSection.alongSection
        (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val))
        V (actualModel G f₁ f₂ W K n φ) (n := n) (by simp)
        (fun x : K => (x,(0 : Icc (0 : ℝ) 1)))
        (fun x => Orientation.map (Fin n) (q x).toLinearEquiv
          (GlobalKernelOrientation.field
            (fun x : K => D x.val) (fun x : K => CurvatureCoefficient.coupling G T3 W x.val)
            U R S hR hS b ub l w j oW x)))

/-- The missing initial-section producer: actual compact reference geometry
and the original affine inverse give continuity in the SAME joined cover.
Neither a new bundle witness nor a maximal-domain or continuity premise is
substituted. The exact finite-rank identification includes rank zero. -/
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
    InitialData G D f₁ f₂ T3 W K n V φ := by
  classical
  obtain ⟨U,hU,S,hS,R,hR,hp⟩ := CurvatureCompactOrientation.of_pointwise_data
    G D u f₂ L hpoint hD hE hsecond ind hi T3 hr hl W K hK hreg x₀ honto
  obtain ⟨m,nu,r,s,b,ub,l,w,j,hloc⟩ := hp
  have hex (x : K) : ∃ q : (((D x.val).restrictScalars ℝ).coprod
      (CurvatureCoefficient.coupling G T3 W x.val)).ker ≃L[ℝ]
        (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,0)).ker,
      ∀ v, (q v).val = AffineKernelAmbientInverse.reconstruct T3 W v.val := by
    obtain ⟨hg,hreal,S₀,hS₀⟩ := hpoint x.val (hreg x.val x.property).1 (hreg x.val x.property).2
    exact JoinedAffineEndpointReconstruction.exists_endpoint
      G f₁ f₂ x.val (D x.val) hg hreal S₀ hS₀ L (hsecond x.val) T3 hr hl W
  choose q hq using hex
  have hn : n = m := JoinedAffineEndpointReconstruction.rank_eq (b x₀) (q x₀)
    (actualModel G f₁ f₂ W K n φ (x₀,(0 : Icc (0 : ℝ) 1)))
  subst m
  refine ⟨U,hU,S,hS,R,hR,nu,r,s,b,ub,l,w,j,q,hq,?_⟩
  intro oW
  exact ContinuousTransferredKernelOrientation.continuous_section
    (fun x : K => D x.val) (fun x : K => CurvatureCoefficient.coupling G T3 W x.val)
    U R S hR hS b ub l w j oW (hloc oW)
    (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val))
    V (actualModel G f₁ f₂ W K n φ) H hbase hφ
    (fun x : K => (x,(0 : Icc (0 : ℝ) 1))) (continuous_id.prodMk continuous_const)
    q (AffineKernelAmbientInverse.reconstruct T3 W) hq

end IndexTheory.Index.CurvatureJoinedInitialOrientation
#lint- only unusedArguments simpNF checkType synTaut
