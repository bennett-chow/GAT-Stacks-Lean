import IndexTheory.Index.CurvatureJoinedGlobalOrientation
import IndexTheory.Index.CurvatureGlobalOrientation
import Mathlib.Tactic.Linter

/-! The actual joined initial orientation with a supplied common complex
reference. Compactness is unnecessary once the same stabilizer works on the
whole base. The target is the owner's original InitialData predicate, with
its exact affine ambient reconstruction and original bundle witness. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.JoinedInitialOrientation
open Module Set Topology Bundle IndexTheory.Index
open scoped ContDiff
open CurvatureJoinedInitialOrientation
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Produce the continuous initial section in the SAME supplied joined cover
on an arbitrary nonempty regular base. The common reference is explicit;
no family orientation or continuous global inverse is an input. -/
theorem of_reference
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
    (K : Set (P × E)) (hreg : ∀ x ∈ K, u+x.2≠0 ∧ G x=0) (x₀ : K)
    (honto : ∀ x : K, Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x.val).coprod W.subtypeL))
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (S : K → F →L[ℂ] E × U)
    (hS : ∀ x : K, (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp (S x) =
      ContinuousLinearMap.id ℂ F)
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
  obtain ⟨R,hR,hp⟩ := CurvatureGlobalOrientation.of_pointwise_data
    G D u f₂ L hpoint hD hE hsecond ind hi T3 hr hl W K hreg x₀ honto U S hS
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
  refine ⟨U,inferInstance,S,hS,R,hR,nu,r,s,b,ub,l,w,j,q,hq,?_⟩
  intro oW
  exact ContinuousTransferredKernelOrientation.continuous_section
    (fun x : K => D x.val) (fun x : K => CurvatureCoefficient.coupling G T3 W x.val)
    U R S hR hS b ub l w j oW (hloc oW)
    (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val))
    V (actualModel G f₁ f₂ W K n φ) H hbase hφ
    (fun x : K => (x,(0 : Icc (0 : ℝ) 1))) (continuous_id.prodMk continuous_const)
    q (AffineKernelAmbientInverse.reconstruct T3 W) hq


end IndexTheory.FredholmOrientation.JoinedInitialOrientation

#lint- only unusedArguments simpNF checkType synTaut
