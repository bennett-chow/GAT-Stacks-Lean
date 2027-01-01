import IndexTheory.FredholmOrientation.JoinedInitialOrientation
import IndexTheory.Index.GivenOrientationSectionRecovery
import IndexTheory.FredholmOrientation.JoinedRegularOrientation
import Mathlib.Tactic.Linter

/-! Construct the regular-fiber orientation from one supplied common complex reference
and genuine homotopy lifting. No initial, interval, augmented endpoint or
regular orientation is supplied as a premise. The original T3 inverse and
actual joined kernel bundle remain explicit inputs. Compactness is removed;
the base may be any nonempty regular subset where that reference works. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.FredholmOrientation.RegularField
open Module Set Topology Bundle IndexTheory.Index
open scoped ContDiff
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem of_reference
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₁ f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x, (D x).IsFredholm) (hE : CompleteSpace E)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (complexIndex : ℤ) (hcomplexIndex : ∀ x, (D x).toLinearMap.index = complexIndex)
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
    (hbase : ∀ z, (H z).val.1 = z.1)
    (h₁ : ContDiff ℝ ∞ f₁) (η : Z)
    (hη : η ∈ LevelSetFredholmCriticalValues.regularValuesWithin G f₁ K 0)
    (hfiber : ∀ x ∈ K, G x = 0 ∧ f₁ x = η)
    (hFred : ∀ x : K, (LevelSetFredholmCriticalValues.restrictedDerivative G f₁ x.val).IsFredholm)
    (realIndex : ℤ)
    (hrealIndex : ∀ x : K,
      (LevelSetFredholmCriticalValues.restrictedDerivative G f₁ x.val).toLinearMap.index = realIndex) :
    let A := fun xt : K × Icc (0 : ℝ) 1 =>
      JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)
    let eJ := CurvatureJoinedInitialOrientation.actualModel G f₁ f₂ W K n φ
    let R := fun x : K => (fderiv ℝ G x.val).prod (fderiv ℝ f₁ x.val)
    ∃ s : C(K × Icc (0 : ℝ) 1, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace),
      (∀ xt, (KernelOrientationCover.core V (n := n) (by simp)).proj (s xt) = xt) ∧
      ∃ w k : ℕ, ∃ bW : Basis (Fin w) ℝ W,
      ∃ ZK : VectorBundleCore ℝ K (Fin k → ℝ) K,
      ∃ HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal R,
      ∃ eK : ∀ x, (Fin k → ℝ) ≃L[ℝ] (R x).ker,
      ∃ σ : Fin w ⊕ Fin k ≃ Fin n,
      ∃ oK : ∀ x, Orientation ℝ (R x).ker (Fin k),
        (∀ x v, (HK ⟨x,v⟩).val.2 = (eK x v : P × E)) ∧
        (∀ z, (HK z).val.1 = z.1) ∧
        (k : ℤ) = realIndex ∧ w+k=n ∧
        (∀ h : w+k=n, σ = finSumFinEquiv.trans (finCongr h)) ∧
        Continuous (GivenKernelOrientationSection.sectionRay R ZK eK (by simp) oK) ∧
        ∀ (x : K) (Q : F × Z →L[ℝ] P × E)
          (hQ : (R x).comp Q = ContinuousLinearMap.id ℝ (F × Z))
          (bk : Basis (Fin k) ℝ (R x).ker),
          oK x = StabilizedKernelOrientationCancellation.orientation (R x) Q hQ
            (JoinedEndpointKernel.stabilizer (F := F) W) bW bk σ
            (Orientation.map (Fin n) (JoinedEndpointKernel.endpointEquiv G f₁ f₂ W x.val).toLinearEquiv
              (KernelOrientationPathTransport.actualOrientation A V eJ (by simp) s (x,1))) := by
  intro A eJ R
  let : CompleteSpace E := hE
  have hinit := JoinedInitialOrientation.of_reference G D u f₁ f₂ L hpoint hD hE hsecond
    complexIndex hcomplexIndex T3 hr hl W K hreg x₀ honto U S hS n V H φ hφ hbase
  obtain ⟨U',hU',S',hS',Q,hQ,nu,r,w,b,ub,l,bW,j,q,hq,hex⟩ :=
    CurvatureJoinedGlobalOrientation.of_initial_data G D f₁ f₂ T3 W K n V φ hinit
  obtain ⟨s,hs,_,_⟩ := hex bW.orientation
  let oJ := KernelOrientationPathTransport.actualOrientation A V eJ (n := n) (by simp) s
  have hc : Continuous (GivenKernelOrientationSection.sectionRay A V eJ (by simp) oJ) :=
    GivenOrientationSectionRecovery.continuous_recovered A V eJ (by simp) s hs
  have hG : ContDiff ℝ ∞ G := (hpoint x₀.val (hreg x₀.val x₀.property).1
    (hreg x₀.val x₀.property).2).1
  have hsplit (x : K) : ∃ Q : F →L[ℝ] P × E,
      (fderiv ℝ G x.val).comp Q = ContinuousLinearMap.id ℝ F :=
    (hpoint x.val (hreg x.val x.property).1 (hreg x.val x.property).2).2.2
  have heJ (xt : K × Icc (0 : ℝ) 1) (v : Fin n → ℝ) :
      (H ⟨xt,v⟩).val.2 = (eJ xt v : (P × E) × W) := hφ xt v
  obtain ⟨k,ZK,HK,eK,σ,oK,hKe,hKb,hindex,hdim,hcanon,hcont,hrecipe⟩ :=
    JoinedRegularOrientation.of_oriented_homotopy
      G f₁ f₂ hG h₁ W K η hη hfiber hsplit hFred realIndex hrealIndex x₀
      V eJ H hbase heJ (by simp) bW oJ hc
  exact ⟨s,hs,w,k,bW,ZK,HK,eK,σ,oK,hKe,hKb,hindex,hdim,hcanon,hcont,hrecipe⟩

end IndexTheory.FredholmOrientation.RegularField
#lint- only unusedArguments simpNF checkType synTaut
