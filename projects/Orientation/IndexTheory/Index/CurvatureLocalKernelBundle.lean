import IndexTheory.Index.UniformStabilizedKernelBundle
import IndexTheory.Index.CurvatureProjectionFredholm
import Mathlib.Tactic.Linter

/-! Local point-by-time kernel bundles for the genuine real curvature
homotopy. The affine curvature is identified using the actual two-sided
Hodge inverse. The real stabilizer remains a subspace of its original
target; no complex structure is imposed on that subspace. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CurvatureLocalKernelBundle
open Set Topology Bundle
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)] [CompleteSpace Z]

/-- These are the actual regular points in one actual split-kernel domain. -/
def regularDomain (G : P × E → F) (u : E) (x₀ : P × E)
    (R₀ : F →L[ℝ] P × E)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F) :
    Set (MovingCurvatureHomotopy.domain G x₀ R₀ hR₀) :=
  {x | u+x.val.2 ≠ 0 ∧ G x.val = 0}

/-- The genuine moving operator on the regular domain, still with the
literal center kernel as source. -/
def family (G : P × E → F) (u : E) (x₀ : P × E)
    (R₀ : F →L[ℝ] P × E)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F)
    (f1 f2 : P × E → Z) :
    regularDomain G u x₀ R₀ hR₀ × ℝ → (fderiv ℝ G x₀).ker →L[ℝ] Z :=
  fun xt => MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (xt.1.val,xt.2)

/-- Original restricted first-projection Fredholmness, actual compact
curvature difference, the genuine two-sided T3 laws and the same complex
index produce a vector bundle over a regular point neighborhood times the
whole closed homotopy interval. No bounded-point-neighborhood compactness
or abstract orientation assertion appears among the assumptions. -/
theorem exists_neighborhood_bundle
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (f1 f2 : P × E → Z) (L : P →L[ℝ] Z)
    (hfirst : ∀ x : P × E, u+x.2≠0 → G x=0 →
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).toLinearMap.index =
        2*(D x.1).toLinearMap.index)
    (ind : ℤ) (hi : ∀ p, (D p).toLinearMap.index = ind)
    (hsecond : ∀ x, HasFDerivAt f2 (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x))
    (hG : ContDiff ℝ ∞ G) (hc1 : ContDiff ℝ ∞ f1) (hc2 : ContDiff ℝ ∞ f2)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (x₀ : P × E) (hn₀ : u+x₀.2≠0) (hz₀ : G x₀=0)
    (R₀ : F →L[ℝ] P × E)
    (hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∃ U : Set (regularDomain G u x₀ R₀ hR₀), IsOpen U ∧
        ⟨⟨x₀,MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩,hn₀,hz₀⟩ ∈ U ∧
        ∃ n : ℕ,
        ∃ B : VectorBundleCore ℝ (U × Set.Icc (0 : ℝ) 1) (Fin n → ℝ)
          (U × Set.Icc (0 : ℝ) 1),
        ∃ e : B.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
          (fun xt : U × Set.Icc (0 : ℝ) 1 => CompactFredholmStabilization.augmented W
            (family G u x₀ R₀ hR₀ f1 f2 (xt.1.val,xt.2.val))),
        ∃ φ : ∀ xt : U × Set.Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
          (CompactFredholmStabilization.augmented W
            (family G u x₀ R₀ hR₀ f1 f2 (xt.1.val,xt.2.val))).ker,
          (∀ xt v, (e ⟨xt,v⟩).val.2 = (φ xt v : (fderiv ℝ G x₀).ker × W)) ∧
          (∀ z, (e z).val.1 = z.1) ∧ (n : ℤ) = 2*ind + Module.finrank ℝ W := by
  let : CompleteSpace (fderiv ℝ G x₀).ker := (fderiv ℝ G x₀).isClosed_ker.completeSpace_coe
  let p₀ : regularDomain G u x₀ R₀ hR₀ :=
    ⟨⟨x₀,MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩,hn₀,hz₀⟩
  have hf (x : regularDomain G u x₀ R₀ hR₀) (t : ℝ) :
      (family G u x₀ R₀ hR₀ f1 f2 (x,t)).IsFredholm ∧
      (family G u x₀ R₀ hR₀ f1 f2 (x,t)).toLinearMap.index = 2*ind := by
    have h := hfirst x.val.val x.property.1 x.property.2
    have hb := CurvatureProjectionFredholm.two_curvature_derivatives
      G f1 f2 L T3 hr hl x.val.val h.1 (hsecond x.val.val) (hcompact x.val.val)
    have hh := MovingCurvatureHomotopy.fredholm_index G x₀ R₀ hR₀ f1 f2 (x.val,t)
      hb.2.1 (hcompact x.val.val)
    refine ⟨hh.1,?_⟩
    change (MovingCurvatureHomotopy.family G x₀ R₀ hR₀ f1 f2 (x.val,t)).toLinearMap.index = _
    rw [hh.2,hb.2.2.2.1,h.2,hi]
  have hc : Continuous (family G u x₀ R₀ hR₀ f1 f2) :=
    (MovingCurvatureHomotopy.continuous_family G x₀ R₀ hR₀ hG f1 f2 hc1 hc2).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨W,hW,U,hU,hp,n,B,e,φ,hfiber,hbase,hd⟩ :=
    UniformStabilizedKernelBundle.exists_neighborhood_bundle
      (family G u x₀ R₀ hR₀ f1 f2) hc p₀ (Set.Icc (0 : ℝ) 1) isCompact_Icc
      (fun x t _ => (hf x t).1) (2*ind) (fun x t _ => (hf x t).2)
  refine ⟨W,hW,U,hU,hp,n,B,e,φ,hfiber,hbase,?_⟩
  have h := hd (⟨p₀,hp⟩,⟨0,by constructor <;> norm_num⟩)
  rw [(hf p₀ 0).2] at h
  exact h

/-- The actual split producer supplies the inverse at the center; no splitting
choice is exposed as a premise of the resulting geometric package. -/
theorem exists_neighborhood_bundle_with_split
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (f1 f2 : P × E → Z) (L : P →L[ℝ] Z)
    (hfirst : ∀ x : P × E, u+x.2≠0 → G x=0 →
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x).toLinearMap.index =
        2*(D x.1).toLinearMap.index ∧
      (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G Prod.fst x) →
        Function.Surjective (D x.1)))
    (ind : ℤ) (hi : ∀ p, (D p).toLinearMap.index = ind)
    (hsecond : ∀ x, HasFDerivAt f2 (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f1 x - fderiv ℝ f2 x))
    (hG : ContDiff ℝ ∞ G) (hc1 : ContDiff ℝ ∞ f1) (hc2 : ContDiff ℝ ∞ f2)
    (hsplit : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F) :
    ∀ (T3 : Z →L[ℝ] P),
    L.comp T3 = ContinuousLinearMap.id ℝ Z →
    T3.comp L = ContinuousLinearMap.id ℝ P →
    ∀ (x₀ : P × E) (hn₀ : u+x₀.2≠0) (hz₀ : G x₀=0),
    ∃ R₀ : F →L[ℝ] P × E,
    ∃ hR₀ : (fderiv ℝ G x₀).comp R₀ = ContinuousLinearMap.id ℝ F,
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∃ U : Set (regularDomain G u x₀ R₀ hR₀), IsOpen U ∧
        ⟨⟨x₀,MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩,hn₀,hz₀⟩ ∈ U ∧
        ∃ n : ℕ,
        ∃ B : VectorBundleCore ℝ (U × Set.Icc (0 : ℝ) 1) (Fin n → ℝ)
          (U × Set.Icc (0 : ℝ) 1),
        ∃ e : B.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
          (fun xt : U × Set.Icc (0 : ℝ) 1 => CompactFredholmStabilization.augmented W
            (family G u x₀ R₀ hR₀ f1 f2 (xt.1.val,xt.2.val))),
        ∃ φ : ∀ xt : U × Set.Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
          (CompactFredholmStabilization.augmented W
            (family G u x₀ R₀ hR₀ f1 f2 (xt.1.val,xt.2.val))).ker,
          (∀ xt v, (e ⟨xt,v⟩).val.2 = (φ xt v : (fderiv ℝ G x₀).ker × W)) ∧
          (∀ z, (e z).val.1 = z.1) ∧ (n : ℤ) = 2*ind + Module.finrank ℝ W := by
  intro T3 hr hl x₀ hn₀ hz₀
  obtain ⟨R₀,hR₀⟩ := hsplit x₀ hn₀ hz₀
  refine ⟨R₀,hR₀,?_⟩
  exact exists_neighborhood_bundle G D u f1 f2 L
    (fun x hn hz => ⟨(hfirst x hn hz).1,(hfirst x hn hz).2.1⟩)
    ind hi hsecond hcompact hG hc1 hc2 T3 hr hl x₀ hn₀ hz₀ R₀ hR₀

end IndexTheory.Index.CurvatureLocalKernelBundle
#lint- only unusedArguments simpNF synTaut
