import IndexTheory.Index.JoinedKernelRightInverse
import IndexTheory.Index.SplitFiniteKernelBundle
import IndexTheory.Index.RestrictedCurvatureHomotopy
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.JoinedCurvatureKernelFamily
open Set Topology Bundle
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The genuine ambient straight-line curvature derivative. -/
def ambient (f₁ f₂ : P × E → Z) (x : P × E) (t : ℝ) : P × E →L[ℝ] Z :=
  fderiv ℝ f₂ x + t • (fderiv ℝ f₁ x - fderiv ℝ f₂ x)

/-- One fixed-original-ambient operator family. Both equations are actual;
its source is the original max-norm product, with the SAME real W. -/
def family (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (xt : (P × E) × ℝ) : (P × E) × W →L[ℝ] F × Z :=
  ActualAffineKernelFamily.joined (fderiv ℝ G xt.1) (ambient f₁ f₂ xt.1 xt.2) W

theorem restricted_eq (G : P × E → F) (f₁ f₂ : P × E → Z) (x : P × E) (t : ℝ) :
    RestrictedCurvatureHomotopy.family G f₁ f₂ x t =
      (ambient f₁ f₂ x t).comp (fderiv ℝ G x).ker.subtypeL := by
  ext v
  rfl

/-- Exact actual nested-kernel carrier equivalence, not a dimension model. -/
def fiberEquiv (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (x : P × E) (t : ℝ) :
    (CompactFredholmStabilization.augmented W (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).ker
      ≃L[ℝ] (family G f₁ f₂ W (x,t)).ker := by
  change ((RestrictedCurvatureHomotopy.family G f₁ f₂ x t).coprod W.subtypeL).ker ≃L[ℝ] _
  rw [restricted_eq]
  exact ActualAffineKernelFamily.fiberEquiv (fderiv ℝ G x) (ambient f₁ f₂ x t) W

theorem fiberEquiv_apply (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (x : P × E) (t : ℝ)
    (v : (CompactFredholmStabilization.augmented W
      (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).ker) :
    (fiberEquiv G f₁ f₂ W x t v).val = (v.val.1.val,v.val.2) := rfl

/-- Joint operator-norm continuity follows directly from the actual smooth
maps and actual time parameter, without a continuous split choice. -/
theorem continuous_family (G : P × E → F) (f₁ f₂ : P × E → Z) (W : Submodule ℝ Z)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    Continuous (family G f₁ f₂ W) := by
  have ha : Continuous (fun xt : (P × E) × ℝ =>
      (fderiv ℝ G xt.1).comp (ContinuousLinearMap.fst ℝ (P × E) W)) :=
    ((hG.continuous_fderiv (by simp)).comp continuous_fst).clm_comp continuous_const
  have hq : Continuous (fun xt : (P × E) × ℝ => ambient f₁ f₂ xt.1 xt.2) :=
    ((h₂.continuous_fderiv (by simp)).comp continuous_fst).add
      (continuous_snd.smul (((h₁.continuous_fderiv (by simp)).comp continuous_fst).sub
        ((h₂.continuous_fderiv (by simp)).comp continuous_fst)))
  have hb : Continuous (fun xt : (P × E) × ℝ =>
      (ambient f₁ f₂ xt.1 xt.2).comp (ContinuousLinearMap.fst ℝ (P × E) W) +
        W.subtypeL.comp (ContinuousLinearMap.snd ℝ (P × E) W)) :=
    (hq.clm_comp continuous_const).add continuous_const
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (ha.prodMk hb)

/-- The common W gives a genuine global joined-kernel bundle on the full
original point set times Icc01. Its fibers are explicitly the original
varying nested tangent-kernel augmentation, with the exact rank formula. -/
theorem of_common_data [CompleteSpace (P × E)]
    (G : P × E → F) (f₁ f₂ : P × E → Z)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (K : Set (P × E)) (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (hsplit : ∀ x ∈ K, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (rank : ℤ)
    (hdata : ∀ x ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
        (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).comp R = ContinuousLinearMap.id ℝ Z) ∧
      FiniteDimensional ℝ (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).ker ∧
      (Module.finrank ℝ (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).ker : ℤ) = rank) :
    ∃ n : ℕ, ∃ V : VectorBundleCore ℝ (K × Set.Icc (0 : ℝ) 1) (Fin n → ℝ) (K × Set.Icc (0 : ℝ) 1),
      ∃ H : V.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
        (fun xt : K × Set.Icc (0 : ℝ) 1 => family G f₁ f₂ W (xt.1.val,xt.2.val)),
      ∃ φ : ∀ xt : K × Set.Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
        (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker,
        (∀ xt v, (H ⟨xt,v⟩).val.2 = ((φ xt v).val.1.val,(φ xt v).val.2)) ∧
        (∀ z, (H z).val.1 = z.1) ∧
        (∀ xt : K × Set.Icc (0 : ℝ) 1, (n : ℤ) =
          (Module.finrank ℝ (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker : ℤ) ∧ (n : ℤ) = rank) := by
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let B := K × Set.Icc (0 : ℝ) 1
  let A := fun xt : B => family G f₁ f₂ W (xt.1.val,xt.2.val)
  have ha : Continuous A := (continuous_family G f₁ f₂ W hG h₁ h₂).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hs (xt : B) : ∃ R : F × Z →L[ℝ] (P × E) × W,
      (A xt).comp R = ContinuousLinearMap.id ℝ (F × Z) := by
    obtain ⟨S,hS⟩ := hsplit xt.1.val xt.1.property
    obtain ⟨⟨R,hR⟩,_,_⟩ := hdata xt.1.val xt.1.property xt.2.val xt.2.property
    have hr : (((ambient f₁ f₂ xt.1.val xt.2.val).comp (fderiv ℝ G xt.1.val).ker.subtypeL).coprod
        W.subtypeL).comp R = ContinuousLinearMap.id ℝ Z := by
      rw [← restricted_eq]
      exact hR
    exact ⟨JoinedKernelRightInverse.rightInverse _ _ W S R,
      JoinedKernelRightInverse.comp_rightInverse _ _ W S hS R hr⟩
  let : ∀ xt : B, FiniteDimensional ℝ (CompactFredholmStabilization.augmented W
      (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker :=
    fun xt => (hdata xt.1.val xt.1.property xt.2.val xt.2.property).2.1
  have hf (xt : B) : FiniteDimensional ℝ (A xt).ker :=
    (fiberEquiv G f₁ f₂ W xt.1.val xt.2.val).finiteDimensional
  have hd (xt : B) : (Module.finrank ℝ (A xt).ker : ℤ) = rank := by
    rw [← (fiberEquiv G f₁ f₂ W xt.1.val xt.2.val).toLinearEquiv.finrank_eq]
    exact (hdata xt.1.val xt.1.property xt.2.val xt.2.property).2.2
  obtain ⟨n,V,H,φ,hφ,hbase,hn⟩ := SplitFiniteKernelBundle.of_family A ha hs hf rank hd
  refine ⟨n,V,H,(fun xt => (φ xt).trans (fiberEquiv G f₁ f₂ W xt.1.val xt.2.val).symm),?_,hbase,?_⟩
  · intro xt v
    rw [hφ]
    have he := fiberEquiv_apply G f₁ f₂ W xt.1.val xt.2.val
      ((fiberEquiv G f₁ f₂ W xt.1.val xt.2.val).symm (φ xt v))
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    exact he
  · intro xt
    rw [(hn xt).2]
    exact ⟨(hdata xt.1.val xt.1.property xt.2.val xt.2.property).2.2.symm,rfl⟩
end IndexTheory.Index.JoinedCurvatureKernelFamily
#lint- only unusedArguments simpNF synTaut
