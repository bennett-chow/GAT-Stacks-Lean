import IndexTheory.Index.UniformStabilizedKernelBundle
import Mathlib.Tactic.Linter

/-! Genuine literal-kernel bundles with a prescribed real stabilizer. The
point base need not be compact. A compact parameter interval is used only
to construct a uniform stabilizer near one point. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.UniformKernelBundleWithSplit
open Set Topology Bundle
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One finite subspace of the original target produces a genuine kernel
bundle over a whole point neighborhood times a compact parameter set. All actual augmentation right-inverse witnesses are retained on the SAME
W and neighborhood as the bundle. No continuous inverse choice or compact
point neighborhood is assumed. -/
theorem exists_neighborhood_bundle_with_splittings {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
    (D : P × T → E →L[ℝ] F) (hD : Continuous D)
    (p₀ : P) (K : Set T) (hK : IsCompact K)
    (hf : ∀ p, ∀ t ∈ K, (D (p,t)).IsFredholm)
    (ind : ℤ) (hi : ∀ p, ∀ t ∈ K, (D (p,t)).toLinearMap.index = ind) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
        (∀ pt : U × K, ∃ R : F →L[ℝ] E × W,
          (CompactFredholmStabilization.augmented W (D (pt.1.val,pt.2.val))).comp R =
            ContinuousLinearMap.id ℝ F) ∧
        ∃ n : ℕ, ∃ Z : VectorBundleCore ℝ (U × K) (Fin n → ℝ) (U × K),
          ∃ e : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
            (fun pt : U × K => CompactFredholmStabilization.augmented W (D (pt.1.val,pt.2.val))),
            ∃ φ : ∀ pt : U × K, (Fin n → ℝ) ≃L[ℝ]
              (CompactFredholmStabilization.augmented W (D (pt.1.val,pt.2.val))).ker,
              (∀ pt v, (e ⟨pt,v⟩).val.2 = (φ pt v : E × W)) ∧
              (∀ z, (e z).val.1 = z.1) ∧
              (∀ pt : U × K, (n : ℤ) =
                (D (pt.1.val,pt.2.val)).toLinearMap.index + Module.finrank ℝ W) := by
  obtain ⟨W,hW,U,hU,hp,hR⟩ := LocalUniformStabilization.exists_local_uniform_stabilizer
    D hD p₀ K hK (hf p₀)
  let : FiniteDimensional ℝ W := hW
  refine ⟨W,hW,U,hU,hp,?_,?_⟩
  · exact fun pt => hR pt.1.val pt.1.property pt.2.val pt.2.property
  exact UniformStabilizedKernelBundle.of_uniform_stabilizer (fun pt : U × K => D (pt.1.val,pt.2.val))
    (hD.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
    (fun pt => hf pt.1.val pt.2.val pt.2.property)
    ind (fun pt => hi pt.1.val pt.2.val pt.2.property) W
    (fun pt => hR pt.1.val pt.1.property pt.2.val pt.2.property)

end IndexTheory.Index.UniformKernelBundleWithSplit
#lint- only unusedArguments simpNF synTaut
