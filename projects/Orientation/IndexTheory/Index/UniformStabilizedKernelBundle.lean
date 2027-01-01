import IndexTheory.Index.LocalUniformStabilization
import IndexTheory.Index.StabilizedKernelAtlas
import Mathlib.Tactic.Linter

/-! Genuine literal-kernel bundles with a prescribed real stabilizer. The
point base need not be compact. A compact parameter interval is used only
to construct a uniform stabilizer near one point. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.UniformStabilizedKernelBundle
open Set Topology Bundle
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A specified actual finite stabilizer, continuous actual operators and
their constant Fredholm index give a bundle on any topological base. The
total-space topology is the original inherited ambient product topology. -/
theorem of_uniform_stabilizer {B : Type*} [TopologicalSpace B]
    (D : B → E →L[ℝ] F) (hD : Continuous D)
    (hf : ∀ b, (D b).IsFredholm)
    (ind : ℤ) (hi : ∀ b, (D b).toLinearMap.index = ind)
    (W : Submodule ℝ F) [FiniteDimensional ℝ W]
    (hs : ∀ b, ∃ R : F →L[ℝ] E × W,
      (CompactFredholmStabilization.augmented W (D b)).comp R =
        ContinuousLinearMap.id ℝ F) :
    ∃ n : ℕ, ∃ Z : VectorBundleCore ℝ B (Fin n → ℝ) B,
      ∃ e : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
        (fun b => CompactFredholmStabilization.augmented W (D b)),
        ∃ φ : ∀ b, (Fin n → ℝ) ≃L[ℝ]
          (CompactFredholmStabilization.augmented W (D b)).ker,
          (∀ b v, (e ⟨b,v⟩).val.2 = (φ b v : E × W)) ∧
          (∀ z, (e z).val.1 = z.1) ∧
          (∀ b, (n : ℤ) = (D b).toLinearMap.index + Module.finrank ℝ W) := by
  classical
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let A : B → E × W →L[ℝ] F := fun b => CompactFredholmStabilization.augmented W (D b)
  have hA : Continuous A := by
    change Continuous (fun b => (D b).comp (ContinuousLinearMap.fst ℝ E W) +
      W.subtypeL.comp (ContinuousLinearMap.snd ℝ E W))
    fun_prop
  let R : B → F →L[ℝ] E × W := fun b => (hs b).choose
  have hR (b : B) : (A b).comp (R b) = ContinuousLinearMap.id ℝ F := (hs b).choose_spec
  have hsur (b : B) : Function.Surjective (A b) := by
    intro y
    exact ⟨R b y,congrArg (fun T : F →L[ℝ] F => T y) (hR b)⟩
  let : ∀ b, FiniteDimensional ℝ (A b).ker := fun b =>
    CompactFredholmStabilization.finiteDimensional_augmented_kernel W (D b) (hf b)
  have hd (b : B) : (Module.finrank ℝ (A b).ker : ℤ) = ind + Module.finrank ℝ W := by
    rw [← hi b]
    exact CompactFredholmStabilization.stabilized_kernel_dimension W (D b) (hf b) (hsur b)
  let n := (ind + Module.finrank ℝ W).toNat
  have hn (b : B) : n = Module.finrank ℝ (A b).ker := by
    dsimp [n]
    rw [← hd b]
    exact Int.toNat_natCast _
  let e : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker := fun b =>
    ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℝ).trans (hn b))
  refine ⟨n,StabilizedKernelAtlas.core A hA R hR e,
    StabilizedKernelAtlas.totalHomeomorph A hA R hR e,e,?_,?_,?_⟩
  · exact StabilizedKernelAtlas.totalHomeomorph_fiber A hA R hR e
  · exact StabilizedKernelAtlas.totalHomeomorph_base A hA R hR e
  · intro b
    rw [hn b]
    exact CompactFredholmStabilization.stabilized_kernel_dimension W (D b) (hf b) (hsur b)

/-- One finite subspace of the original target produces a genuine kernel
bundle over a whole point neighborhood times a compact parameter set. No
compactness of the point neighborhood, continuous bases or continuous
right-inverse choices are assumptions. -/
theorem exists_neighborhood_bundle {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
    (D : P × T → E →L[ℝ] F) (hD : Continuous D)
    (p₀ : P) (K : Set T) (hK : IsCompact K)
    (hf : ∀ p, ∀ t ∈ K, (D (p,t)).IsFredholm)
    (ind : ℤ) (hi : ∀ p, ∀ t ∈ K, (D (p,t)).toLinearMap.index = ind) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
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
  refine ⟨W,hW,U,hU,hp,?_⟩
  exact of_uniform_stabilizer (fun pt : U × K => D (pt.1.val,pt.2.val))
    (hD.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
    (fun pt => hf pt.1.val pt.2.val pt.2.property)
    ind (fun pt => hi pt.1.val pt.2.val pt.2.property) W
    (fun pt => hR pt.1.val pt.1.property pt.2.val pt.2.property)

end IndexTheory.Index.UniformStabilizedKernelBundle
#lint- only unusedArguments simpNF synTaut
