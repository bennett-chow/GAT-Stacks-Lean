import IndexTheory.Index.StabilizedKernelAtlas
import IndexTheory.Index.ComplexFredholmStabilization
import Mathlib.Tactic.Linter

/-! A genuine global kernel bundle on a compact constant-index family.
The total-space homeomorphism has the original augmented operator equation
and inherited ambient product topology as its target. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CompactStabilizedKernelBundle
open Set Topology Bundle
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual compact Fredholm families of constant index have one finite
stabilization whose literal kernel total space is a finite-dimensional
vector bundle. No continuous choice of basis or right inverse is assumed. -/
theorem exists_of_compact_family {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (D : P → E →L[ℝ] F) (hD : Continuous D) (hf : ∀ p, (D p).IsFredholm)
    (ind : ℤ) (hi : ∀ p, (D p).toLinearMap.index = ind) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∃ n : ℕ, ∃ Z : VectorBundleCore ℝ P (Fin n → ℝ) P,
        ∃ e : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
          (fun p => CompactFredholmStabilization.augmented W (D p)),
          ∃ φ : ∀ p, (Fin n → ℝ) ≃L[ℝ] (CompactFredholmStabilization.augmented W (D p)).ker,
          (∀ p v, (e ⟨p,v⟩).val.2 = (φ p v : E × W)) ∧
          (∀ z, (e z).val.1 = z.1) ∧
          (∀ p, (n : ℤ) = (D p).toLinearMap.index + Module.finrank ℝ W) := by
  classical
  obtain ⟨W,hW,hall⟩ := CompactFredholmStabilization.exists_common_stabilizer_with_kernel_dimension
    (range D) (isCompact_range hD) (by rintro T ⟨p,rfl⟩; exact hf p)
  let : FiniteDimensional ℝ W := hW
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let A : P → E × W →L[ℝ] F := fun p => CompactFredholmStabilization.augmented W (D p)
  have hA : Continuous A := by
    change Continuous (fun p => (D p).comp (ContinuousLinearMap.fst ℝ E W) +
      W.subtypeL.comp (ContinuousLinearMap.snd ℝ E W))
    fun_prop
  have hs (p : P) : ∃ R : F →L[ℝ] E × W, (A p).comp R = ContinuousLinearMap.id ℝ F :=
    (hall (D p) ⟨p,rfl⟩).1
  let R : P → F →L[ℝ] E × W := fun p => (hs p).choose
  have hR (p : P) : (A p).comp (R p) = ContinuousLinearMap.id ℝ F := (hs p).choose_spec
  let : ∀ p, FiniteDimensional ℝ (A p).ker := fun p => (hall (D p) ⟨p,rfl⟩).2.1
  have hd (p : P) : (Module.finrank ℝ (A p).ker : ℤ) = ind + Module.finrank ℝ W := by
    rw [← hi p]
    exact (hall (D p) ⟨p,rfl⟩).2.2
  let n := (ind + Module.finrank ℝ W).toNat
  have hn (p : P) : n = Module.finrank ℝ (A p).ker := by
    dsimp [n]
    rw [← hd p]
    exact Int.toNat_natCast _
  let e : ∀ p, (Fin n → ℝ) ≃L[ℝ] (A p).ker := fun p =>
    ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℝ).trans (hn p))
  refine ⟨W,hW,n,StabilizedKernelAtlas.core A hA R hR e,
    StabilizedKernelAtlas.totalHomeomorph A hA R hR e,e,?_,?_,?_⟩
  · exact StabilizedKernelAtlas.totalHomeomorph_fiber A hA R hR e
  · exact StabilizedKernelAtlas.totalHomeomorph_base A hA R hR e
  · intro p
    rw [hn p]
    exact (hall (D p) ⟨p,rfl⟩).2.2

section Complex
variable {EC FC B : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [NormedAddCommGroup FC] [NormedSpace ℂ FC]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The genuine bounded affine complex operator family supplies the global
literal stabilized-kernel bundle on every compact coefficient set. Constant
complex analytic index, rather than constant unstabilized kernel rank, is used. -/
theorem exists_of_complex_affine_family
    (V : B →L[ℝ] (EC →L[ℂ] FC)) (D₀ : EC →L[ℂ] FC) (A : B → EC →L[ℂ] FC)
    (hA : ∀ b, A b = D₀ + V b) (hf : ∀ b, (A b).IsFredholm)
    (hE : CompleteSpace EC) (ind : ℤ) (hi : ∀ b, (A b).toLinearMap.index = ind)
    (K : Set B) (hK : IsCompact K) :
    ∃ W : Submodule ℝ FC, FiniteDimensional ℝ W ∧
      ∃ n : ℕ, ∃ Z : VectorBundleCore ℝ K (Fin n → ℝ) K,
        ∃ e : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
          (fun b : K => CompactFredholmStabilization.augmented W ((A b.val).restrictScalars ℝ)),
          ∃ φ : ∀ b : K, (Fin n → ℝ) ≃L[ℝ]
            (CompactFredholmStabilization.augmented W ((A b.val).restrictScalars ℝ)).ker,
          (∀ b v, (e ⟨b,v⟩).val.2 = (φ b v : EC × W)) ∧
          (∀ z, (e z).val.1 = z.1) ∧
          (∀ b : K, (n : ℤ) = 2 * (A b.val).toLinearMap.index + Module.finrank ℝ W) := by
  let := hE
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D : K → EC →L[ℝ] FC := fun b => (A b.val).restrictScalars ℝ
  have hAc : Continuous A := (continuous_const.add V.continuous).congr (fun b => (hA b).symm)
  have hD : Continuous D := ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp hAc).comp
    continuous_subtype_val
  obtain ⟨W,hW,n,Z,e,φ,hfiber,hbase,hd⟩ := exists_of_compact_family D hD
    (fun b => isFredholm_realification (A b.val) (hf b.val)) (2 * ind)
    (by intro b; change ((A b.val).restrictScalars ℝ).toLinearMap.index = _; rw [index_realification, hi])
  refine ⟨W,hW,n,Z,e,φ,hfiber,hbase,?_⟩
  intro b
  have h := hd b
  change (n : ℤ) = ((A b.val).restrictScalars ℝ).toLinearMap.index + Module.finrank ℝ W at h
  rwa [index_realification] at h
end Complex

end IndexTheory.Index.CompactStabilizedKernelBundle
#lint- only unusedArguments simpNF synTaut
