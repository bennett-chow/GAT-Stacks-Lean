import IndexTheory.Index.ComplexReferenceKernelBundle
import Mathlib.Tactic.Linter

/-! Choice-independent orientations on the literal complex reference kernel
fibers. Every actual complex frame induces the same orientation; the existing
bundle core supplies the continuous local frames. No real SW orientation is
inferred and no real stabilizing space receives a complex structure. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ComplexReferenceFiberOrientation
open Module Set Topology Bundle

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orientation ray belongs to the actual target vector space. -/
def induced (b : Basis ι ℂ V) (e : V ≃L[ℂ] E) : Orientation ℝ E (ι × Fin 2) :=
  (ComplexReferenceOrientation.realBasis (b.map e.toLinearEquiv)).orientation

/-- Any two actual complex frames induce the same real orientation. -/
theorem induced_independent (b c : Basis ι ℂ V) (e f : V ≃L[ℂ] E) :
    induced b e = induced c f :=
  ComplexReferenceOrientation.orientation_independent
    (b.map e.toLinearEquiv) (c.map f.toLinearEquiv)

/-- Transport through any actual complex frame gives that same ray. -/
theorem map_eq_induced (b : Basis ι ℂ V) (e f : V ≃L[ℂ] E) :
    Orientation.map (ι × Fin 2) (e.toLinearEquiv.restrictScalars ℝ)
      (ComplexReferenceOrientation.realBasis b).orientation = induced b f := by
  rw [← ComplexReferenceOrientation.basis_orientation_natural]
  exact induced_independent b b e f

variable {EC FC B : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [NormedAddCommGroup FC] [NormedSpace ℂ FC]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- The actual reference bundle comes with compatible orientations of its
literal kernel fibers, independent of every complex frame choice, including
rank zero. All prior base, index, fiber, and overlap statements are retained. -/
theorem exists_oriented_complex_affine_family
    (V : B →L[ℝ] (EC →L[ℂ] FC)) (D₀ : EC →L[ℂ] FC) (A : B → EC →L[ℂ] FC)
    (hA : ∀ b, A b = D₀ + V b) (hf : ∀ b, (A b).IsFredholm)
    (hE : CompleteSpace EC) (ind : ℤ) (hi : ∀ b, (A b).toLinearMap.index = ind)
    (K : Set B) (hK : IsCompact K) :
    ∃ U : Submodule ℂ FC, FiniteDimensional ℂ U ∧
      ∃ n : ℕ, ∃ Z : VectorBundleCore ℂ K (Fin n → ℂ) K,
        ∃ e : Z.TotalSpace ≃ₜ ComplexReferenceKernelBundle.Atlas.ActualTotal
          (fun b : K => FiniteComplexStabilizer.complexAugmented U (A b.val)),
          ∃ φ : ∀ b : K, (Fin n → ℂ) ≃L[ℂ]
            (FiniteComplexStabilizer.complexAugmented U (A b.val)).ker,
          (∀ b v, (e ⟨b,v⟩).val.2 = (φ b v : EC × U)) ∧
          (∀ z, (e z).val.1 = z.1) ∧
          (∀ b : K, (n : ℤ) = (A b.val).toLinearMap.index + Module.finrank ℂ U) ∧
          (∀ i j b, b ∈ Z.baseSet i ∩ Z.baseSet j →
            0 < ((Z.coordChange i j b).restrictScalars ℝ).toLinearMap.det) ∧
          ∃ o : ∀ b : K, Orientation ℝ
            (FiniteComplexStabilizer.complexAugmented U (A b.val)).ker (Fin n × Fin 2),
            ∀ b : K, ∀ ψ : (Fin n → ℂ) ≃L[ℂ]
              (FiniteComplexStabilizer.complexAugmented U (A b.val)).ker,
              Orientation.map (Fin n × Fin 2) (ψ.toLinearEquiv.restrictScalars ℝ)
                (ComplexReferenceOrientation.realBasis (Pi.basisFun ℂ (Fin n))).orientation = o b := by
  classical
  obtain ⟨U,hU,n,Z,e,φ,hfiber,hbase,hdim,hpositive⟩ :=
    ComplexReferenceKernelBundle.exists_of_complex_affine_family V D₀ A hA hf hE ind hi K hK
  refine ⟨U,hU,n,Z,e,φ,hfiber,hbase,hdim,hpositive,?_,?_⟩
  · exact fun b => induced (Pi.basisFun ℂ (Fin n)) (φ b)
  · intro b ψ
    exact map_eq_induced (Pi.basisFun ℂ (Fin n)) ψ (φ b)

end IndexTheory.Index.ComplexReferenceFiberOrientation
#lint- only unusedArguments simpNF synTaut
