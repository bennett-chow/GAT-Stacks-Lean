import IndexTheory.Index.ConnectedKernelFieldTransport
import IndexTheory.Index.RegularKernelOrientationTransport
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linter

/-! Connected actions preserve a genuine continuous kernel-orientation
field. The representation may have any weight; no orientation-equivariance
premise or equivariant choice of right inverse is required. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.ConnectedActionOrientation

open Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B X Y V ι Γ : Type*} [TopologicalSpace B]
  [Group Γ] [TopologicalSpace Γ] [PreconnectedSpace Γ]
  [MulAction Γ B] [ContinuousSMul Γ B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Preserve the original field under every element of a connected group.
The whole kernel-space homeomorphism and its ambient fiber identities are
the same data required by the Donaldson consumer. -/
theorem preserves
    (A : B → X →L[ℝ] Y) (Z : VectorBundleCore ℝ B V ι)
    (e : ∀ b, V ≃L[ℝ] (A b).ker)
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b, v⟩).val.2 = (e b v : X))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (o : ∀ b, Orientation ℝ (A b).ker (Fin n))
    (ho : Continuous (GivenKernelOrientationSection.sectionRay A Z e hdim o))
    (ρ : Γ →* X ≃ₗᵢ[ℝ] X) (τ : Γ →* Y ≃ₗᵢ[ℝ] Y)
    (hρ : ∀ v, Continuous (fun g : Γ => ρ g v))
    (hinter : ∀ (g : Γ) b v, A (g • b) (ρ g v) = τ g (A b v))
    (g : Γ) (b : B) :
    Orientation.map (Fin n)
      (RegularKernelOrientationTransport.kernelEquiv (A b) (A (g • b))
        (ρ g).toContinuousLinearEquiv (τ g).toContinuousLinearEquiv
        (hinter g b)).toLinearEquiv (o b) = o (g • b) := by
  let q (g : Γ) : (A b).ker ≃L[ℝ] (A (g • b)).ker :=
    RegularKernelOrientationTransport.kernelEquiv (A b) (A (g • b))
      (ρ g).toContinuousLinearEquiv (τ g).toContinuousLinearEquiv (hinter g b)
  have hq₁ (v : (A b).ker) : (q 1 v : X) = (v : X) := by
    change ρ 1 v.val = v.val
    simp
  have hq (v : (A b).ker) : Continuous (fun g : Γ => (q g v : X)) := hρ v.val
  exact ConnectedKernelFieldTransport.preserves_field A Z e hdim H hbase he o ho
    (fun g : Γ => g • b) (continuous_id.smul continuous_const) 1 b (one_smul Γ b)
    q hq₁ hq g

end IndexTheory.FredholmOrientation.ConnectedActionOrientation

#lint- only unusedArguments simpNF checkType synTaut
