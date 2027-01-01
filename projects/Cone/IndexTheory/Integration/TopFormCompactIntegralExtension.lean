import IndexTheory.Tensor.CompactExtension
import IndexTheory.Integration.TopFormOpenSubsetIntegral

/-! # Compact extensions preserve the integral of a local top form -/
noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {n : ℕ}

/-- A top form on an open Euclidean set admits a compactly supported global
extension agreeing near the prescribed compact set and having the same integral
there. The metric and orientation on the open set are the actual restrictions. -/
theorem exists_compactSupport_integral_extension_on_isCompact
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) E) (o : ManifoldOrientation 𝓘(ℝ,E) E n)
    (U : TopologicalSpace.Opens E) (β : DifferentialForm 𝓘(ℝ,E) U n)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,E) U.isOpen)
    ∃ γ : DifferentialForm 𝓘(ℝ,E) E n,
      HasCompactSupport (α := E) (β := E [⋀^Fin n]→L[ℝ] ℝ) (fun x => γ x) ∧
      (∃ V : TopologicalSpace.Opens E, K ⊆ V ∧ V ≤ U ∧
        ∀ x : U, x.val ∈ V → γ x.val = β x) ∧
      integralTopFormOn g o γ K =
        integralTopFormOn (g.restrictOpen U) (o.restrictOpen U) β
          ((Subtype.val : U → E) ⁻¹' K) := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,E) U.isOpen)
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  obtain ⟨γ,hγ,V,hKV,hVU,he⟩ :=
    DifferentialForm.exists_compactSupport_extension_on_isCompact U β hK hKU
  have hpoint (x : U) (hx : x.val ∈ V) : γ x.val = β x := by
    let y : V := ⟨x.val,hx⟩
    have h := congrArg (fun δ : DifferentialForm 𝓘(ℝ,E) V n => δ y) he
    rw [DifferentialForm.pullback_apply,DifferentialForm.pullback_apply,
      mfderiv_subtype_val,mfderiv_opens_incl] at h
    exact h
  have hdensity (x : U) (hx : x.val ∈ K) :
      topFormDensity (g.restrictOpen U) (o.restrictOpen U)
        (DifferentialForm.pullback (Subtype.val : U → E) contMDiff_subtype_val γ) x =
      topFormDensity (g.restrictOpen U) (o.restrictOpen U) β x := by
    apply topFormDensity_eq_of_eq_smul
    rw [DifferentialForm.pullback_apply,mfderiv_subtype_val]
    change γ x.val = _
    rw [hpoint x (hKV hx)]
    exact eq_topFormDensity_smul (g.restrictOpen U) (o.restrictOpen U) β x
  have hi : integralTopFormOn (g.restrictOpen U) (o.restrictOpen U)
      (DifferentialForm.pullback (Subtype.val : U → E) contMDiff_subtype_val γ)
      ((Subtype.val : U → E) ⁻¹' K) =
      integralTopFormOn (g.restrictOpen U) (o.restrictOpen U) β
      ((Subtype.val : U → E) ⁻¹' K) := by
    unfold integralTopFormOn
    apply setIntegral_congr_fun (hK.isClosed.preimage continuous_subtype_val).measurableSet
    exact fun x hx => hdensity x hx
  have hr := integralTopFormOn_restrictOpen g o U γ K
  rw [inter_eq_left.mpr hKU] at hr
  exact ⟨γ,hγ,⟨V,hKV,hVU,hpoint⟩,hr.symm.trans hi⟩

end IndexTheory
