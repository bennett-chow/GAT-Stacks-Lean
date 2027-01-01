import IndexTheory.Geometry.WhitneyFormRestrictionVanishing
import IndexTheory.Geometry.CollarOmegaPlusWhitney
import IndexTheory.Geometry.SignatureTuplePullback
import IndexTheory.DeRham.DeRhamMayerVietoris

/-! # Faithfulness of restriction to the interior of a regular closed domain -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M) (K : Set M) [CompactSpace K]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

/-- On a regular closed domain, vanishing of Whitney restriction is equivalent to vanishing
of pullback to any diffeomorphic model of its interior. -/
theorem formRestriction4_eq_zero_iff_interiorPullback_eq_zero
    (hK : K ⊆ closure (_root_.interior K))
    (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (⟨_root_.interior K,isOpen_interior⟩ : Opens M)) (γ : FormsM) :
    W.formRestriction4 K γ = 0 ↔
      pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ = 0 := by
  let Ω : Opens M := ⟨_root_.interior K,isOpen_interior⟩
  let R := (DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4)
    (Subtype.val : Ω → M) contMDiff_subtype_val 0).prodMap
    ((DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4)
      (Subtype.val : Ω → M) contMDiff_subtype_val 1).prodMap
      ((DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4)
        (Subtype.val : Ω → M) contMDiff_subtype_val 2).prodMap
        ((DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4)
          (Subtype.val : Ω → M) contMDiff_subtype_val 3).prodMap
          (DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4)
            (Subtype.val : Ω → M) contMDiff_subtype_val 4))))
  have hcomp : pullbackT (fun x : N => (F x : M))
      (contMDiff_subtype_val.comp F.contMDiff) γ = pullbackTLinearEquiv F (R γ) := by
    change pullbackT (fun x : N => (F x : M))
      (contMDiff_subtype_val.comp F.contMDiff) γ =
        pullbackT F F.contMDiff (pullbackT (Subtype.val : Ω → M) contMDiff_subtype_val γ)
    simp only [pullbackT,← DifferentialForm.pullback_comp,Function.comp_def]
  rw [hcomp, (pullbackTLinearEquiv F).map_eq_zero_iff]
  have hR : R γ = 0 ↔ TupleVanishesOn γ (_root_.interior K) := by
    constructor
    · intro hz x hx
      let p : Ω := ⟨x,hx⟩
      have h0 := congrArg (fun a => a.1 p) hz
      have h1 := congrArg (fun a => a.2.1 p) hz
      have h2 := congrArg (fun a => a.2.2.1 p) hz
      have h3 := congrArg (fun a => a.2.2.2.1 p) hz
      have h4 := congrArg (fun a => a.2.2.2.2 p) hz
      exact ⟨(DeRham.pullback_subtype_val_apply (𝓡 4) Ω γ.1 p).symm.trans h0,
        (DeRham.pullback_subtype_val_apply (𝓡 4) Ω γ.2.1 p).symm.trans h1,
        (DeRham.pullback_subtype_val_apply (𝓡 4) Ω γ.2.2.1 p).symm.trans h2,
        (DeRham.pullback_subtype_val_apply (𝓡 4) Ω γ.2.2.2.1 p).symm.trans h3,
        (DeRham.pullback_subtype_val_apply (𝓡 4) Ω γ.2.2.2.2 p).symm.trans h4⟩
    · intro hz
      have he {k : ℕ} (a : DifferentialForm (𝓡 4) M k)
          (ha : ∀ x ∈ _root_.interior K, a x = 0) :
          DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val a = 0 := by
        apply ContMDiffSection.ext
        intro x
        exact (DeRham.pullback_subtype_val_apply (𝓡 4) Ω a x).trans (ha x x.property)
      exact Prod.ext (he γ.1 (fun x hx => (hz x hx).1))
        (Prod.ext (he γ.2.1 (fun x hx => (hz x hx).2.1))
          (Prod.ext (he γ.2.2.1 (fun x hx => (hz x hx).2.2.1))
            (Prod.ext (he γ.2.2.2.1 (fun x hx => (hz x hx).2.2.2.1))
              (he γ.2.2.2.2 (fun x hx => (hz x hx).2.2.2.2)))))
  rw [hR]
  constructor
  · intro hz x hx
    exact (W.formRestriction4_eq_zero_iff K γ).mp hz x (interior_subset hx)
  · intro hz
    have hv : EqOn (Collar.formVec4 W γ) (fun _ => 0) (_root_.interior K) := by
      intro x hx
      obtain ⟨h0,h1,h2,h3,h4⟩ := hz x hx
      have hh {k : ℕ} (a : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ) (ha : a = 0) :
          W.ι k x a = 0 := (congrArg (W.ι k x) ha).trans (map_zero (W.ι k x))
      exact Prod.ext (hh _ h0) (Prod.ext (hh _ h1)
        (Prod.ext (hh _ h2) (Prod.ext (hh _ h3) (hh _ h4))))
    have hc : Continuous (Collar.formVec4 W γ) :=
      (W.continuous_formVec 0 γ.1).prodMk ((W.continuous_formVec 1 γ.2.1).prodMk
        ((W.continuous_formVec 2 γ.2.2.1).prodMk ((W.continuous_formVec 3 γ.2.2.2.1).prodMk
          (W.continuous_formVec 4 γ.2.2.2.2))))
    apply BoundedContinuousFunction.ext
    intro x
    exact hv.closure hc continuous_const (hK x.property)

end IndexTheory
end
