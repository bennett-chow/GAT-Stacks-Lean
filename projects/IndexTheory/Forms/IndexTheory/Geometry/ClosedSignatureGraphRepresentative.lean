import IndexTheory.Geometry.SignatureInteriorSeparation
import IndexTheory.Geometry.WhitneyFormRestriction

/-! # Uniqueness of the physical ambient representative on the compact domain -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

omit [T2Space M] in
/-- Agreement of all reconstructed covectors on the interior identifies the entire continuous
Whitney section on the compact domain, including its boundary and auxiliary components. -/
theorem formRestriction4_eq_of_reconstructsOnInterior
    (A : Submodule ℝ FormsM) {u v : K →ᵇ Whitney.FormFibre4 W.n}
    (huv : (u,v) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure)
    (hK : K ⊆ closure (_root_.interior K)) (γ : FormsM)
    (hγ : ∀ x : (⟨_root_.interior K,isOpen_interior⟩ : Opens M),
      γ.1 x = W.ρ 0 x (Whitney.FormFibre4.pr₀ (u ⟨x,interior_subset x.property⟩)) ∧
      γ.2.1 x = W.ρ 1 x (Whitney.FormFibre4.pr₁ (u ⟨x,interior_subset x.property⟩)) ∧
      γ.2.2.1 x = W.ρ 2 x (Whitney.FormFibre4.pr₂ (u ⟨x,interior_subset x.property⟩)) ∧
      γ.2.2.2.1 x = W.ρ 3 x (Whitney.FormFibre4.pr₃ (u ⟨x,interior_subset x.property⟩)) ∧
      γ.2.2.2.2 x = W.ρ 4 x (Collar.fibrePr₄ (u ⟨x,interior_subset x.property⟩))) :
    W.formRestriction4 K γ = u := by
  let uM : M → Whitney.FormFibre4 W.n := fun x => if hx : x ∈ K then u ⟨x,hx⟩ else 0
  have huM : ContinuousOn uM K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : K.domRestrict uM = u := by funext x; exact dite_eq_left x.property
    rw [he]
    exact u.continuous
  have hvec : Continuous (Collar.formVec4 W γ) :=
    (W.continuous_formVec 0 γ.1).prodMk ((W.continuous_formVec 1 γ.2.1).prodMk
      ((W.continuous_formVec 2 γ.2.2.1).prodMk ((W.continuous_formVec 3 γ.2.2.2.1).prodMk
        (W.continuous_formVec 4 γ.2.2.2.2))))
  have heq : EqOn (Collar.formVec4 W γ) uM (_root_.interior K) := by
    intro x hx
    let y : (⟨_root_.interior K,isOpen_interior⟩ : Opens M) := ⟨x,hx⟩
    obtain ⟨Ψ,_,hΨ⟩ := exists_form_value_of_mem_squaredGraphClosure W K g o A huv
      ⟨x,interior_subset hx⟩
    have h0 := congrArg (fun b => W.ρ 0 x (Whitney.FormFibre4.pr₀ b)) hΨ
    have h1 := congrArg (fun b => W.ρ 1 x (Whitney.FormFibre4.pr₁ b)) hΨ
    have h2 := congrArg (fun b => W.ρ 2 x (Whitney.FormFibre4.pr₂ b)) hΨ
    have h3 := congrArg (fun b => W.ρ 3 x (Whitney.FormFibre4.pr₃ b)) hΨ
    have h4 := congrArg (fun b => W.ρ 4 x (Collar.fibrePr₄ b)) hΨ
    change W.ρ 0 x (W.ι 0 x (Ψ.1 x)) = _ at h0
    change W.ρ 1 x (W.ι 1 x (Ψ.2.1 x)) = _ at h1
    change W.ρ 2 x (W.ι 2 x (Ψ.2.2.1 x)) = _ at h2
    change W.ρ 3 x (W.ι 3 x (Ψ.2.2.2.1 x)) = _ at h3
    change W.ρ 4 x (W.ι 4 x (Ψ.2.2.2.2 x)) = _ at h4
    have h0 := (W.ρ_ι 0 x (Ψ.1 x)).symm.trans h0
    have h1 := (W.ρ_ι 1 x (Ψ.2.1 x)).symm.trans h1
    have h2 := (W.ρ_ι 2 x (Ψ.2.2.1 x)).symm.trans h2
    have h3 := (W.ρ_ι 3 x (Ψ.2.2.2.1 x)).symm.trans h3
    have h4 := (W.ρ_ι 4 x (Ψ.2.2.2.2 x)).symm.trans h4
    have hγ0 : γ.1 x = Ψ.1 x := (hγ y).1.trans h0.symm
    have hγ1 : γ.2.1 x = Ψ.2.1 x := (hγ y).2.1.trans h1.symm
    have hγ2 : γ.2.2.1 x = Ψ.2.2.1 x := (hγ y).2.2.1.trans h2.symm
    have hγ3 : γ.2.2.2.1 x = Ψ.2.2.2.1 x := (hγ y).2.2.2.1.trans h3.symm
    have hγ4 : γ.2.2.2.2 x = Ψ.2.2.2.2 x := (hγ y).2.2.2.2.trans h4.symm
    change Collar.formVec4 W γ x = uM x
    simp only [uM,dite_eq_left (interior_subset hx)]
    rw [← hΨ]
    unfold Collar.formVec4
    rw [hγ0,hγ1,hγ2,hγ3,hγ4]
  apply BoundedContinuousFunction.ext
  intro x
  have he := heq.of_subset_closure hvec.continuousOn huM interior_subset hK x.property
  exact he.trans (dite_eq_left x.property)

end IndexTheory
end
