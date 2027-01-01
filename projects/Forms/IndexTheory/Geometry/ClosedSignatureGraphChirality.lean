import IndexTheory.Geometry.SignatureInteriorSeparation
import IndexTheory.Geometry.SignatureInvolutionNaturality
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Chirality of interior reconstructions from closed smooth graphs -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private theorem tau_eq_smul_of_pointwise_values (U : Opens M) (s : ℝ)
    (Φ : DifferentialForm (𝓡 4) U 0 × DifferentialForm (𝓡 4) U 1 ×
      DifferentialForm (𝓡 4) U 2 × DifferentialForm (𝓡 4) U 3 × DifferentialForm (𝓡 4) U 4)
    (hΦ : ∀ x : U, ∃ Ψ : FormsM, (signatureComplex4 g o).tau Ψ = s • Ψ ∧
      Φ.1 x = Ψ.1 x ∧ Φ.2.1 x = Ψ.2.1 x ∧ Φ.2.2.1 x = Ψ.2.2.1 x ∧
      Φ.2.2.2.1 x = Ψ.2.2.2.1 x ∧ Φ.2.2.2.2 x = Ψ.2.2.2.2 x) :
    (signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).tau Φ = s • Φ := by
  let L : ∀ x : U, TangentSpace (𝓡 4) x ≃L[ℝ] TangentSpace (𝓡 4) (x : M) :=
    fun _ => ContinuousLinearEquiv.refl ℝ _
  have hx (x : U) :
      ((signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).tau Φ).1 x = (s • Φ).1 x ∧
      ((signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).tau Φ).2.1 x = (s • Φ).2.1 x ∧
      ((signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).tau Φ).2.2.1 x = (s • Φ).2.2.1 x ∧
      ((signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).tau Φ).2.2.2.1 x = (s • Φ).2.2.2.1 x ∧
      ((signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).tau Φ).2.2.2.2 x = (s • Φ).2.2.2.2 x := by
    obtain ⟨Ψ,hΨ,h0,h1,h2,h3,h4⟩ := hΦ x
    have hi : ∀ v w, g.inner (x : M) (L x v) (L x w) = (g.restrictOpen U).inner x v w := by
      intro v w
      rw [SmoothRiemannianMetric.restrictOpen_inner]
      rfl
    have ho : Orientation.map (Fin 4) (L x).toLinearEquiv ((o.restrictOpen U).orientation x) =
        o.orientation (x : M) := by
      change Orientation.map (Fin 4) (LinearEquiv.refl ℝ _) (o.orientation (x : M)) = _
      rw [Orientation.map_refl]
      rfl
    have ht := mapPullAt_tau (φ := (Subtype.val : U → M)) (L := L) hi ho
      (w := Φ) (α := Ψ) (show MapPullAt _ L Φ.1 Ψ.1 x ∧ MapPullAt _ L Φ.2.1 Ψ.2.1 x ∧
        MapPullAt _ L Φ.2.2.1 Ψ.2.2.1 x ∧ MapPullAt _ L Φ.2.2.2.1 Ψ.2.2.2.1 x ∧
        MapPullAt _ L Φ.2.2.2.2 Ψ.2.2.2.2 x from ⟨h0,h1,h2,h3,h4⟩)
    dsimp only at ht
    rw [hΨ] at ht
    exact ⟨ht.1.trans (congrArg (s • ·) h0.symm),
      ht.2.1.trans (congrArg (s • ·) h1.symm), ht.2.2.1.trans (congrArg (s • ·) h2.symm),
      ht.2.2.2.1.trans (congrArg (s • ·) h3.symm), ht.2.2.2.2.trans (congrArg (s • ·) h4.symm)⟩
  exact Prod.ext (ContMDiffSection.ext fun x => (hx x).1)
    (Prod.ext (ContMDiffSection.ext fun x => (hx x).2.1)
      (Prod.ext (ContMDiffSection.ext fun x => (hx x).2.2.1)
        (Prod.ext (ContMDiffSection.ext fun x => (hx x).2.2.2.1)
          (ContMDiffSection.ext fun x => (hx x).2.2.2.2))))

/-- Interior reconstruction from a closed plus squared-signature graph preserves plus chirality. -/
theorem mem_plus_of_mem_squaredSignatureGraphClosure
    (A : Submodule ℝ FormsM) (hA : A ≤ (signatureComplex4 g o).plus)
    {u v : K →ᵇ Whitney.FormFibre4 W.n}
    (huv : (u,v) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure)
    (U : Opens M) (hUK : (U : Set M) ⊆ K)
    (Φ : DifferentialForm (𝓡 4) U 0 × DifferentialForm (𝓡 4) U 1 ×
      DifferentialForm (𝓡 4) U 2 × DifferentialForm (𝓡 4) U 3 × DifferentialForm (𝓡 4) U 4)
    (hΦ : ∀ x : U,
      Φ.1 x = W.ρ 0 x (Whitney.FormFibre4.pr₀ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.1 x = W.ρ 1 x (Whitney.FormFibre4.pr₁ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.2.1 x = W.ρ 2 x (Whitney.FormFibre4.pr₂ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.2.2.1 x = W.ρ 3 x (Whitney.FormFibre4.pr₃ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.2.2.2 x = W.ρ 4 x (Collar.fibrePr₄ (u ⟨x,hUK x.property⟩))) :
    Φ ∈ (signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).plus := by
  rw [StarComplex4.Data.mem_plus]
  have ht := tau_eq_smul_of_pointwise_values g o U (1 : ℝ) Φ (show ∀ x : U,
    ∃ Ψ : FormsM, (signatureComplex4 g o).tau Ψ = (1 : ℝ) • Ψ ∧
      Φ.1 x = Ψ.1 x ∧ Φ.2.1 x = Ψ.2.1 x ∧ Φ.2.2.1 x = Ψ.2.2.1 x ∧
      Φ.2.2.2.1 x = Ψ.2.2.2.1 x ∧ Φ.2.2.2.2 x = Ψ.2.2.2.2 x from by
    intro x
    obtain ⟨Ψ,hΨ,he⟩ := exists_form_value_of_mem_squaredGraphClosure W K g o A huv ⟨x,hUK x.property⟩
    refine ⟨Ψ,?_,?_,?_,?_,?_,?_⟩
    · simpa only [one_smul] using (signatureComplex4 g o).mem_plus.mp (hA hΨ)
    · have hh := congrArg (fun b => W.ρ 0 (x : M) (Whitney.FormFibre4.pr₀ b)) he
      change W.ρ 0 (x : M) (W.ι 0 (x : M) (Ψ.1 x)) = _ at hh
      exact (hΦ x).1.trans (hh.symm.trans (W.ρ_ι 0 (x : M) (Ψ.1 x)))
    · have hh := congrArg (fun b => W.ρ 1 (x : M) (Whitney.FormFibre4.pr₁ b)) he
      change W.ρ 1 (x : M) (W.ι 1 (x : M) (Ψ.2.1 x)) = _ at hh
      exact (hΦ x).2.1.trans (hh.symm.trans (W.ρ_ι 1 (x : M) (Ψ.2.1 x)))
    · have hh := congrArg (fun b => W.ρ 2 (x : M) (Whitney.FormFibre4.pr₂ b)) he
      change W.ρ 2 (x : M) (W.ι 2 (x : M) (Ψ.2.2.1 x)) = _ at hh
      exact (hΦ x).2.2.1.trans (hh.symm.trans (W.ρ_ι 2 (x : M) (Ψ.2.2.1 x)))
    · have hh := congrArg (fun b => W.ρ 3 (x : M) (Whitney.FormFibre4.pr₃ b)) he
      change W.ρ 3 (x : M) (W.ι 3 (x : M) (Ψ.2.2.2.1 x)) = _ at hh
      exact (hΦ x).2.2.2.1.trans (hh.symm.trans (W.ρ_ι 3 (x : M) (Ψ.2.2.2.1 x)))
    · have hh := congrArg (fun b => W.ρ 4 (x : M) (Collar.fibrePr₄ b)) he
      change W.ρ 4 (x : M) (W.ι 4 (x : M) (Ψ.2.2.2.2 x)) = _ at hh
      exact (hΦ x).2.2.2.2.trans (hh.symm.trans (W.ρ_ι 4 (x : M) (Ψ.2.2.2.2 x))))
  simpa only [one_smul] using ht

/-- Interior reconstruction from a closed minus squared-signature graph preserves minus chirality. -/
theorem mem_minus_of_mem_squaredSignatureGraphClosure
    (A : Submodule ℝ FormsM) (hA : A ≤ (signatureComplex4 g o).minus)
    {u v : K →ᵇ Whitney.FormFibre4 W.n}
    (huv : (u,v) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure)
    (U : Opens M) (hUK : (U : Set M) ⊆ K)
    (Φ : DifferentialForm (𝓡 4) U 0 × DifferentialForm (𝓡 4) U 1 ×
      DifferentialForm (𝓡 4) U 2 × DifferentialForm (𝓡 4) U 3 × DifferentialForm (𝓡 4) U 4)
    (hΦ : ∀ x : U,
      Φ.1 x = W.ρ 0 x (Whitney.FormFibre4.pr₀ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.1 x = W.ρ 1 x (Whitney.FormFibre4.pr₁ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.2.1 x = W.ρ 2 x (Whitney.FormFibre4.pr₂ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.2.2.1 x = W.ρ 3 x (Whitney.FormFibre4.pr₃ (u ⟨x,hUK x.property⟩)) ∧
      Φ.2.2.2.2 x = W.ρ 4 x (Collar.fibrePr₄ (u ⟨x,hUK x.property⟩))) :
    Φ ∈ (signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).minus := by
  rw [StarComplex4.Data.mem_minus]
  have ht := tau_eq_smul_of_pointwise_values g o U (-1 : ℝ) Φ (show ∀ x : U,
    ∃ Ψ : FormsM, (signatureComplex4 g o).tau Ψ = (-1 : ℝ) • Ψ ∧
      Φ.1 x = Ψ.1 x ∧ Φ.2.1 x = Ψ.2.1 x ∧ Φ.2.2.1 x = Ψ.2.2.1 x ∧
      Φ.2.2.2.1 x = Ψ.2.2.2.1 x ∧ Φ.2.2.2.2 x = Ψ.2.2.2.2 x from by
    intro x
    obtain ⟨Ψ,hΨ,he⟩ := exists_form_value_of_mem_squaredGraphClosure W K g o A huv ⟨x,hUK x.property⟩
    refine ⟨Ψ,?_,?_,?_,?_,?_,?_⟩
    · simpa only [neg_one_smul] using (signatureComplex4 g o).mem_minus.mp (hA hΨ)
    · have hh := congrArg (fun b => W.ρ 0 (x : M) (Whitney.FormFibre4.pr₀ b)) he
      change W.ρ 0 (x : M) (W.ι 0 (x : M) (Ψ.1 x)) = _ at hh
      exact (hΦ x).1.trans (hh.symm.trans (W.ρ_ι 0 (x : M) (Ψ.1 x)))
    · have hh := congrArg (fun b => W.ρ 1 (x : M) (Whitney.FormFibre4.pr₁ b)) he
      change W.ρ 1 (x : M) (W.ι 1 (x : M) (Ψ.2.1 x)) = _ at hh
      exact (hΦ x).2.1.trans (hh.symm.trans (W.ρ_ι 1 (x : M) (Ψ.2.1 x)))
    · have hh := congrArg (fun b => W.ρ 2 (x : M) (Whitney.FormFibre4.pr₂ b)) he
      change W.ρ 2 (x : M) (W.ι 2 (x : M) (Ψ.2.2.1 x)) = _ at hh
      exact (hΦ x).2.2.1.trans (hh.symm.trans (W.ρ_ι 2 (x : M) (Ψ.2.2.1 x)))
    · have hh := congrArg (fun b => W.ρ 3 (x : M) (Whitney.FormFibre4.pr₃ b)) he
      change W.ρ 3 (x : M) (W.ι 3 (x : M) (Ψ.2.2.2.1 x)) = _ at hh
      exact (hΦ x).2.2.2.1.trans (hh.symm.trans (W.ρ_ι 3 (x : M) (Ψ.2.2.2.1 x)))
    · have hh := congrArg (fun b => W.ρ 4 (x : M) (Collar.fibrePr₄ b)) he
      change W.ρ 4 (x : M) (W.ι 4 (x : M) (Ψ.2.2.2.2 x)) = _ at hh
      exact (hΦ x).2.2.2.2.trans (hh.symm.trans (W.ρ_ι 4 (x : M) (Ψ.2.2.2.2 x))))
  simpa only [neg_one_smul] using ht

end IndexTheory

end
