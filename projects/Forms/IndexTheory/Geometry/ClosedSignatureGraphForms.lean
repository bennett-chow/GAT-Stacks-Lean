import IndexTheory.Geometry.ClosedSignatureGraphRegularity
import IndexTheory.DeRham.DeRhamMayerVietoris

/-! # The actual smooth interior forms obtained from the closed squared-signature graph -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Topology Manifold ContDiff BoundedContinuousFunction

namespace IndexTheory.Collar
variable {M : Type} {Y : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4



private def formOnOpenOfSmoothSection {k : ℕ} (U : Opens M)
    (F : M → EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)
    (hF : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, F x⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] ℝ))) U) :
    DifferentialForm (𝓡 4) U k :=
  DeRham.formOnOpensOfCoord (𝓡 4) U F fun x hx =>
    (DeRham.contMDiffAt_section_iff_formCoord (𝓡 4) F x).mp
      ((hF x hx).contMDiffAt (U.isOpen.mem_nhds hx))

include hε hsrc hside hfr hχ hχ1 hc hχV in
/-- The zero fibre of the closed squared-signature graph supplies a smooth form tuple on
`int K`, whose five values are exactly the Whitney reconstruction of the original vector. -/
theorem exists_formTupleOnInterior_of_mem_squaredSignatureGraphClosure
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure) :
    let U : Opens M := ⟨_root_.interior K, isOpen_interior⟩
    ∃ Φ : DifferentialForm (𝓡 4) U 0 × DifferentialForm (𝓡 4) U 1 ×
      DifferentialForm (𝓡 4) U 2 × DifferentialForm (𝓡 4) U 3 × DifferentialForm (𝓡 4) U 4,
      ∀ x : U,
        Φ.1 x = W.ρ 0 x (Whitney.FormFibre4.pr₀ (u ⟨x, interior_subset x.property⟩)) ∧
        Φ.2.1 x = W.ρ 1 x (Whitney.FormFibre4.pr₁ (u ⟨x, interior_subset x.property⟩)) ∧
        Φ.2.2.1 x = W.ρ 2 x (Whitney.FormFibre4.pr₂ (u ⟨x, interior_subset x.property⟩)) ∧
        Φ.2.2.2.1 x = W.ρ 3 x (Whitney.FormFibre4.pr₃ (u ⟨x, interior_subset x.property⟩)) ∧
        Φ.2.2.2.2 x = W.ρ 4 x (fibrePr₄ (u ⟨x, interior_subset x.property⟩)) := by
  intro U
  obtain ⟨h0, h1, h2, h3, h4⟩ := contMDiffOn_of_mem_squaredSignatureGraphClosure W K g o h oY c
    hε hsrc hside hfr χ hχ hχ1 hc hχV u hu
  refine ⟨(formOnOpenOfSmoothSection U _ h0, formOnOpenOfSmoothSection U _ h1,
    formOnOpenOfSmoothSection U _ h2, formOnOpenOfSmoothSection U _ h3,
    formOnOpenOfSmoothSection U _ h4), fun x => ?_⟩
  simp only [formOnOpenOfSmoothSection, DeRham.formOnOpensOfCoord_apply,
    dite_eq_left (interior_subset x.property)]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end IndexTheory.Collar

end
