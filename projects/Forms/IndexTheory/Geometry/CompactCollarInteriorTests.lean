import IndexTheory.Geometry.CompactCollarGreen
import IndexTheory.Geometry.CollarColumnStrong

/-! # Interior test forms in the compact-domain signature Green identity -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory.Collar
variable {M : Type*} {Y : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {K : Set M} (hK : IsCompact K)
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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hK hε hsrc hside hfr hχ hχ1 hc hχV in
/-- Formal symmetry of `D` against a smooth test supported away from the boundary of the
actual domain. No chirality or APS condition is required on either form. -/
theorem setIntegral_dirac_symmetric_of_support (Φ Ψ : FormsM)
    {F : Set M} (hΨ : TupleVanishesOn Ψ Fᶜ) (hboundary : ∀ y, c (y, 0) ∉ F) :
    ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac Φ) Ψ
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ x in K, tupleInnerAt g x Φ ((signatureComplex4 g o).dirac Ψ)
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  have hs (y : Y) : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _, by linarith, hε⟩
  have hz (y : Y) :
      (collarPullT c χ hχ Ψ).1 (y, 0) = 0 ∧
      (collarPullT c χ hχ Ψ).2.1 (y, 0) = 0 ∧
      (collarPullT c χ hχ Ψ).2.2.1 (y, 0) = 0 ∧
      (collarPullT c χ hχ Ψ).2.2.2.1 (y, 0) = 0 ∧
      (collarPullT c χ hχ Ψ).2.2.2.2 (y, 0) = 0 := by
    obtain ⟨z0, z1, z2, z3, z4⟩ := hΨ (c (y, 0)) (hboundary y)
    have hz {k : ℕ} (α : DifferentialForm (𝓡 4) M k) (hα : α (c (y, 0)) = 0) :
        collarPull c χ hχ α (y, 0) = 0 := by
      rw [collarPull_apply_of_mem c χ hχ α (hs y), hα]
      change χ (y, 0) • (0 : TangentSpace (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ))
        (y, (0 : ℝ)) [⋀^Fin k]→L[ℝ] ℝ) = 0
      exact smul_zero _
    exact ⟨hz _ z0, hz _ z1, hz _ z2, hz _ z3, hz _ z4⟩
  have hb : slice 0 (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY)
      (collarPullT c χ hχ Φ) (collarPullT c χ hχ Ψ)) = 0 := by
    apply ContMDiffSection.ext
    intro y
    rw [slice, DifferentialForm.pullback_apply,
      diracBoundaryForm_apply_eq_zero_of_right _ _ (hz y)]
    rfl
  have hg := setIntegral_dirac_green_collar hK g o h oY c hε hsrc hside hfr
    χ hχ hχ1 hc hχV Φ Ψ
  rw [hb, integralTopForm_zero] at hg
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hint (α β : FormsM) : IntegrableOn (fun x => tupleInnerAt g x α β) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) :=
    (continuous_tupleInnerAt_of_smooth α β).continuousOn.integrableOn_compact hK
  rw [integral_sub (hint _ _) (hint _ _), sub_eq_zero] at hg
  exact hg

include hK hε hsrc hside hfr hχ hχ1 hc hχV in
/-- Formal symmetry of `D²` against an arbitrary smooth test supported in a closed set away
from the boundary. In particular this supplies all unprojected interior elliptic test forms. -/
theorem setIntegral_dirac_sq_symmetric_of_support (Φ Ψ : FormsM)
    {F : Set M} (hF : IsClosed F) (hΨ : TupleVanishesOn Ψ Fᶜ)
    (hboundary : ∀ y, c (y, 0) ∉ F) :
    ∫ x in K, tupleInnerAt g x Φ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Ψ))
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ x in K, tupleInnerAt g x ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) Ψ
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  have hDΨ := hΨ.dirac g o hF.isOpen_compl
  have h1 := setIntegral_dirac_symmetric_of_support hK g o h oY c hε hsrc hside hfr
    χ hχ hχ1 hc hχV Φ ((signatureComplex4 g o).dirac Ψ) hDΨ hboundary
  have h2 := setIntegral_dirac_symmetric_of_support hK g o h oY c hε hsrc hside hfr
    χ hχ hχ1 hc hχV ((signatureComplex4 g o).dirac Φ) Ψ hΨ hboundary
  exact h1.symm.trans h2.symm

end IndexTheory.Collar
