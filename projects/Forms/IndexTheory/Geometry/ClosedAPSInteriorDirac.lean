import IndexTheory.Geometry.ClosedSignatureGraphForms
import IndexTheory.Geometry.ClosedAPSGraphDirac
import IndexTheory.Geometry.SignatureTupleExtension
import IndexTheory.Geometry.SignatureDiracRestriction
import IndexTheory.Geometry.ExteriorMetricRestriction
import IndexTheory.Analysis.RiemannianOpenIntegral
import Mathlib.Geometry.Manifold.Metrizable

/-! # Actual interior Dirac solutions from the closed APS domains -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "μK" => Measure.comap (Subtype.val : K → M) μM
private local instance : MetrizableSpace M := Manifold.metrizableSpace (𝓡 4) M
private local instance : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
private local instance (U : Opens M) : SigmaCompactSpace U := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 4)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

omit [T2Space M] [SigmaCompactSpace M] in
private theorem fibrePair_eq_zero_of_vanishes (Ψ : FormsM) {F : Set M}
    (hΨ : TupleVanishesOn Ψ F) {x : M} (hx : x ∈ F) (v : Whitney.FormFibre4 W.n) :
    fibrePair4 W g Ψ x v = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hΨ x hx
  simp only [fibrePair4, _root_.add_apply, ContinuousLinearMap.comp_apply,
    Whitney.Data.formCovec_apply, h0,h1,h2,h3,h4]
  calc
    _ = 0 + 0 + 0 + 0 + 0 :=
      congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (congrArg₂ (· + ·) (IndexTheory.metricExteriorInnerAt_zero_left g x _)
              (IndexTheory.metricExteriorInnerAt_zero_left g x _))
            (IndexTheory.metricExteriorInnerAt_zero_left g x _))
          (IndexTheory.metricExteriorInnerAt_zero_left g x _))
        (IndexTheory.metricExteriorInnerAt_zero_left g x _)
    _ = 0 := by norm_num

private theorem dirac_eq_zero_of_interior_weak_tests
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (Φ : let U : Opens M := ⟨_root_.interior K,isOpen_interior⟩
      DifferentialForm (𝓡 4) U 0 × DifferentialForm (𝓡 4) U 1 ×
      DifferentialForm (𝓡 4) U 2 × DifferentialForm (𝓡 4) U 3 × DifferentialForm (𝓡 4) U 4)
    (hΦ : ∀ x : (⟨_root_.interior K,isOpen_interior⟩ : Opens M),
      Φ.1 x = W.ρ 0 x (Whitney.FormFibre4.pr₀ (u ⟨x,interior_subset x.property⟩)) ∧
      Φ.2.1 x = W.ρ 1 x (Whitney.FormFibre4.pr₁ (u ⟨x,interior_subset x.property⟩)) ∧
      Φ.2.2.1 x = W.ρ 2 x (Whitney.FormFibre4.pr₂ (u ⟨x,interior_subset x.property⟩)) ∧
      Φ.2.2.2.1 x = W.ρ 3 x (Whitney.FormFibre4.pr₃ (u ⟨x,interior_subset x.property⟩)) ∧
      Φ.2.2.2.2 x = W.ρ 4 x (fibrePr₄ (u ⟨x,interior_subset x.property⟩)))
    (hweak : ∀ Ψ : FormsM, ∀ F : Set M, IsCompact F → F ⊆ _root_.interior K →
      TupleVanishesOn Ψ Fᶜ →
      (∫ x : K, fibrePair4 W g ((signatureComplex4 g o).dirac Ψ) x (u x) ∂μK) = 0) :
    let U : Opens M := ⟨_root_.interior K,isOpen_interior⟩
    (signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).dirac Φ = 0 := by
  intro U
  apply dirac_eq_zero_of_compactTests (g.restrictOpen U) (o.restrictOpen U) Φ
  intro Ψ F hF hΨ
  obtain ⟨ψ,hψ,hψF⟩ := exists_tupleExtension_of_compactSupport U Ψ hF hΨ
  let A : Set M := (Subtype.val : U → M) '' F
  have hA : IsCompact A := hF.image continuous_subtype_val
  have hAK : A ⊆ _root_.interior K := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hDψ := hψF.dirac g o hA.isClosed.isOpen_compl
  have hw := hweak ψ A hA hAK hψF
  let f : M → ℝ := fun x => fibrePair4 W g ((signatureComplex4 g o).dirac ψ) x
    (if hx : x ∈ K then u ⟨x,hx⟩ else 0)
  have he (x : U) : tupleInnerAt (g.restrictOpen U) x Φ
      ((signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).dirac Ψ) = f x := by
    rw [← hψ, dirac_restrictOpen]
    obtain ⟨h0,h1,h2,h3,h4⟩ := hΦ x
    simp only [tupleInnerAt, pullbackT, DeRham.pullback_subtype_val_apply,
      h0,h1,h2,h3,h4,
      f, dite_eq_left (interior_subset x.property),fibrePair4, _root_.add_apply,
      ContinuousLinearMap.comp_apply,Whitney.Data.formCovec_apply]
    have hm {k : ℕ} (α β : TangentSpace (𝓡 4) (x : M) [⋀^Fin k]→L[ℝ] ℝ) :
        metricExteriorInnerAt (g.restrictOpen U) x α β = metricExteriorInnerAt g x β α :=
      (metricExteriorInnerAt_restrictOpen g U x α β).trans (metricExteriorInnerAt_symm g x α β)
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hm _ _) (hm _ _))
        (hm _ _)) (hm _ _)) (hm _ _)
  have hz : ∀ x ∉ (U : Set M), f x = 0 := by
    intro x hx
    exact fibrePair_eq_zero_of_vanishes W g _ hDψ (fun hxa => hx (hAK hxa)) _
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  calc
    (∫ x : U, tupleInnerAt (g.restrictOpen U) x Φ
      ((signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).dirac Ψ)
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := U) (g.restrictOpen U)) =
        ∫ x : U, f x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := U) (g.restrictOpen U) :=
      integral_congr_ae (Eventually.of_forall he)
    _ = ∫ x in (U : Set M), f x ∂μM :=
      DifferentialGeometry.Geometry.Measure.integral_restrictOpen g U f
    _ = ∫ x in K, f x ∂μM :=
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.isClosed.measurableSet
        interior_subset (fun x hx => hz x hx.2)).symm
    _ = ∫ x : K, f x ∂μK := (integral_subtype_comap hK.isClosed.measurableSet f).symm
    _ = 0 := by
      convert hw using 1
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [f,dite_eq_left x.property])

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {B : Set (Y × ℝ)} (hB : IsOpen B)
  (hboundary : ∀ y, (y, 0) ∈ B) (hχB : ∀ p ∈ B, χ p = 1)

include hε hsrc hside hfr hc hχV hB hboundary hχB in
/-- Every vector with zero second component in either closed squared APS graph gives a smooth
Dirac solution on the interior. All five coefficients remain tied to the original Whitney
section; no boundary regularity or energy identity is supplied as an additional hypothesis. -/
theorem exists_diracSolutionOnInterior_of_mem_apsGraphClosure
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u, 0) ∈ (apsPlusCore W K g o h oY c χ hχ).topologicalClosure ∨
      (u, 0) ∈ (apsMinusCore W K g o h oY c χ hχ).topologicalClosure) :
    let U : Opens M := ⟨_root_.interior K,isOpen_interior⟩
    ∃ Φ : DifferentialForm (𝓡 4) U 0 × DifferentialForm (𝓡 4) U 1 ×
      DifferentialForm (𝓡 4) U 2 × DifferentialForm (𝓡 4) U 3 × DifferentialForm (𝓡 4) U 4,
      (signatureComplex4 (g.restrictOpen U) (o.restrictOpen U)).dirac Φ = 0 ∧
      ∀ x : U,
        Φ.1 x = W.ρ 0 x (Whitney.FormFibre4.pr₀ (u ⟨x,interior_subset x.property⟩)) ∧
        Φ.2.1 x = W.ρ 1 x (Whitney.FormFibre4.pr₁ (u ⟨x,interior_subset x.property⟩)) ∧
        Φ.2.2.1 x = W.ρ 2 x (Whitney.FormFibre4.pr₂ (u ⟨x,interior_subset x.property⟩)) ∧
        Φ.2.2.2.1 x = W.ρ 3 x (Whitney.FormFibre4.pr₃ (u ⟨x,interior_subset x.property⟩)) ∧
        Φ.2.2.2.2 x = W.ρ 4 x (fibrePr₄ (u ⟨x,interior_subset x.property⟩)) := by
  intro U
  have hfull : (u,0) ∈ (LinearMap.range (squaredSignatureGraph W K g o)).topologicalClosure := by
    rcases hu with hu | hu
    · apply Submodule.topologicalClosure_mono (show apsPlusCore W K g o h oY c χ hχ ≤
        LinearMap.range (squaredSignatureGraph W K g o) from ?_) hu
      rintro _ ⟨Φ,_,rfl⟩
      exact ⟨Φ,rfl⟩
    · apply Submodule.topologicalClosure_mono (show apsMinusCore W K g o h oY c χ hχ ≤
        LinearMap.range (squaredSignatureGraph W K g o) from ?_) hu
      rintro _ ⟨Φ,_,rfl⟩
      exact ⟨Φ,rfl⟩
  obtain ⟨Φ,hΦ⟩ := exists_formTupleOnInterior_of_mem_squaredSignatureGraphClosure W K g o h oY c
    hε hsrc hside hfr χ hχ (fun y => hχB _ (hboundary y)) hc hχV u hfull
  refine ⟨Φ,dirac_eq_zero_of_interior_weak_tests W K g o u Φ hΦ ?_,hΦ⟩
  intro Ψ F hF hFK hΨ
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hb (y : Y) : c (y,0) ∉ F := by
    have hy : c (y,0) ∈ frontier K := by
      rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
      exact ⟨y,rfl⟩
    exact fun hyF => hy.2 (hFK hyF)
  rcases hu with hu | hu
  · exact integral_fibrePair_dirac_eq_zero_of_mem_apsPlusCoreClosure W K g o h oY c
      hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB u hu Ψ hΨ hb
  · exact integral_fibrePair_dirac_eq_zero_of_mem_apsMinusCoreClosure W K g o h oY c
      hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB u hu Ψ hΨ hb

end IndexTheory.Collar

end
