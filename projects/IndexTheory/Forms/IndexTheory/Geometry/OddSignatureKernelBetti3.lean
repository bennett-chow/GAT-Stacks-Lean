import IndexTheory.Geometry.EtaEven3
import IndexTheory.Analysis.HodgeLaplacianTwoFormGreen
import IndexTheory.Analysis.TwoFormCurvatureGreenRegularity
import IndexTheory.Topology.DeRhamClass
import IndexTheory.DeRham.DeRhamStarShaped
import IndexTheory.DeRham.SingularCohomologyNaturality

/-!
# Harmonic forms and the kernel of the odd signature operator in dimension three

On a closed oriented Riemannian three-manifold, the smooth Green operator and harmonic projection
of the two-form chain realize the differential Hodge Laplacian `Δ₂ = dδ + δd`; this gives the Hodge
theorem in degree two (`ker Δ₂ ≅ H²_dR`), and `ker Δ₀ ≅ H⁰_dR` holds since harmonic functions are
closed. As `ker B = ker Δ₀ × ker Δ₂`, the kernel dimension `h = kernelDimEven g o` of the even-form
odd signature operator is `dim H⁰_dR + dim H²_dR`, i.e. the real singular Betti numbers `b₀ + b₂`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Module.End
open scoped Manifold ContDiff BigOperators RealInnerProductSpace
open IndexTheory.Analysis

namespace IndexTheory

/-! ### The `L²` Hodge realization on smooth two-forms of a three-manifold -/

section HodgeGreen3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- On a closed oriented Riemannian three-manifold, every smooth two-form lies in the domain of
the self-adjoint `L²` Hodge realization. -/
theorem smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    smoothFormToAlternatingL2 g 2 α ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  exact ⟨smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o α +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α),
    twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α⟩

/-- On smooth two-forms of a closed oriented Riemannian three-manifold, the `L²` Hodge
realization is the differential Hodge Laplacian `dδ + δd`. -/
theorem hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2_three
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    hodgeLaplacianTwoFormL2 g
        ⟨smoothFormToAlternatingL2 g 2 α,
          smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o α⟩ =
      smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o α) := by
  let f := smoothFormToAlternatingL2 g 2 (metricHodgeLaplacian3Two g o α +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)
  have hcore : twoFormCurvatureShiftedResolvent g f = smoothFormToAlternatingL2 g 2 α :=
    twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α
  have h := hodgeLaplacianTwoFormL2_apply_resolvent g f
  have harg :
      (⟨twoFormCurvatureShiftedResolvent g f,
        by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨f, rfl⟩⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨smoothFormToAlternatingL2 g 2 α,
        smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o α⟩ :=
    Subtype.ext hcore
  rw [harg, hcore] at h
  rw [h]
  simp only [f, map_add, map_smul, add_sub_cancel_right]

private theorem eta_hodge_zero_of_projection_realization3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α β : DifferentialForm I M 2)
    (hβ : smoothFormToAlternatingL2 g 2 β =
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
          (smoothFormToAlternatingL2 g 2 α)) :
    metricHodgeLaplacian3Two g o β = 0 := by
  have hmem : smoothFormToAlternatingL2 g 2 β ∈ (hodgeLaplacianTwoFormL2 g).ker := by
    rw [hodgeLaplacianTwoFormL2_ker, hβ]
    exact Submodule.starProjection_apply_mem _ _
  have hz := (LinearPMap.coe_mem_ker_iff (f := hodgeLaplacianTwoFormL2 g)
    (x := ⟨smoothFormToAlternatingL2 g 2 β,
      smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o β⟩)).mp hmem
  apply smoothFormToAlternatingL2_injective g 2
  rw [map_zero, ← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2_three g o β]
  exact hz

private theorem eta_hodge_green_of_realizations3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α β η : DifferentialForm I M 2)
    (hβ : smoothFormToAlternatingL2 g 2 β =
      twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α))
    (hη : smoothFormToAlternatingL2 g 2 η =
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
          (smoothFormToAlternatingL2 g 2 α)) :
    metricHodgeLaplacian3Two g o β = α - η := by
  have harg :
      (⟨smoothFormToAlternatingL2 g 2 β,
        smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain3 g o β⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α),
        twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g
          (smoothFormToAlternatingL2 g 2 α)⟩ := Subtype.ext hβ
  apply smoothFormToAlternatingL2_injective g 2
  rw [map_sub, hη, ← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2_three g o β, harg]
  exact hodgeLaplacianTwoFormL2_twoFormCurvatureGreen g _

/-- The canonical smooth kernel projection takes values in the actual harmonic
space of the differential Hodge Laplacian. -/
theorem metricHodgeLaplacian3Two_smoothProjection
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacian3Two g o (smoothTwoFormCurvatureKernelProjection g α) = 0 :=
  eta_hodge_zero_of_projection_realization3 g o α _
    (smoothTwoFormCurvatureKernelProjection_toL2 g α)

/-- The actual smooth Hodge Laplacian composed with Green is the complement of
its canonical harmonic projection. -/
theorem metricHodgeLaplacian3Two_smoothGreen
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacian3Two g o (smoothTwoFormCurvatureGreen g α) =
      α - smoothTwoFormCurvatureKernelProjection g α :=
  eta_hodge_green_of_realizations3 g o α _ _
    (smoothTwoFormCurvatureGreen_toL2 g α)
    (smoothTwoFormCurvatureKernelProjection_toL2 g α)


end HodgeGreen3

/-! ### Harmonic representatives: `ker Δ₂ ≅ H²_dR` and `ker Δ₀ ≅ H⁰_dR` in dimension three -/

section HarmonicDeRham3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private def eta_harmonicTwoFormToClosed3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (metricHodgeLaplacian3Two g o).ker →ₗ[ℝ]
      (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker :=
  (metricHodgeLaplacian3Two g o).ker.subtype.codRestrict _ (fun α =>
    ((metricHodgeLaplacian3Two_eq_zero_iff g o α).mp α.property).1)

/-- The de Rham class of a harmonic two-form on a closed oriented Riemannian three-manifold. -/
def harmonicTwoFormToDeRham3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (metricHodgeLaplacian3Two g o).ker →ₗ[ℝ] deRhamCohomology (IM := I) (M := M) 2 :=
  (closedFormToDeRham 2).comp (eta_harmonicTwoFormToClosed3 g o)

/-- Harmonic two-forms with the same de Rham class are equal. -/
theorem harmonicTwoFormToDeRham3_injective
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    Function.Injective (harmonicTwoFormToDeRham3 g o) := by
  intro α β h
  obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff 1
    (eta_harmonicTwoFormToClosed3 g o α) (eta_harmonicTwoFormToClosed3 g o β)).mp h
  have ha := ((metricHodgeLaplacian3Two_eq_zero_iff g o α).mp α.property).2
  have hb := ((metricHodgeLaplacian3Two_eq_zero_iff g o β).mp β.property).2
  have hδ : metricCodifferential3Two g o
      ((α : DifferentialForm I M 2) - (β : DifferentialForm I M 2)) = 0 := by
    rw [map_sub, ha, hb, sub_self]
  have hi := metricCodifferential3Two_formalAdjoint g o γ
    ((α : DifferentialForm I M 2) - (β : DifferentialForm I M 2))
  change exteriorDerivative γ = (α : DifferentialForm I M 2) - (β : DifferentialForm I M 2) at hγ
  rw [hγ, hδ, metricFormL2Inner_zero_right] at hi
  exact Subtype.ext (sub_eq_zero.mp
    ((metricFormL2Inner_self_eq_zero g
      ((α : DifferentialForm I M 2) - (β : DifferentialForm I M 2))).mp hi))

private theorem eta_closed_twoForm_coexactGreen_eq_zero3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (hα : exteriorDerivative α = 0) :
    metricCodifferential3Three g o
      (exteriorDerivative (smoothTwoFormCurvatureGreen g α)) = 0 := by
  let u := smoothTwoFormCurvatureGreen g α
  let h := smoothTwoFormCurvatureKernelProjection g α
  let e := exteriorDerivative (metricCodifferential3Two g o u)
  let c := metricCodifferential3Three g o (exteriorDerivative u)
  have hh : exteriorDerivative h = 0 :=
    ((metricHodgeLaplacian3Two_eq_zero_iff g o h).mp
      (metricHodgeLaplacian3Two_smoothProjection g o α)).1
  have hc : metricFormL2Inner g α c = 0 := by
    rw [← metricCodifferential3Three_formalAdjoint, hα, metricFormL2Inner_zero_left]
  have hhc : metricFormL2Inner g h c = 0 := by
    rw [← metricCodifferential3Three_formalAdjoint, hh, metricFormL2Inner_zero_left]
  have hec : metricFormL2Inner g e c = 0 := by
    rw [← metricCodifferential3Three_formalAdjoint, exteriorDerivative_sq,
      metricFormL2Inner_zero_left]
  have hsum : α = h + e + c := by
    have hd := metricHodgeLaplacian3Two_smoothGreen g o α
    rw [metricHodgeLaplacian3Two_apply] at hd
    change e + c = α - h at hd
    calc
      α = e + c + h := (eq_sub_iff_add_eq.mp hd).symm
      _ = h + e + c := by abel
  rw [hsum, metricFormL2Inner_add_left, metricFormL2Inner_add_left,
    hhc, hec, zero_add, zero_add] at hc
  exact (metricFormL2Inner_self_eq_zero g c).mp hc

/-- A closed two-form differs from its harmonic projection by an exact form. -/
theorem closed_twoForm_sub_projection_eq_exteriorDerivative3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (hα : exteriorDerivative α = 0) :
    α - smoothTwoFormCurvatureKernelProjection g α =
      exteriorDerivative (metricCodifferential3Two g o (smoothTwoFormCurvatureGreen g α)) := by
  have hd := metricHodgeLaplacian3Two_smoothGreen g o α
  rw [metricHodgeLaplacian3Two_apply,
    eta_closed_twoForm_coexactGreen_eq_zero3 g o α hα, add_zero] at hd
  exact hd.symm

/-- Every second de Rham class of a closed oriented Riemannian three-manifold has a harmonic
representative. -/
theorem harmonicTwoFormToDeRham3_surjective
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    Function.Surjective (harmonicTwoFormToDeRham3 g o) := by
  intro η
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 η
  let h : (metricHodgeLaplacian3Two g o).ker :=
    ⟨smoothTwoFormCurvatureKernelProjection g α,
      metricHodgeLaplacian3Two_smoothProjection g o α⟩
  refine ⟨h, ?_⟩
  apply Eq.symm
  apply (closedFormToDeRham_eq_iff 1 _ _).mpr
  refine ⟨metricCodifferential3Two g o (smoothTwoFormCurvatureGreen g α), ?_⟩
  exact (closed_twoForm_sub_projection_eq_exteriorDerivative3 g o α α.property).symm

/-- **Hodge theorem in degree two (dimension three):** harmonic two-forms are the second de Rham
cohomology. -/
def harmonicTwoFormDeRhamEquiv3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (metricHodgeLaplacian3Two g o).ker ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := M) 2 :=
  LinearEquiv.ofBijective (harmonicTwoFormToDeRham3 g o)
    ⟨harmonicTwoFormToDeRham3_injective g o, harmonicTwoFormToDeRham3_surjective g o⟩

/-- Harmonic functions are exactly the closed functions. -/
theorem ker_metricHodgeLaplacian3Zero_eq
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    LinearMap.ker (metricHodgeLaplacian3Zero g o) =
      LinearMap.ker (exteriorDerivativeLinearMap (IM := I) (M := M) 0) := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker, metricHodgeLaplacian3Zero_eq_zero_iff]
  rfl

/-- **Hodge theorem in degree zero (dimension three):** harmonic functions are the zeroth de Rham
cohomology. -/
def harmonicZeroFormDeRhamEquiv3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (metricHodgeLaplacian3Zero g o).ker ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := M) 0 :=
  (LinearEquiv.ofEq _ _ (ker_metricHodgeLaplacian3Zero_eq g o)).trans
    DeRham.deRhamCohomologyZeroEquivClosed.symm

end HarmonicDeRham3

/-! ### `h = b₀ + b₂` for the kernel of `B` -/

section KernelDimension
open IndexTheory.SpectralEta Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private def eta_submoduleProdEquiv {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (p : Submodule ℝ A) (q : Submodule ℝ B) :
    p.prod q ≃ₗ[ℝ] p × q where
  toFun u := (⟨u.1.1, (Submodule.mem_prod.mp u.2).1⟩, ⟨u.1.2, (Submodule.mem_prod.mp u.2).2⟩)
  invFun v := ⟨(v.1, v.2), Submodule.mem_prod.mpr ⟨v.1.2, v.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem eta_evenSig_symm3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    inner ℝ (evenFormToL2 g (evenSignatureOperator3 g o u)) (evenFormToL2 g v) =
      inner ℝ (evenFormToL2 g u) (evenFormToL2 g (evenSignatureOperator3 g o v)) := by
  rw [inner_evenFormToL2, inner_evenFormToL2]
  exact evenSignatureOperator3_symmetric g o u v

/-- `ker B` is finite-dimensional, of dimension `kernelDimEven`. -/
theorem kernelDimEven_eq_finrank (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    FiniteDimensional ℝ (LinearMap.ker (evenSignatureOperator3 g o)) ∧
      kernelDimEven g o = finrank ℝ (LinearMap.ker (evenSignatureOperator3 g o)) := by
  have hspec := evenSigEigenvalue_spec g o
  have h := finrank_eigen_eq_card (evenFormToL2 g) (evenFormToL2_injective g)
    (evenSignatureOperator3 g o) (eta_evenSig_symm3 g o) (evenSigBasis g o)
    (evenSigForm g o) (evenSigEigenvalue g o) hspec.1 hspec.2.1 0
    (evenSigEigenvalue_fiber_finite g o 0)
  rw [zero_smul, sub_zero] at h
  refine ⟨h.1, ?_⟩
  rw [kernelDimEven, spectralKernelDim, h.2]
  rfl

/-- **`h = b₀ + b₂` (de Rham form).** On a closed oriented Riemannian three-manifold the kernel
dimension of the even-form odd signature operator is `dim H⁰_dR + dim H²_dR`. -/
theorem kernelDimEven_eq_finrank_deRham (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    kernelDimEven g o = finrank ℝ (deRhamCohomology (IM := I) (M := M) 0) +
      finrank ℝ (deRhamCohomology (IM := I) (M := M) 2) := by
  obtain ⟨hfd, hk⟩ := kernelDimEven_eq_finrank g o
  let e := (LinearEquiv.ofEq _ _ (ker_evenSignatureOperator3 g o)).trans
    (eta_submoduleProdEquiv (LinearMap.ker (metricHodgeLaplacian3Zero g o))
      (LinearMap.ker (metricHodgeLaplacian3Two g o)))
  have hfin : Module.Finite ℝ (LinearMap.ker (metricHodgeLaplacian3Zero g o) ×
      LinearMap.ker (metricHodgeLaplacian3Two g o)) := Module.Finite.equiv e
  have h0 : Module.Finite ℝ (LinearMap.ker (metricHodgeLaplacian3Zero g o)) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ _ (LinearMap.ker (metricHodgeLaplacian3Two g o)))
      LinearMap.fst_surjective
  have h2 : Module.Finite ℝ (LinearMap.ker (metricHodgeLaplacian3Two g o)) :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (LinearMap.ker (metricHodgeLaplacian3Zero g o)) _)
      LinearMap.snd_surjective
  rw [hk, e.finrank_eq, Module.finrank_prod, (harmonicZeroFormDeRhamEquiv3 g o).finrank_eq,
    (harmonicTwoFormDeRhamEquiv3 g o).finrank_eq]

end KernelDimension

/-- **`h = b₀ + b₂` (singular form).** On a closed oriented Riemannian three-manifold the kernel
dimension of the even-form odd signature operator is the sum of the real singular Betti numbers
`b₀ + b₂`. -/
theorem kernelDimEven_eq_singularBetti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    kernelDimEven g o =
      Module.finrank ℝ (DeRham.ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 0) +
        Module.finrank ℝ (DeRham.ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) 2) := by
  rw [kernelDimEven_eq_finrank_deRham, (DeRham.deRhamSingularEquiv I 0).finrank_eq,
    (DeRham.deRhamSingularEquiv I 2).finrank_eq]

end IndexTheory
