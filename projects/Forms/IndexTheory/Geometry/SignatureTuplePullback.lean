import IndexTheory.Geometry.SignatureInvolutionNaturality
import IndexTheory.DeRham.DeRhamStarShaped

/-! # Signature operators under oriented local isometries -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [BoundarylessManifold IN N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]
  (gN : SmoothRiemannianMetric IN N) (gM : SmoothRiemannianMetric IM M)
  (oN : ManifoldOrientation IN N 4) (oM : ManifoldOrientation IM M 4)
  (φ : N → M) (hφ : IsLocalDiffeomorph IN IM ∞ φ)
  (hi : ∀ x v w, gM.inner (φ x) (mfderiv IN IM φ x v) (mfderiv IN IM φ x w) = gN.inner x v w)
  (ho : ∀ x, Orientation.map (Fin 4)
    ((hφ x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (oN.orientation x) = oM.orientation (φ x))
local notation "FormsM" => DifferentialForm IM M 0 × DifferentialForm IM M 1 ×
  DifferentialForm IM M 2 × DifferentialForm IM M 3 × DifferentialForm IM M 4

include hi ho in
/-- The full signature Dirac operator commutes with an oriented smooth local isometry. -/
theorem dirac_pullbackT (Φ : FormsM) :
    (signatureComplex4 gN oN).dirac (pullbackT φ hφ.contMDiff Φ) =
      pullbackT φ hφ.contMDiff ((signatureComplex4 gM oM).dirac Φ) := by
  let L : ∀ x : N, TangentSpace IN x ≃L[ℝ] TangentSpace IM (φ x) :=
    fun x => (hφ x).mfderivToContinuousLinearEquiv (by simp)
  have hL : ∀ x v, L x v = mfderiv IN IM φ x v := fun _ _ => rfl
  have h (x : N) := mapPullAt_dirac
    (w := pullbackT φ hφ.contMDiff Φ) (α := Φ) (gN := gN) (gM := gM) (oN := oN) (oM := oM)
    hφ.contMDiff hL isOpen_univ (fun x _ => hi x) (fun x _ => ho x)
    (fun x _ => ⟨mapPullAt_pullback hφ.contMDiff hL Φ.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.2.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.2.2.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.2.2.2 x⟩) (mem_univ x)
  have he {k : ℕ} {α : DifferentialForm IN N k} {β : DifferentialForm IM M k}
      (hh : ∀ x, MapPullAt φ L α β x) : α = DifferentialForm.pullback φ hφ.contMDiff β :=
    ContMDiffSection.ext fun x => (hh x).trans (mapPullAt_pullback hφ.contMDiff hL β x).symm
  exact Prod.ext (he fun x => (h x).1) (Prod.ext (he fun x => (h x).2.1)
    (Prod.ext (he fun x => (h x).2.2.1)
      (Prod.ext (he fun x => (h x).2.2.2.1) (he fun x => (h x).2.2.2.2))))

include hi ho in
/-- The signature involution commutes with an oriented smooth local isometry. -/
theorem tau_pullbackT (Φ : FormsM) :
    (signatureComplex4 gN oN).tau (pullbackT φ hφ.contMDiff Φ) =
      pullbackT φ hφ.contMDiff ((signatureComplex4 gM oM).tau Φ) := by
  let L : ∀ x : N, TangentSpace IN x ≃L[ℝ] TangentSpace IM (φ x) :=
    fun x => (hφ x).mfderivToContinuousLinearEquiv (by simp)
  have hL : ∀ x v, L x v = mfderiv IN IM φ x v := fun _ _ => rfl
  have h (x : N) := mapPullAt_tau (φ := φ) (L := L)
    (w := pullbackT φ hφ.contMDiff Φ) (α := Φ) (gN := gN) (gM := gM) (oN := oN) (oM := oM)
    (hi x) (ho x) (show MapPullAt φ L _ _ x ∧ MapPullAt φ L _ _ x ∧
      MapPullAt φ L _ _ x ∧ MapPullAt φ L _ _ x ∧ MapPullAt φ L _ _ x from
      ⟨mapPullAt_pullback hφ.contMDiff hL Φ.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.2.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.2.2.1 x,
      mapPullAt_pullback hφ.contMDiff hL Φ.2.2.2.2 x⟩)
  have he {k : ℕ} {α : DifferentialForm IN N k} {β : DifferentialForm IM M k}
      (hh : ∀ x, MapPullAt φ L α β x) : α = DifferentialForm.pullback φ hφ.contMDiff β :=
    ContMDiffSection.ext fun x => (hh x).trans (mapPullAt_pullback hφ.contMDiff hL β x).symm
  exact Prod.ext (he fun x => (h x).1) (Prod.ext (he fun x => (h x).2.1)
    (Prod.ext (he fun x => (h x).2.2.1)
      (Prod.ext (he fun x => (h x).2.2.2.1) (he fun x => (h x).2.2.2.2))))

end IndexTheory
end

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
local notation "FormsM" => DifferentialForm IM M 0 × DifferentialForm IM M 1 ×
  DifferentialForm IM M 2 × DifferentialForm IM M 3 × DifferentialForm IM M 4
local notation "FormsN" => DifferentialForm IN N 0 × DifferentialForm IN N 1 ×
  DifferentialForm IN N 2 × DifferentialForm IN N 3 × DifferentialForm IN N 4

/-- Pullback of full form tuples along a diffeomorphism, bundled with linearity and its inverse. -/
def pullbackTLinearEquiv (F : N ≃ₘ⟮IN, IM⟯ M) : FormsM ≃ₗ[ℝ] FormsN where
  toLinearMap := (DifferentialForm.pullbackLinearMap F F.contMDiff 0).prodMap
    ((DifferentialForm.pullbackLinearMap F F.contMDiff 1).prodMap
      ((DifferentialForm.pullbackLinearMap F F.contMDiff 2).prodMap
        ((DifferentialForm.pullbackLinearMap F F.contMDiff 3).prodMap
          (DifferentialForm.pullbackLinearMap F F.contMDiff 4))))
  invFun := pullbackT F.symm F.symm.contMDiff
  left_inv Φ := by
    change (DifferentialForm.pullback F.symm F.symm.contMDiff
      (DifferentialForm.pullback F F.contMDiff Φ.1),
      DifferentialForm.pullback F.symm F.symm.contMDiff
      (DifferentialForm.pullback F F.contMDiff Φ.2.1),
      DifferentialForm.pullback F.symm F.symm.contMDiff
      (DifferentialForm.pullback F F.contMDiff Φ.2.2.1),
      DifferentialForm.pullback F.symm F.symm.contMDiff
      (DifferentialForm.pullback F F.contMDiff Φ.2.2.2.1),
      DifferentialForm.pullback F.symm F.symm.contMDiff
      (DifferentialForm.pullback F F.contMDiff Φ.2.2.2.2)) = Φ
    simp only [DeRham.pullback_diffeomorph_symm_pullback]
  right_inv Φ := by
    change (DifferentialForm.pullback F F.contMDiff
      (DifferentialForm.pullback F.symm F.symm.contMDiff Φ.1),
      DifferentialForm.pullback F F.contMDiff
      (DifferentialForm.pullback F.symm F.symm.contMDiff Φ.2.1),
      DifferentialForm.pullback F F.contMDiff
      (DifferentialForm.pullback F.symm F.symm.contMDiff Φ.2.2.1),
      DifferentialForm.pullback F F.contMDiff
      (DifferentialForm.pullback F.symm F.symm.contMDiff Φ.2.2.2.1),
      DifferentialForm.pullback F F.contMDiff
      (DifferentialForm.pullback F.symm F.symm.contMDiff Φ.2.2.2.2)) = Φ
    simp only [DeRham.pullback_diffeomorph_pullback_symm]

@[simp] theorem pullbackTLinearEquiv_apply (F : N ≃ₘ⟮IN, IM⟯ M) (Φ : FormsM) :
    pullbackTLinearEquiv F Φ = pullbackT F F.contMDiff Φ := rfl

@[simp] theorem pullbackTLinearEquiv_symm_apply (F : N ≃ₘ⟮IN, IM⟯ M) (Φ : FormsN) :
    (pullbackTLinearEquiv F).symm Φ = pullbackT F.symm F.symm.contMDiff Φ := rfl

end IndexTheory
end
