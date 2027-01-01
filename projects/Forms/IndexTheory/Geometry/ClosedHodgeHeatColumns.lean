import IndexTheory.Geometry.ClosedHodgeHeatKernels
import IndexTheory.Analysis.TwoFormHeatHodgeStar
import IndexTheory.Geometry.WhitneyChiralRealization
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity

/-! # Smooth columns of the closed Hodge heat kernel

The degreewise scalar, one-form and two-form columns are smooth forms. The other
columns are their conjugates by the actual Hodge stars. Their direct sum commutes
with the signature involution and realizes the specified Whitney block kernel.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
open Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (t : ℝ) (ht : 0 < t) (y : M)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private def zeroColumn : DifferentialForm (𝓡 4) M 0 →ₗ[ℝ] DifferentialForm (𝓡 4) M 0 where
  toFun α := (α y ![]) • DifferentialForm.ofFunction (fun x => heatKernel g t x y)
    (heatKernel_left_contMDiff g ht y)
  map_add' α β := by
    simp only [DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply, add_smul]
  map_smul' r α := by
    simp only [DifferentialForm.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, smul_smul]

private theorem zeroColumn_apply (α : DifferentialForm (𝓡 4) M 0) (x : M) :
    zeroColumn g t ht y α x = heatKernel g t x y • α y := by
  ext v
  change α y ![] * heatKernel g t x y = heatKernel g t x y * α y v
  have hv : v = ![] := Subsingleton.elim _ _
  rw [hv, mul_comm]
  rfl

private def oneColumn : DifferentialForm (𝓡 4) M 1 →ₗ[ℝ] DifferentialForm (𝓡 4) M 1 where
  toFun α := oneFormHeatKernelColumn g o t ht y (α y)
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    simp only [oneFormHeatKernelColumn_apply, DifferentialForm.add_apply, map_add]
  map_smul' r α := by
    apply ContMDiffSection.ext
    intro x
    simp only [oneFormHeatKernelColumn_apply, DifferentialForm.smul_apply, map_smul,
      RingHom.id_apply]

private def twoColumn : DifferentialForm (𝓡 4) M 2 →ₗ[ℝ] DifferentialForm (𝓡 4) M 2 where
  toFun α := twoFormHeatKernelColumn g o t ht y (α y)
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    simp only [twoFormHeatKernelColumn_apply, DifferentialForm.add_apply, map_add]
  map_smul' r α := by
    apply ContMDiffSection.ext
    intro x
    simp only [twoFormHeatKernelColumn_apply, DifferentialForm.smul_apply, map_smul,
      RingHom.id_apply]

private theorem twoColumn_star (α : DifferentialForm (𝓡 4) M 2) :
    twoColumn g o t ht y (metricHodgeStarTwoForm g o α) =
      metricHodgeStarTwoForm g o (twoColumn g o t ht y α) := by
  apply ContMDiffSection.ext
  intro x
  change twoFormHeatKernel g o t ht x y (metricHodgeStarTwoForm g o α y) = _
  rw [← metricHodgeStarTwoFormEndomorphism_apply_section,
    twoFormHeatKernel_hodgeStar]
  exact metricHodgeStarTwoFormEndomorphism_apply_section g o _ x

/-- The smooth full-form column at a positive time and source point. The input is
used only through its value at that source point. -/
def closedHodgeHeatColumn : FormsM →ₗ[ℝ] FormsM :=
  (zeroColumn g t ht y).prodMap ((oneColumn g o t ht y).prodMap
    ((twoColumn g o t ht y).prodMap
      (((metricHodgeStarOneForm g o).toLinearMap.comp
        ((oneColumn g o t ht y).comp (metricHodgeStarOneForm g o).symm.toLinearMap)).prodMap
      ((metricHodgeStarZeroFormEquiv4 g o).toLinearMap.comp
        ((zeroColumn g t ht y).comp (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap)))))

/-- The five smooth components of the full heat column. -/
@[simp]
theorem closedHodgeHeatColumn_apply (Φ : FormsM) :
    closedHodgeHeatColumn g o t ht y Φ =
      ((Φ.1 y ![]) • DifferentialForm.ofFunction (fun x => heatKernel g t x y)
          (heatKernel_left_contMDiff g ht y),
        oneFormHeatKernelColumn g o t ht y (Φ.2.1 y),
        twoFormHeatKernelColumn g o t ht y (Φ.2.2.1 y),
        metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y
          ((metricHodgeStarOneForm g o).symm Φ.2.2.2.1 y)),
        metricHodgeStarZeroForm4 g o
          ((metricHodgeStarFourForm g o Φ.2.2.2.2 y ![]) •
            DifferentialForm.ofFunction (fun x => heatKernel g t x y)
              (heatKernel_left_contMDiff g ht y))) := rfl

/-- Closed heat columns commute with the signature involution, including the odd
Hodge-star inverse signs. -/
theorem closedHodgeHeatColumn_tau (Φ : FormsM) :
    closedHodgeHeatColumn g o t ht y ((signatureComplex4 g o).tau Φ) =
      (signatureComplex4 g o).tau (closedHodgeHeatColumn g o t ht y Φ) := by
  change (zeroColumn g t ht y (-metricHodgeStarFourForm g o Φ.2.2.2.2),
    oneColumn g o t ht y (metricHodgeStarThreeForm g o Φ.2.2.2.1),
    twoColumn g o t ht y (metricHodgeStarTwoForm g o Φ.2.2.1),
    metricHodgeStarOneForm g o (oneColumn g o t ht y
      ((metricHodgeStarOneForm g o).symm (-metricHodgeStarOneForm g o Φ.2.1))),
    metricHodgeStarZeroForm4 g o (zeroColumn g t ht y
      (metricHodgeStarFourForm g o (-metricHodgeStarZeroForm4 g o Φ.1)))) =
    (-metricHodgeStarFourForm g o (metricHodgeStarZeroForm4 g o
      (zeroColumn g t ht y (metricHodgeStarFourForm g o Φ.2.2.2.2))),
    metricHodgeStarThreeForm g o (metricHodgeStarOneForm g o (oneColumn g o t ht y
      ((metricHodgeStarOneForm g o).symm Φ.2.2.2.1))),
    metricHodgeStarTwoForm g o (twoColumn g o t ht y Φ.2.2.1),
    -metricHodgeStarOneForm g o (oneColumn g o t ht y Φ.2.1),
    -metricHodgeStarZeroForm4 g o (zeroColumn g t ht y Φ.1))
  simp only [map_neg, metricHodgeStarFourForm_zeroForm4, metricHodgeStarThreeForm_oneForm,
    LinearEquiv.symm_apply_apply, metricHodgeStarOneForm_symm_apply, neg_neg,
    twoColumn_star]

private theorem threeColumn_apply (W : Whitney.Data Euclidean4 M)
    (α : DifferentialForm (𝓡 4) M 3) (x : M) :
    metricHodgeStarOneForm g o (oneColumn g o t ht y
      ((metricHodgeStarOneForm g o).symm α)) x =
      (closedHodgeHeatKernels W g o).G₃ t x y (α y) := by
  rw [closedHodgeHeatKernels_three W g o ht]
  have hi := W.opFibre_apply_form (metricHodgeStarOneForm g o).symm.toLinearMap
    (by
      intro α β z hz
      change (-metricHodgeStarThreeForm g o α) z = (-metricHodgeStarThreeForm g o β) z
      rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply,
        metricHodgeStarThreeForm_pointwise g o α β z hz]) α y
  have ho := W.opFibre_apply_form (metricHodgeStarOneForm g o).toLinearMap
    (metricHodgeStarOneForm_pointwise g o)
    (oneColumn g o t ht y ((metricHodgeStarOneForm g o).symm α)) x
  exact ho.symm.trans (congrArg (fun v => W.opFibre
    (metricHodgeStarOneForm g o).toLinearMap x (oneFormHeatKernel g o t ht x y v)) hi.symm)

private theorem fourColumn_apply (W : Whitney.Data Euclidean4 M)
    (α : DifferentialForm (𝓡 4) M 4) (x : M) :
    metricHodgeStarZeroForm4 g o (zeroColumn g t ht y (metricHodgeStarFourForm g o α)) x =
      (closedHodgeHeatKernels W g o).G₄ t x y (α y) := by
  rw [closedHodgeHeatKernels_four W g o ht]
  have hi := W.opFibre_apply_form (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap
    (metricHodgeStarFourForm_pointwise g o) α y
  have ho := W.opFibre_apply_form (metricHodgeStarZeroFormEquiv4 g o).toLinearMap
    (metricHodgeStarZeroForm4_pointwise g o)
    (zeroColumn g t ht y (metricHodgeStarFourForm g o α)) x
  refine ho.symm.trans ?_
  apply congrArg (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
  exact (zeroColumn_apply g t ht y (metricHodgeStarFourForm g o α) x).trans
    (congrArg (fun v => heatKernel g t x y • v) hi.symm)

/-- The smooth column evaluates to the actual five-degree Whitney heat kernel,
with the original source value and the same metric and orientation. -/
theorem formVec4_closedHodgeHeatColumn (W : Whitney.Data Euclidean4 M)
    (Φ : FormsM) (x : M) :
    Collar.formVec4 W (closedHodgeHeatColumn g o t ht y Φ) x =
      (closedHodgeHeatKernels W g o).block W t x y (Collar.formVec4 W Φ y) := by
  have hr {k : ℕ} (G : (Euclidean4 [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (Euclidean4 [⋀^Fin k]→L[ℝ] ℝ)) (α : DifferentialForm (𝓡 4) M k) :
      W.ι k x (G (α y)) = W.ι k x (G (W.ρ k y (W.ι k y (α y)))) :=
    congrArg (fun v => W.ι k x (G v)) (W.ρ_ι k y (α y)).symm
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact (congrArg (W.ι 0 x)
      ((zeroColumn_apply g t ht y Φ.1 x).trans
        (congrArg (fun L => L (Φ.1 y)) (closedHodgeHeatKernels_zero W g o ht x y).symm))).trans
      (hr ((closedHodgeHeatKernels W g o).G₀ t x y) Φ.1)
  · exact (congrArg (fun L => W.ι 1 x (L (Φ.2.1 y)))
      (closedHodgeHeatKernels_one W g o ht x y).symm).trans
      (hr ((closedHodgeHeatKernels W g o).G₁ t x y) Φ.2.1)
  · exact (congrArg (fun L => W.ι 2 x (L (Φ.2.2.1 y)))
      (closedHodgeHeatKernels_two W g o ht x y).symm).trans
      (hr ((closedHodgeHeatKernels W g o).G₂ t x y) Φ.2.2.1)
  · exact (congrArg (W.ι 3 x) (threeColumn_apply g o t ht y W Φ.2.2.2.1 x)).trans
      (hr ((closedHodgeHeatKernels W g o).G₃ t x y) Φ.2.2.2.1)
  · exact (congrArg (W.ι 4 x) (fourColumn_apply g o t ht y W Φ.2.2.2.2 x)).trans
      (hr ((closedHodgeHeatKernels W g o).G₄ t x y) Φ.2.2.2.2)

end IndexTheory.A4Geom
