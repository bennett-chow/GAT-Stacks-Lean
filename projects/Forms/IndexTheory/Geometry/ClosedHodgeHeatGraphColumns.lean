import IndexTheory.Geometry.ClosedHodgeHeatCutoffKernels
import IndexTheory.Geometry.ClosedHodgeHeatAPSColumns
import IndexTheory.Geometry.SignatureCutoffAPSGraph
import IndexTheory.Geometry.InteriorHeatPackage

/-! # Actual projected interior heat and residual columns in the APS graph cores -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BoundedContinuousFunction
namespace IndexTheory.A4Geom
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
variable (W : Whitney.Data Euclidean4 M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (ψ ϕ : M → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ)
  (hsource : ∀ z, (z, 0) ∈ c.source) (hboundary : ∀ z, c (z, 0) ∉ tsupport ψ)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

omit [T2Space M] [CompactSpace M] in
private theorem formVec_smul (r : ℝ) (Φ : FormsM) (x : M) :
    formVec4 W (r • Φ) x = r • formVec4 W Φ x := by
  change (W.ι 0 x (r • Φ.1 x), W.ι 1 x (r • Φ.2.1 x), W.ι 2 x (r • Φ.2.2.1 x),
    W.ι 3 x (r • Φ.2.2.2.1 x), W.ι 4 x (r • Φ.2.2.2.2 x)) = _
  exact Prod.ext ((W.ι 0 x).map_smul r _) (Prod.ext ((W.ι 1 x).map_smul r _)
    (Prod.ext ((W.ι 2 x).map_smul r _) (Prod.ext ((W.ι 3 x).map_smul r _)
      ((W.ι 4 x).map_smul r _))))

include hsource hboundary

/-- The source-weighted plus interior heat column and its actual squared Dirac
image form an element of the same smooth APS core. -/
theorem exists_interiorHeatKernel_plus_graph {t : ℝ} (ht : 0 < t)
    (y : K) (b : Whitney.FormFibre4 W.n) :
    ∃ Φ : FormsM, squaredSignatureGraph W K g o Φ ∈ apsPlusCore W K g o h oY c χ hχ ∧
      ∀ x : K,
        formVec4 W Φ x = B08.interiorKernel W (closedHodgeHeatKernels W g o)
          (projPlusW W g o) ψ ϕ K t x y b ∧
        formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x =
          ϕ y • closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x y (projPlusW W g o y b) := by
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projPlusW W g o b
  let H := closedHodgeHeatColumn g o t ht y B
  let Φ := ϕ y • signatureTupleCutoff ψ hψ H
  refine ⟨Φ, ?_, ?_⟩
  · change squaredSignatureGraph W K g o (ϕ y • signatureTupleCutoff ψ hψ H) ∈ _
    rw [map_smul]
    exact (apsPlusCore W K g o h oY c χ hχ).smul_mem (ϕ y)
      (squaredSignatureGraph_closedHodgeHeatColumn_mem_apsPlusCore W K g o h oY c χ hχ
        ψ hψ hsource hboundary t ht y B hB)
  intro x
  constructor
  · change formVec4 W (ϕ y • signatureTupleCutoff ψ hψ H) x = _
    rw [formVec_smul, formVec4_signatureTupleCutoff,
      formVec4_closedHodgeHeatColumn g o t ht y W B x, hBy y, smul_smul]
    rw [mul_comm]
    rfl
  · change formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
      (ϕ y • signatureTupleCutoff ψ hψ H))) x = _
    rw [map_smul, map_smul, formVec_smul,
      ← closedHodgeHeatCutoffLaplacianKernel_apply_form W g o ψ hψ ht x y B, hBy y]

/-- The plus interior residual and its squared Dirac image use the same
source projection, source weight and cutoff commutator. -/
theorem exists_interiorHeatResidual_plus_graph {t : ℝ} (ht : 0 < t)
    (y : K) (b : Whitney.FormFibre4 W.n) :
    ∃ Φ : FormsM, squaredSignatureGraph W K g o Φ ∈ apsPlusCore W K g o h oY c χ hχ ∧
      ∀ x : K,
        formVec4 W Φ x = ϕ y • closedHodgeHeatCutoffResidualKernel W g o ψ hψ t x y
          (projPlusW W g o y b) ∧
        formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x =
          ϕ y • closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ hψ t x y
            (projPlusW W g o y b) := by
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projPlusW W g o b
  let H := closedHodgeHeatColumn g o t ht y B
  have hH : H ∈ (signatureComplex4 g o).plus := by
    rw [StarComplex4.Data.mem_plus] at hB ⊢
    change (signatureComplex4 g o).tau (closedHodgeHeatColumn g o t ht y B) = _
    rw [← closedHodgeHeatColumn_tau, hB]
  let R := (signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
      (signatureTupleCutoff ψ hψ H)) - signatureTupleCutoff ψ hψ
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac H))
  refine ⟨ϕ y • R, ?_, ?_⟩
  · rw [map_smul]
    exact (apsPlusCore W K g o h oY c χ hχ).smul_mem (ϕ y)
      (squaredSignatureGraph_cutoff_commutator_mem_apsPlusCore W K g o h oY c χ hχ
        ψ hψ hsource hboundary H hH)
  intro x
  constructor
  · rw [formVec_smul]
    change ϕ y • formVec4 W
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y B))) -
        signatureTupleCutoff ψ hψ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (closedHodgeHeatColumn g o t ht y B)))) x = _
    rw [← closedHodgeHeatCutoffResidualKernel_apply_form W g o ψ hψ ht x y B, hBy y]
  · rw [map_smul, map_smul, formVec_smul]
    change ϕ y • formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y B))) -
        signatureTupleCutoff ψ hψ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (closedHodgeHeatColumn g o t ht y B)))))) x = _
    rw [← closedHodgeHeatCutoffResidualLaplacianKernel_apply_form W g o ψ hψ ht x y B, hBy y]

/-- The source-weighted minus interior heat column and its actual squared Dirac
image form an element of the same smooth APS core. -/
theorem exists_interiorHeatKernel_minus_graph {t : ℝ} (ht : 0 < t)
    (y : K) (b : Whitney.FormFibre4 W.n) :
    ∃ Φ : FormsM, squaredSignatureGraph W K g o Φ ∈ apsMinusCore W K g o h oY c χ hχ ∧
      ∀ x : K,
        formVec4 W Φ x = B08.interiorKernel W (closedHodgeHeatKernels W g o)
          (projMinusW W g o) ψ ϕ K t x y b ∧
        formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x =
          ϕ y • closedHodgeHeatCutoffLaplacianKernel W g o ψ hψ t x y (projMinusW W g o y b) := by
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projMinusW W g o b
  let H := closedHodgeHeatColumn g o t ht y B
  let Φ := ϕ y • signatureTupleCutoff ψ hψ H
  refine ⟨Φ, ?_, ?_⟩
  · change squaredSignatureGraph W K g o (ϕ y • signatureTupleCutoff ψ hψ H) ∈ _
    rw [map_smul]
    exact (apsMinusCore W K g o h oY c χ hχ).smul_mem (ϕ y)
      (squaredSignatureGraph_closedHodgeHeatColumn_mem_apsMinusCore W K g o h oY c χ hχ
        ψ hψ hsource hboundary t ht y B hB)
  intro x
  constructor
  · change formVec4 W (ϕ y • signatureTupleCutoff ψ hψ H) x = _
    rw [formVec_smul, formVec4_signatureTupleCutoff,
      formVec4_closedHodgeHeatColumn g o t ht y W B x, hBy y, smul_smul]
    rw [mul_comm]
    rfl
  · change formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
      (ϕ y • signatureTupleCutoff ψ hψ H))) x = _
    rw [map_smul, map_smul, formVec_smul,
      ← closedHodgeHeatCutoffLaplacianKernel_apply_form W g o ψ hψ ht x y B, hBy y]

/-- The minus interior residual and its squared Dirac image use the same
source projection, source weight and cutoff commutator. -/
theorem exists_interiorHeatResidual_minus_graph {t : ℝ} (ht : 0 < t)
    (y : K) (b : Whitney.FormFibre4 W.n) :
    ∃ Φ : FormsM, squaredSignatureGraph W K g o Φ ∈ apsMinusCore W K g o h oY c χ hχ ∧
      ∀ x : K,
        formVec4 W Φ x = ϕ y • closedHodgeHeatCutoffResidualKernel W g o ψ hψ t x y
          (projMinusW W g o y b) ∧
        formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ)) x =
          ϕ y • closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ hψ t x y
            (projMinusW W g o y b) := by
  obtain ⟨B, hB, hBy⟩ := exists_formVec4_projMinusW W g o b
  let H := closedHodgeHeatColumn g o t ht y B
  have hH : H ∈ (signatureComplex4 g o).minus := by
    rw [StarComplex4.Data.mem_minus] at hB ⊢
    change (signatureComplex4 g o).tau (closedHodgeHeatColumn g o t ht y B) = _
    rw [← closedHodgeHeatColumn_tau, hB, map_neg]
  let R := (signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
      (signatureTupleCutoff ψ hψ H)) - signatureTupleCutoff ψ hψ
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac H))
  refine ⟨ϕ y • R, ?_, ?_⟩
  · rw [map_smul]
    exact (apsMinusCore W K g o h oY c χ hχ).smul_mem (ϕ y)
      (squaredSignatureGraph_cutoff_commutator_mem_apsMinusCore W K g o h oY c χ hχ
        ψ hψ hsource hboundary H hH)
  intro x
  constructor
  · rw [formVec_smul]
    change ϕ y • formVec4 W
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y B))) -
        signatureTupleCutoff ψ hψ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (closedHodgeHeatColumn g o t ht y B)))) x = _
    rw [← closedHodgeHeatCutoffResidualKernel_apply_form W g o ψ hψ ht x y B, hBy y]
  · rw [map_smul, map_smul, formVec_smul]
    change ϕ y • formVec4 W ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
      ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
        (signatureTupleCutoff ψ hψ (closedHodgeHeatColumn g o t ht y B))) -
        signatureTupleCutoff ψ hψ ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac
          (closedHodgeHeatColumn g o t ht y B)))))) x = _
    rw [← closedHodgeHeatCutoffResidualLaplacianKernel_apply_form W g o ψ hψ ht x y B, hBy y]

end IndexTheory.A4Geom
