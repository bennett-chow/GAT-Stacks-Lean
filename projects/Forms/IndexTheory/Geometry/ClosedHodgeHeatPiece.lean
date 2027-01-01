import IndexTheory.Analysis.HeatPieceTimeExtension
import IndexTheory.Analysis.VolterraColumnDerivative
import IndexTheory.Geometry.ClosedHodgeHeatCutoffContinuity
import IndexTheory.Geometry.ClosedHodgeHeatCutoffDerivative
import IndexTheory.Geometry.ClosedHodgeHeatResidualBound
import IndexTheory.Geometry.ClosedHodgeHeatWeightedBound
import IndexTheory.Geometry.ClosedHodgeHeatGraphColumns
import IndexTheory.Geometry.ClosedHodgeHeatWeightedInitial
import IndexTheory.Geometry.ClosedHodgeHeatGreen
import IndexTheory.Geometry.ClosedHodgeHeatResidualSupport
import IndexTheory.Geometry.ClosedHodgeHeatProjectedSymmetry
import IndexTheory.Geometry.WhitneyChiralContinuity

/-! # Actual closed-heat interior summands on the squared APS cores -/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BoundedContinuousFunction
namespace IndexTheory.A4Geom
open Collar

private theorem weighted_kernel_continuous {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set X)
    {Q : ℝ → X → X → V →L[ℝ] V} {Pr : X → V →L[ℝ] V} {ϕ : X → ℝ}
    (hQ : ContinuousOn (fun q : ℝ × X × X => Q q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hPr : Continuous Pr) (hϕ : Continuous ϕ) :
    ContinuousOn (fun q : ℝ × K × K => ϕ q.2.2 • (Q q.1 q.2.1 q.2.2).comp (Pr q.2.2))
      (Ioi 0 ×ˢ univ) := by
  have hm : Continuous (fun q : ℝ × K × K => (q.1,(q.2.1 : X),(q.2.2 : X))) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd))
  have hq : ContinuousOn (fun q : ℝ × K × K => Q q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) :=
    hQ.comp hm.continuousOn (fun q hq => ⟨hq.1,mem_univ _⟩)
  exact (hϕ.comp (continuous_subtype_val.comp continuous_snd.snd)).continuousOn.smul
    (hq.clm_comp (hPr.comp (continuous_subtype_val.comp continuous_snd.snd)).continuousOn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev interiorTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [interiorTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [interiorTangentContinuity (M := M)] in
private theorem interior_kernel_continuous (K : Set M)
    (ξ ζ : C^∞⟮(𝓡 4), M; ℝ⟯)
    {Pr : M → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n} (hPr : Continuous Pr) :
    ContinuousOn (fun q : ℝ × K × K => B08.interiorKernel W (closedHodgeHeatKernels W g o)
      Pr ξ ζ K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hξ : Continuous (fun q : ℝ × M × M => ξ q.2.1) :=
    ξ.contMDiff.continuous.comp continuous_snd.fst
  have H := weighted_kernel_continuous K
    (Q := fun t x y => ξ x • (closedHodgeHeatKernels W g o).block W t x y)
    (hξ.continuousOn.smul (continuousOn_closedHodgeHeatKernels_block W g o)) hPr ζ.contMDiff.continuous
  simpa only [B08.interiorKernel,ContinuousLinearMap.smul_comp,smul_smul,mul_comm] using H

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g

private theorem weighted_residual_bound (hEnorm : IsMetricNorm g)
    (K : Set M) [CompactSpace K] (ψ : C^∞⟮(𝓡 4), M; ℝ⟯) {ϕ : M → ℝ}
    (hϕ : Continuous ϕ) {Pr : M → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n}
    (hPr : Continuous Pr) {A : Set M} (hA : IsClosed A) (hAϕ : Disjoint A (tsupport ϕ))
    (hψA : ∀ x ∉ A, ∃ a : ℝ, ∀ᶠ z in 𝓝 x, ψ z = a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : K,
      ‖ϕ y • (closedHodgeHeatCutoffResidualKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)‖ ≤ C * t ∧
      ‖ϕ y • (closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)‖ ≤ C * t := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨C,hC,H⟩ := exists_closedHodgeHeatCutoffResidualKernel_bound W g o hEnorm ψ
    hA (isClosed_tsupport ϕ) hAϕ hψA 1
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hϕ.continuousOn
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hPr.continuousOn
  refine ⟨max B 0 * C * max D 0,by positivity,fun t ht x y => ?_⟩
  by_cases hz : ϕ y = 0
  · simp only [hz,zero_smul,norm_zero]
    constructor <;> exact mul_nonneg
      (mul_nonneg (mul_nonneg (le_max_right _ _) hC) (le_max_right _ _)) ht.1.le
  have hy : (y : M) ∈ tsupport ϕ := subset_tsupport _ hz
  have hb {L : Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n} (hL : ‖L‖ ≤ C * t) :
      ‖ϕ y • L.comp (Pr y)‖ ≤ (max B 0 * C * max D 0) * t := by
    rw [norm_smul]
    calc
      _ ≤ max B 0 * (C * t * max D 0) :=
        mul_le_mul ((hB y y.property).trans (le_max_left _ _))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hL ((hD y y.property).trans (le_max_left _ _))
              (norm_nonneg _) (mul_nonneg hC ht.1.le)))
          (norm_nonneg _) (le_max_right _ _)
      _ = _ := by ring
  exact ⟨hb (by simpa only [pow_one] using (H t ht.1 ht.2 x y hy).1),
    hb (by simpa only [pow_one] using (H t ht.1 ht.2 x y hy).2)⟩

omit [T2Space (TangentBundle (𝓡 4) M)]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
    [interiorTangentContinuity (M := M)] in
private theorem interior_kernel_hasDerivAt (K : Set M)
    (ξ ζ : C^∞⟮(𝓡 4), M; ℝ⟯)
    (Pr : M → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    {t : ℝ} (ht : 0 < t) (x y : K) :
    HasDerivAt (fun s => B08.interiorKernel W (closedHodgeHeatKernels W g o) Pr ξ ζ K s x y)
      (ζ y • (closedHodgeHeatCutoffResidualKernel W g o ξ ξ.contMDiff t x y).comp (Pr y) -
        ζ y • (closedHodgeHeatCutoffLaplacianKernel W g o ξ ξ.contMDiff t x y).comp (Pr y)) t := by
  have H := ((hasDerivAt_closedHodgeHeatCutoffKernel W g o ξ ht x y).clm_comp
    (hasDerivAt_const t (Pr y))).const_smul (ζ y)
  simpa only [B08.interiorKernel,ContinuousLinearMap.smul_comp,ContinuousLinearMap.sub_comp,
    Pi.smul_def,Pi.smul_apply,smul_smul,mul_comm,smul_sub,ContinuousLinearMap.comp_zero,add_zero] using! H

section APS
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (K : Set M) [CompactSpace K]

private local instance : IsFiniteMeasure (Measure.comap (Subtype.val : K → M) μ) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' μ
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance

/-- The actual closed heat kernel with nested interior cutoffs supplies the positive
interior parametrix piece on the same squared APS core and annihilator as the collar. -/
theorem exists_interiorPlusPiece (hEnorm : IsMetricNorm g)
    (ψ ϕ : C^∞⟮(𝓡 4), M; ℝ⟯) (hψK : tsupport ψ ⊆ K) (hϕK : tsupport ϕ ⊆ K)
    (hψϕ : ∀ y, ϕ y ≠ 0 → ψ y = 1)
    (hsource : ∀ z, (z, 0) ∈ c.source) (hboundary : ∀ z, c (z, 0) ∉ tsupport ψ)
    {A : Set M} (hA : IsClosed A) (hAϕ : Disjoint A (tsupport ϕ))
    (hψA : ∀ x ∉ A, ∃ a : ℝ, ∀ᶠ z in 𝓝 x, ψ z = a)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hNS : ∀ p ∈ apsPlusCore W K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0)
    (Zt : Set K)
    (hψZ : ∀ z ∈ Zt, ∃ a : ℝ, ∀ᶠ x in 𝓝 (z : M), ψ x = a)
    (hϕZ : ∀ z : K, z ∉ Zt → ∃ a : ℝ, ∀ᶠ x in 𝓝 (z : M), ϕ x = a) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) μ) (fun x : K => augPair W g x)
      (apsPlusCore W K g o h oY c χ hχ) T C 1 (3 / 4)
      (heatTimeExtend cap (B08.interiorKernel W (closedHodgeHeatKernels W g o)
        (projPlusW W g o) ψ ϕ K)) (fun x : K => ϕ x) N Zt) := by
  let Pr := projPlusW W g o
  let Q := B08.interiorKernel W (closedHodgeHeatKernels W g o) Pr ψ ϕ K
  let QL := fun t (x y : K) => ϕ y • (closedHodgeHeatCutoffLaplacianKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)
  let R := fun t (x y : K) => ϕ y • (closedHodgeHeatCutoffResidualKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)
  let RL := fun t (x y : K) => ϕ y • (closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)
  let QT := B08.interiorKernel W (closedHodgeHeatKernels W g o) Pr ϕ ψ K
  let QTL := fun t (x y : K) => ψ y • (closedHodgeHeatCutoffLaplacianKernel W g o ϕ ϕ.contMDiff t x y).comp (Pr y)
  let RT := fun t (x y : K) => ψ y • (closedHodgeHeatCutoffResidualKernel W g o ϕ ϕ.contMDiff t x y).comp (Pr y)
  have hPr : Continuous Pr := continuous_projPlusW W g o
  have hqc (ξ ζ : C^∞⟮(𝓡 4), M; ℝ⟯) :
      ContinuousOn (fun q : ℝ × K × K => B08.interiorKernel W (closedHodgeHeatKernels W g o)
        Pr ξ ζ K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
    exact interior_kernel_continuous W g o K ξ ζ hPr
  have hqlc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffLaplacianKernel W g o ψ) hPr ϕ.contMDiff.continuous
  have hrc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffResidualKernel W g o ψ) hPr ϕ.contMDiff.continuous
  have hrlc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ) hPr ϕ.contMDiff.continuous
  have hqtlc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffLaplacianKernel W g o ϕ) hPr ψ.contMDiff.continuous
  have hrtc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffResidualKernel W g o ϕ) hPr ψ.contMDiff.continuous
  have hsmall : ∀ {F : ℝ × K × K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n},
      ContinuousOn F (Ioi 0 ×ˢ univ) → ContinuousOn F (Ioo 0 1 ×ˢ univ) :=
    fun H => H.mono fun _ hq => ⟨hq.1.1,hq.2⟩
  obtain ⟨CR,hCR,hRb⟩ := weighted_residual_bound W g o hEnorm K ψ ϕ.contMDiff.continuous hPr hA hAϕ hψA
  obtain ⟨CQ,hCQ,hQb⟩ := exists_interiorHeatKernel_row_column_bound W g o hEnorm K ψ.contMDiff.continuous ϕ.contMDiff.continuous hPr
  have hT1 : T < 1 := hTc.trans hcap1
  have hd := interior_kernel_hasDerivAt W g o K
  refine ⟨max CR CQ,hCR.trans (le_max_left _ _),⟨?_⟩⟩
  refine LeviHeat.InteriorPiece.of_smallTime _ _ _ hTc hcap hcap1
    Q QL R RL QT RT _ N Zt (hsmall (hqc ψ ϕ)) (hsmall hqlc) (hsmall hrc)
    (hsmall hrlc) (hsmall (hqc ϕ ψ)) (hsmall hrtc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hNS ?_ ?_
  · intro t ht x y
    simpa only [Real.rpow_one] using ((hRb t ⟨ht.1,ht.2.trans hT1.le⟩ x y).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left CR CQ) ht.1.le)
  · intro ε hε
    refine ⟨min 1 (ε / (CR + 1)),lt_min zero_lt_one (div_pos hε (by linarith)),fun t ht x y => ?_⟩
    have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
    have hte : t < ε / (CR + 1) := ht.2.trans_le (min_le_right _ _)
    have hb := (hRb t ⟨ht.1,ht1⟩ x y).2
    have he : (CR + 1) * t < ε := by nlinarith [(lt_div_iff₀ (show 0 < CR+1 by linarith)).mp hte]
    exact hb.trans (by nlinarith)
  · intro t ht x
    exact ((hQb t ⟨ht.1,ht.2.trans hT1.le⟩).1 x).trans
      ((le_max_right CR CQ).trans (le_mul_of_one_le_right (hCR.trans (le_max_left _ _))
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (ht.2.trans hT1.le) (by norm_num))))
  · intro t ht y
    exact ((hQb t ⟨ht.1,ht.2.trans hT1.le⟩).2 y).trans
      ((le_max_right CR CQ).trans (le_mul_of_one_le_right (hCR.trans (le_max_left _ _))
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (ht.2.trans hT1.le) (by norm_num))))
  · intro t ht x y
    exact hd ψ ϕ Pr ht.1 x y
  · intro t ht y b
    obtain ⟨Φ,hΦ,H⟩ := exists_interiorHeatKernel_plus_graph W K g o h oY c χ hχ
      ψ ϕ ψ.contMDiff hsource hboundary ht.1 y b
    exact ⟨squaredSignatureGraph W K g o Φ,hΦ,fun x => H x⟩
  · intro t ht y b
    obtain ⟨Φ,hΦ,H⟩ := exists_interiorHeatResidual_plus_graph W K g o h oY c χ hχ
      ψ ϕ ψ.contMDiff hsource hboundary ht.1 y b
    exact ⟨squaredSignatureGraph W K g o Φ,hΦ,fun x => H x⟩
  · intro p hp y b t ht
    apply Volterra.hasDerivAt_colPair_of_green _ isOpen_Ioi
      ((continuous_augPair W g).comp continuous_subtype_val) p.1.continuous
      (hqc ψ ϕ) hrc hqlc (fun s hs x z => hd ψ ϕ Pr hs x z) _ ht.1 y b
    intro s hs z v
    exact colPair_interiorHeatCutoffLaplacian_plus W g o h oY c χ hχ K ψ.contMDiff hψK hp hs z v
  · intro p hp y b
    exact tendsto_colPair_interiorHeatKernel_plus W g o h oY c χ hχ K ψ.contMDiff hψK hψϕ hp y b
  · intro p hp y b t ht
    apply Volterra.hasDerivAt_colPair_of_green _ isOpen_Ioi
      ((continuous_augPair W g).comp continuous_subtype_val) p.1.continuous
      (hqc ϕ ψ) hrtc hqtlc (fun s hs x z => hd ϕ ψ Pr hs x z) _ ht.1 y b
    intro s hs z v
    exact colPair_interiorHeatCutoffLaplacian_plus W g o h oY c χ hχ K ϕ.contMDiff hϕK hp hs z v
  · intro t ht x y a b
    exact augPair_weighted_closedHodgeHeat_projPlus_symm W g o ψ ϕ t ht.1 x y a b
  · intro t ht z hz y
    obtain ⟨a,ha⟩ := hψZ z hz
    have H := (closedHodgeHeatCutoffResidualKernels_eq_zero_of_eventuallyEq W g o ψ ψ.contMDiff ha t y).1
    simp only [R,H,ContinuousLinearMap.zero_comp,smul_zero]
  · intro t ht z hz x
    obtain ⟨a,ha⟩ := hϕZ z hz
    have H := (closedHodgeHeatCutoffResidualKernels_eq_zero_of_eventuallyEq W g o ϕ ϕ.contMDiff ha t x).1
    simp only [RT,H,ContinuousLinearMap.zero_comp,smul_zero]

/-- The actual closed heat kernel with nested interior cutoffs supplies the negative
interior parametrix piece on the same squared APS core and annihilator as the collar. -/
theorem exists_interiorMinusPiece (hEnorm : IsMetricNorm g)
    (ψ ϕ : C^∞⟮(𝓡 4), M; ℝ⟯) (hψK : tsupport ψ ⊆ K) (hϕK : tsupport ϕ ⊆ K)
    (hψϕ : ∀ y, ϕ y ≠ 0 → ψ y = 1)
    (hsource : ∀ z, (z, 0) ∈ c.source) (hboundary : ∀ z, c (z, 0) ∉ tsupport ψ)
    {A : Set M} (hA : IsClosed A) (hAϕ : Disjoint A (tsupport ϕ))
    (hψA : ∀ x ∉ A, ∃ a : ℝ, ∀ᶠ z in 𝓝 x, ψ z = a)
    {T cap : ℝ} (hTc : T < cap) (hcap : 0 < cap) (hcap1 : cap < 1)
    (N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
    (hNS : ∀ p ∈ apsMinusCore W K g o h oY c χ hχ, ∀ x, N x (p.1 x) = 0)
    (Zt : Set K)
    (hψZ : ∀ z ∈ Zt, ∃ a : ℝ, ∀ᶠ x in 𝓝 (z : M), ψ x = a)
    (hϕZ : ∀ z : K, z ∉ Zt → ∃ a : ℝ, ∀ᶠ x in 𝓝 (z : M), ϕ x = a) :
    ∃ C : ℝ, 0 ≤ C ∧ Nonempty (LeviHeat.InteriorPiece
      (Measure.comap (Subtype.val : K → M) μ) (fun x : K => augPair W g x)
      (apsMinusCore W K g o h oY c χ hχ) T C 1 (3 / 4)
      (heatTimeExtend cap (B08.interiorKernel W (closedHodgeHeatKernels W g o)
        (projMinusW W g o) ψ ϕ K)) (fun x : K => ϕ x) N Zt) := by
  let Pr := projMinusW W g o
  let Q := B08.interiorKernel W (closedHodgeHeatKernels W g o) Pr ψ ϕ K
  let QL := fun t (x y : K) => ϕ y • (closedHodgeHeatCutoffLaplacianKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)
  let R := fun t (x y : K) => ϕ y • (closedHodgeHeatCutoffResidualKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)
  let RL := fun t (x y : K) => ϕ y • (closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ ψ.contMDiff t x y).comp (Pr y)
  let QT := B08.interiorKernel W (closedHodgeHeatKernels W g o) Pr ϕ ψ K
  let QTL := fun t (x y : K) => ψ y • (closedHodgeHeatCutoffLaplacianKernel W g o ϕ ϕ.contMDiff t x y).comp (Pr y)
  let RT := fun t (x y : K) => ψ y • (closedHodgeHeatCutoffResidualKernel W g o ϕ ϕ.contMDiff t x y).comp (Pr y)
  have hPr : Continuous Pr := continuous_projMinusW W g o
  have hqc (ξ ζ : C^∞⟮(𝓡 4), M; ℝ⟯) :
      ContinuousOn (fun q : ℝ × K × K => B08.interiorKernel W (closedHodgeHeatKernels W g o)
        Pr ξ ζ K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
    exact interior_kernel_continuous W g o K ξ ζ hPr
  have hqlc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffLaplacianKernel W g o ψ) hPr ϕ.contMDiff.continuous
  have hrc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffResidualKernel W g o ψ) hPr ϕ.contMDiff.continuous
  have hrlc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffResidualLaplacianKernel W g o ψ) hPr ϕ.contMDiff.continuous
  have hqtlc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffLaplacianKernel W g o ϕ) hPr ψ.contMDiff.continuous
  have hrtc := weighted_kernel_continuous K (continuousOn_closedHodgeHeatCutoffResidualKernel W g o ϕ) hPr ψ.contMDiff.continuous
  have hsmall : ∀ {F : ℝ × K × K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n},
      ContinuousOn F (Ioi 0 ×ˢ univ) → ContinuousOn F (Ioo 0 1 ×ˢ univ) :=
    fun H => H.mono fun _ hq => ⟨hq.1.1,hq.2⟩
  obtain ⟨CR,hCR,hRb⟩ := weighted_residual_bound W g o hEnorm K ψ ϕ.contMDiff.continuous hPr hA hAϕ hψA
  obtain ⟨CQ,hCQ,hQb⟩ := exists_interiorHeatKernel_row_column_bound W g o hEnorm K ψ.contMDiff.continuous ϕ.contMDiff.continuous hPr
  have hT1 : T < 1 := hTc.trans hcap1
  have hd := interior_kernel_hasDerivAt W g o K
  refine ⟨max CR CQ,hCR.trans (le_max_left _ _),⟨?_⟩⟩
  refine LeviHeat.InteriorPiece.of_smallTime _ _ _ hTc hcap hcap1
    Q QL R RL QT RT _ N Zt (hsmall (hqc ψ ϕ)) (hsmall hqlc) (hsmall hrc)
    (hsmall hrlc) (hsmall (hqc ϕ ψ)) (hsmall hrtc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hNS ?_ ?_
  · intro t ht x y
    simpa only [Real.rpow_one] using ((hRb t ⟨ht.1,ht.2.trans hT1.le⟩ x y).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left CR CQ) ht.1.le)
  · intro ε hε
    refine ⟨min 1 (ε / (CR + 1)),lt_min zero_lt_one (div_pos hε (by linarith)),fun t ht x y => ?_⟩
    have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
    have hte : t < ε / (CR + 1) := ht.2.trans_le (min_le_right _ _)
    have hb := (hRb t ⟨ht.1,ht1⟩ x y).2
    have he : (CR + 1) * t < ε := by nlinarith [(lt_div_iff₀ (show 0 < CR+1 by linarith)).mp hte]
    exact hb.trans (by nlinarith)
  · intro t ht x
    exact ((hQb t ⟨ht.1,ht.2.trans hT1.le⟩).1 x).trans
      ((le_max_right CR CQ).trans (le_mul_of_one_le_right (hCR.trans (le_max_left _ _))
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (ht.2.trans hT1.le) (by norm_num))))
  · intro t ht y
    exact ((hQb t ⟨ht.1,ht.2.trans hT1.le⟩).2 y).trans
      ((le_max_right CR CQ).trans (le_mul_of_one_le_right (hCR.trans (le_max_left _ _))
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (ht.2.trans hT1.le) (by norm_num))))
  · intro t ht x y
    exact hd ψ ϕ Pr ht.1 x y
  · intro t ht y b
    obtain ⟨Φ,hΦ,H⟩ := exists_interiorHeatKernel_minus_graph W K g o h oY c χ hχ
      ψ ϕ ψ.contMDiff hsource hboundary ht.1 y b
    exact ⟨squaredSignatureGraph W K g o Φ,hΦ,fun x => H x⟩
  · intro t ht y b
    obtain ⟨Φ,hΦ,H⟩ := exists_interiorHeatResidual_minus_graph W K g o h oY c χ hχ
      ψ ϕ ψ.contMDiff hsource hboundary ht.1 y b
    exact ⟨squaredSignatureGraph W K g o Φ,hΦ,fun x => H x⟩
  · intro p hp y b t ht
    apply Volterra.hasDerivAt_colPair_of_green _ isOpen_Ioi
      ((continuous_augPair W g).comp continuous_subtype_val) p.1.continuous
      (hqc ψ ϕ) hrc hqlc (fun s hs x z => hd ψ ϕ Pr hs x z) _ ht.1 y b
    intro s hs z v
    exact colPair_interiorHeatCutoffLaplacian_minus W g o h oY c χ hχ K ψ.contMDiff hψK hp hs z v
  · intro p hp y b
    exact tendsto_colPair_interiorHeatKernel_minus W g o h oY c χ hχ K ψ.contMDiff hψK hψϕ hp y b
  · intro p hp y b t ht
    apply Volterra.hasDerivAt_colPair_of_green _ isOpen_Ioi
      ((continuous_augPair W g).comp continuous_subtype_val) p.1.continuous
      (hqc ϕ ψ) hrtc hqtlc (fun s hs x z => hd ϕ ψ Pr hs x z) _ ht.1 y b
    intro s hs z v
    exact colPair_interiorHeatCutoffLaplacian_minus W g o h oY c χ hχ K ϕ.contMDiff hϕK hp hs z v
  · intro t ht x y a b
    exact augPair_weighted_closedHodgeHeat_projMinus_symm W g o ψ ϕ t ht.1 x y a b
  · intro t ht z hz y
    obtain ⟨a,ha⟩ := hψZ z hz
    have H := (closedHodgeHeatCutoffResidualKernels_eq_zero_of_eventuallyEq W g o ψ ψ.contMDiff ha t y).1
    simp only [R,H,ContinuousLinearMap.zero_comp,smul_zero]
  · intro t ht z hz x
    obtain ⟨a,ha⟩ := hϕZ z hz
    have H := (closedHodgeHeatCutoffResidualKernels_eq_zero_of_eventuallyEq W g o ϕ ϕ.contMDiff ha t x).1
    simp only [RT,H,ContinuousLinearMap.zero_comp,smul_zero]

end APS
end IndexTheory.A4Geom
