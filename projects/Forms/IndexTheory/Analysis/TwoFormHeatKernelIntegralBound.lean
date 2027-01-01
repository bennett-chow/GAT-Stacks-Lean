import Mathlib.Tactic.Linter
import IndexTheory.Analysis.InteriorParametrixThreeFour
import IndexTheory.Analysis.TwoFormHeatKernelTransfer
import IndexTheory.Geometry.WhitneyFormMetricBound

/-! # Uniform integral bounds for the true two-form heat kernel

The actual heat kernel has uniformly bounded Whitney-transferred integral norms
in both variables for `0 < t ≤ 1`. The Gaussian parametrix and its error estimate
are constructed internally. The comparison argument is received from IH/IH2.
-/

noncomputable section

namespace IndexTheory

section TrueTwoFormKernel
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Analysis
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance ih2MeasM : MeasurableSpace M := borel M
private local instance ih2BorelM : BorelSpace M := ⟨rfl⟩

/-- The spectral two-form heat kernel, extended by `0` to `s ≤ 0`. -/
private def twoFormHeatKernelExt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (s : ℝ) (x y : M) : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  if hs : 0 < s then twoFormHeatKernel g o s hs x y else 0

omit [NeZero (Module.finrank ℝ E)] in
private theorem twoFormHeatKernelExt_of_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) {s : ℝ} (hs : 0 < s) (x y : M) :
    twoFormHeatKernelExt g o s x y = twoFormHeatKernel g o s hs x y := by
  simp only [twoFormHeatKernelExt, hs, ↓reduceDIte]
  rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- The tensor fibre metric on two-covectors is twice the exterior fibre metric. -/
private theorem twoFormMetricData_inner_eq_two_mul' (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- **Transfer comparison**: the fibre-metric comparison `‖E²_s − G_s‖ ≤ C s` gives
`‖Ẽ²_s(x, y) − G̃_s(x, y)‖ ≤ Cι C s` for the Whitney transfers. -/
private theorem norm_transfer_twoFormHeatKernelExt_sub_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (G : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) {C Cι : ℝ}
    (hC : 0 ≤ C) (hCι : 0 ≤ Cι)
    (hι : ∀ (x : M) (α : E [⋀^Fin 2]→L[ℝ] ℝ), ‖W.ι 2 x α‖ ≤ Cι * √(metricExteriorInnerAt g x α α))
    (hcmp : ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        (twoFormMetricData g x).inner
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β)))
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β))) ≤
            (C * t * ‖β‖) ^ 2)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (x y : M) :
    ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y - W.transfer 2 (G s) x y‖ ≤ Cι * (C * s) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := hs.1.le; positivity) fun β => ?_
  set d : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
    @HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
      (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
      (twoFormHeatKernel g o s hs.1 x y (W.ρ 2 y β)) (G s x y (W.ρ 2 y β)) with hd
  have happ : (W.transfer 2 (twoFormHeatKernelExt g o s) x y - W.transfer 2 (G s) x y) β =
      W.ι 2 x d := by
    simp only [sub_apply, Whitney.Data.transfer,
      ContinuousLinearMap.comp_apply, twoFormHeatKernelExt_of_pos g o hs.1, hd]
    exact (map_sub (W.ι 2 x) _ _).symm
  rw [happ]
  refine (hι x d).trans ?_
  have hb : 0 ≤ C * s * ‖β‖ := by have := hs.1.le; positivity
  have h1 := hcmp s hs x y β
  rw [twoFormMetricData_inner_eq_two_mul'] at h1
  have h2 : metricExteriorInnerAt g x d d ≤ (C * s * ‖β‖) ^ 2 := by
    have := metricExteriorInnerAt_self_nonneg g x d
    linarith
  have h3 : √(metricExteriorInnerAt g x d d) ≤ C * s * ‖β‖ :=
    Real.sqrt_le_iff.mpr ⟨hb, h2⟩
  calc Cι * √(metricExteriorInnerAt g x d d) ≤ Cι * (C * s * ‖β‖) :=
        mul_le_mul_of_nonneg_left h3 hCι
    _ = Cι * (C * s) * ‖β‖ := by ring

omit [NeZero (Module.finrank ℝ E)] in
private theorem continuous_transfer_twoFormHeatKernelExt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : M × M => W.transfer 2 (twoFormHeatKernelExt g o s) p.1 p.2 := by
  have h : (twoFormHeatKernelExt g o s) = fun x y => twoFormHeatKernel g o s hs x y := by
    funext x y
    exact twoFormHeatKernelExt_of_pos g o hs x y
  rw [h]
  exact continuous_transfer_twoFormHeatKernel g o W s hs

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] in
private theorem continuous_transfer_right_of_joint (W : Whitney.Data E M) {k : ℕ}
    {K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)}
    (hK : Continuous fun p : M × M => W.transfer k K p.1 p.2) (x : M) :
    Continuous fun y : M => W.transfer k K x y :=
  hK.comp (Continuous.prodMk_right x)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] in
private theorem continuous_transfer_left_of_joint (W : Whitney.Data E M) {k : ℕ}
    {K : M → M → (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)}
    (hK : Continuous fun p : M × M => W.transfer k K p.1 p.2) (y : M) :
    Continuous fun x : M => W.transfer k K x y :=
  hK.comp (Continuous.prodMk_left y)

omit [NeZero (Module.finrank ℝ E)] in
/-- **Column bounds of the true kernel** from those of the parametrix and the transfer comparison. -/
private theorem twoFormHeatKernelExt_column_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (G : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) {C Cι A : ℝ}
    (hC : 0 ≤ C) (hCι : 0 ≤ Cι)
    (hsub : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y - W.transfer 2 (G s) x y‖ ≤ Cι * (C * s))
    (hG1 : ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hrow : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
      ∫ y, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hcol : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
      ∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) :
    (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
      ∫ y, ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤
          A + Cι * C * (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ) ∧
    (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
      ∫ x, ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤
          A + Cι * C * (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ) := by
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖ ≤ ‖W.transfer 2 (G s) x y‖ + Cι * C := by
    intro s hs x y
    have h1 := norm_le_insert' (W.transfer 2 (twoFormHeatKernelExt g o s) x y)
      (W.transfer 2 (G s) x y)
    have h2 : Cι * (C * s) ≤ Cι * C := by
      have : C * s ≤ C * 1 := mul_le_mul_of_nonneg_left hs.2 hC
      nlinarith
    linarith [hsub s hs x y]
  have hGc : ∀ s ∈ Ioc (0 : ℝ) 1, Continuous fun p : M × M => W.transfer 2 (G s) p.1 p.2 := by
    intro s hs
    exact hG1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun p => ⟨hs.1, mem_univ _⟩)
  refine ⟨fun s hs x => ?_, fun s hs y => ?_⟩
  · have hcE : Continuous fun y => W.transfer 2 (twoFormHeatKernelExt g o s) x y :=
      continuous_transfer_right_of_joint W (continuous_transfer_twoFormHeatKernelExt g o W hs.1) x
    have hcE' : Continuous fun y => ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖ :=
      Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)) hcE
    have hiE : Integrable (fun y => ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖)
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
      hcE'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiG : Integrable (fun y => ‖W.transfer 2 (G s) x y‖) (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
      (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)) ((hGc s hs).comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ y, ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
        ≤ ∫ y, (‖W.transfer 2 (G s) x y‖ + Cι * C) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
          integral_mono hiE (hiG.add (integrable_const _)) fun y => hpt s hs x y
      _ = (∫ y, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) + Cι * C * (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ := by
          rw [integral_add hiG (integrable_const _), MeasureTheory.integral_const, smul_eq_mul,
            mul_comm ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ)]
      _ ≤ A + Cι * C * (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ := by linarith [hrow s hs x]
  · have hcE : Continuous fun x => W.transfer 2 (twoFormHeatKernelExt g o s) x y :=
      continuous_transfer_left_of_joint W (continuous_transfer_twoFormHeatKernelExt g o W hs.1) y
    have hcE' : Continuous fun x => ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖ :=
      Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)) hcE
    have hiE : Integrable (fun x => ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖)
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
      hcE'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiG : Integrable (fun x => ‖W.transfer 2 (G s) x y‖) (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) :=
      (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)) ((hGc s hs).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ x, ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
        ≤ ∫ x, (‖W.transfer 2 (G s) x y‖ + Cι * C) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
          integral_mono hiE (hiG.add (integrable_const _)) fun x => hpt s hs x y
      _ = (∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) + Cι * C * (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ := by
          rw [integral_add hiG (integrable_const _), MeasureTheory.integral_const, smul_eq_mul,
            mul_comm ((riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ)]
      _ ≤ A + Cι * C * (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ := by linarith [hcol s hs y]


end TrueTwoFormKernel

namespace Analysis
section IntegralBounds
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev integralTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [integralTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual two-form heat kernel has uniform Whitney-transferred `L¹` bounds
in both point variables at small positive times. All parametrix data and bounds
are obtained from the given closed metric manifold. -/
theorem exists_twoFormHeatKernel_transfer_row_column_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ x : M,
        ∫ y, ‖W.transfer 2 (twoFormHeatKernel g o t ht) x y‖
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ y : M,
        ∫ x, ‖W.transfer 2 (twoFormHeatKernel g o t ht) x y‖
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) := by
  obtain ⟨G, R, hheat, ⟨Ar, hAr, hrow⟩, h3, h4, h1G, -, -, h2x, hJ, hI⟩ :=
    exists_global_gaussianParametrix_twoForm g hEnorm W univ isOpen_univ
      (fun _ => mem_univ _) 6 le_rfl (by rw [o.dimension_eq]; norm_num)
  obtain ⟨C, hC, hcmp⟩ :=
    exists_twoForm_parametrix_heatKernel_sub_le g o W G R hheat h3 h4 h1G h2x hJ hI
  obtain ⟨Ac, hAc, hcol⟩ := h2x
  obtain ⟨Cι, hCι, hι⟩ := W.exists_norm_ι_le g 2
  have hsub : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
      ‖W.transfer 2 (twoFormHeatKernelExt g o s) x y - W.transfer 2 (G s) x y‖ ≤ Cι * (C * s) :=
    fun _ hs x y => norm_transfer_twoFormHeatKernelExt_sub_le g o W G hC hCι hι hcmp hs x y
  have hb := twoFormHeatKernelExt_column_le g o W G hC hCι hsub h1G
    (A := Ar + Ac)
    (fun t ht x => (hrow t ht x).trans (le_add_of_nonneg_right hAc))
    (fun t ht y => (hcol t ht y).trans (le_add_of_nonneg_left hAr))
  refine ⟨Ar + Ac + Cι * C *
    (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ,
    by positivity, ?_, ?_⟩
  · intro t ht ht1 x
    have he : twoFormHeatKernelExt g o t = twoFormHeatKernel g o t ht :=
      funext fun x => funext fun y => twoFormHeatKernelExt_of_pos g o ht x y
    simpa only [he] using hb.1 t ⟨ht, ht1⟩ x
  · intro t ht ht1 y
    have he : twoFormHeatKernelExt g o t = twoFormHeatKernel g o t ht :=
      funext fun x => funext fun y => twoFormHeatKernelExt_of_pos g o ht x y
    simpa only [he] using hb.2 t ⟨ht, ht1⟩ y

end IntegralBounds
end Analysis
end IndexTheory
