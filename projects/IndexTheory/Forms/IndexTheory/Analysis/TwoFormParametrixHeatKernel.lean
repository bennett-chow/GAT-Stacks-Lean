import IndexTheory.Analysis.TwoFormHeatColumnRemainder
import IndexTheory.Analysis.TwoFormHeatShiftedInitialLimit
import IndexTheory.Analysis.TimeDependentFormL2
import IndexTheory.Analysis.SmoothFormL2Bounds
import IndexTheory.Geometry.WhitneyFormMetricBound
import IndexTheory.Connection.HodgeLaplacianConnectionBridge
import IndexTheory.Connection.ConnectionLaplacianParameter

/-!
# The two-form Gaussian parametrix and the two-form heat kernel

For two-form kernels `G, R` with the properties of `exists_global_gaussianParametrixDeg` for `m = 2`
(heat equation for `L = Δ_raw − K = −Δ₂` with error `R`, residual bound (P3) and its second
shifted iterate, weak initial condition (P4'), column bounds, joint smoothness),
`exists_twoForm_parametrix_heatKernel_sub_le` bounds the difference between the spectral two-form
heat kernel `E²_t(x, y)` and `G_t(x, y)` by `C t` in the fibre metric, for `0 < t ≤ 1`, uniformly in
`x, y` and inputs `ρ_y β` with `‖β‖ ≤ 1`: the column remainder engine applied to the glued columns.
-/

noncomputable section

namespace IndexTheory

open DifferentialGeometry.Tensor0SBundle in
/-- Convergence in a finite-dimensional space with a fibre metric follows from convergence of
all pairings. -/
private theorem metricFiberData_tendsto_of_inner₂ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) {ι : Type*} {l : Filter ι} {v : ι → V}
    {v₀ : V} (h : ∀ w : V, Filter.Tendsto (fun i => D.inner w (v i)) l (nhds (D.inner w v₀))) :
    Filter.Tendsto v l (nhds v₀) := by
  classical
  let b := Module.finBasis ℝ V
  have hc : ∀ j, Filter.Tendsto (fun i => b.coord j (v i)) l (nhds (b.coord j v₀)) := by
    intro j
    have hj := h (D.sharp (b.coord j))
    have he : ∀ u : V, D.inner (D.sharp (b.coord j)) u = b.coord j u := fun u => by
      simp only [MetricFiberData.inner, MetricFiberData.sharp, LinearEquiv.apply_symm_apply]
    simpa only [he] using hj
  have hsum : ∀ u : V, ∑ j, b.coord j u • b j = u := fun u => by
    simpa only [Module.Basis.coord_apply] using b.sum_repr u
  have hlim := tendsto_finsetSum (s := Finset.univ) (fun j _ => (hc j).smul_const (b j))
  simpa only [hsum] using hlim

section TwoFormParametrixHeatKernel
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open Analysis
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance tfhMeasM : MeasurableSpace M := borel M
private local instance tfhBorelM : BorelSpace M := ⟨rfl⟩

private local instance tfhFD (x : M) :
    FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace 𝓘(ℝ, E) x))).finiteDimensional_of_finite

omit [T2Space M] [CompactSpace M] in
/-- The tensor fibre metric on two-covectors is twice the exterior fibre metric. -/
private theorem twoFormMetricData_inner_eq_two_mul
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- The shifted pointwise two-form heat generator `σ ↦ c σ − (Δ_raw σ − K σ)`. -/
abbrev twoFormShiftedGen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : ℝ)
    (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (y : M) :
    TangentSpace 𝓘(ℝ, E) y [⋀^Fin 2]→L[ℝ] ℝ :=
  c • σ y - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
    metricTwoFormCurvaturePotential g y (σ y))

omit [CompactSpace M] in
/-- The shifted generator preserves joint smoothness in a real parameter. -/
theorem contMDiffOn_twoFormShiftedGen_partial (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : ℝ)
    {U : Set (ℝ × M)} (hU : IsOpen U)
    {σ : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, twoFormShiftedGen g c (σ z.1) z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  have h1 : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hΔ := contMDiffOn_rawBundleConnLap_partial (IP := 𝓘(ℝ, ℝ)) g
    ((LeviCivita g).alternating 2) inferInstance hU (σ := σ) hσ
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))) ∞
      (fun z : ℝ × M => (⟨z.2, metricTwoFormCurvaturePotential g z.2⟩ : TotalSpace
        ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ))) :=
    (metricTwoFormCurvaturePotential g).contMDiff.comp contMDiff_snd
  have hpot := hKs.contMDiffOn.clm_bundle_apply (F₂ := E [⋀^Fin 2]→L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) hσ
  have h := ((contMDiffOn_const (c := c)).smul_bundle hσ).add_bundle
    ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle
      (hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)))
  simpa only [twoFormShiftedGen, neg_one_smul, ← sub_eq_add_neg] using h

omit [CompactSpace M] in
/-- The pointwise two-form heat generator `Δ_raw − K` preserves joint smoothness in a real
parameter. -/
theorem contMDiffOn_twoFormGen_partial (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U : Set (ℝ × M)} (hU : IsOpen U)
    {σ : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, rawBundleConnLap g ((LeviCivita g).alternating 2) (σ z.1) z.2 -
        metricTwoFormCurvaturePotential g z.2 (σ z.1 z.2)⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  have h1 : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hΔ := contMDiffOn_rawBundleConnLap_partial (IP := 𝓘(ℝ, ℝ)) g
    ((LeviCivita g).alternating 2) inferInstance hU (σ := σ) hσ
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))) ∞
      (fun z : ℝ × M => (⟨z.2, metricTwoFormCurvaturePotential g z.2⟩ : TotalSpace
        ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ))) :=
    (metricTwoFormCurvaturePotential g).contMDiff.comp contMDiff_snd
  have hpot := hKs.contMDiffOn.clm_bundle_apply (F₂ := E [⋀^Fin 2]→L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) hσ
  have h := hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

/-- **Shifted initial limit for a glued two-form column.** -/
theorem tendsto_twoFormHeat_shifted_glued_column (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (G : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))
    (hP4 : ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 2),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b)))
    (hP1 : ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hP2x : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (y : M) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)
    (P : ℝ → DifferentialForm 𝓘(ℝ, E) M 2)
    (hP : ∀ r : ℝ, 0 < r → ∀ x : M, P r x = G r x y (W.ρ 2 y β))
    {t : ℝ} (ht : 0 < t) (x : M) :
    Tendsto (fun ε => if h : 0 < t - ε then
        smoothTwoFormHeatSemigroup g o (t - ε) h (smoothFormToAlternatingL2 g 2 (P ε)) x
        else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x y (W.ρ 2 y β))) := by
  classical
  let b := W.ρ 2 y β
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- weak limit against the kernel row, componentwise
  have hweak : Tendsto (fun ε => ∫ z, twoFormHeatKernel g o t ht x z (P ε z)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
      (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x y b)) := by
    apply metricFiberData_tendsto_of_inner₂ (twoFormMetricData g x)
    intro w
    let h : DifferentialForm 𝓘(ℝ, E) M 2 := twoFormHeatKernelColumn g o t ht x w
    have hrow : ∀ (z : M) (v : TangentSpace 𝓘(ℝ, E) z [⋀^Fin 2]→L[ℝ] ℝ),
        (twoFormMetricData g x).inner w (twoFormHeatKernel g o t ht x z v) =
          2 * metricExteriorInnerAt g z (h z) v := by
      intro z v
      rw [← twoFormMetricData_inner_eq_two_mul, (twoFormMetricData g x).inner_comm,
        twoFormHeatKernel_inner, twoFormHeatKernelColumn_apply, twoFormHeatKernel_inner,
        real_inner_comm]
    have hint : ∀ ε, (twoFormMetricData g x).inner w (∫ z, twoFormHeatKernel g o t ht x z (P ε z)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) =
        2 * ∫ z, metricExteriorInnerAt g z (h z) (P ε z)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := by
      intro ε
      rw [← (twoFormMetricData g x).innerCLM_apply,
        ← ((twoFormMetricData g x).innerCLM w).integral_comp_comm
          (integrable_twoFormHeatKernel_apply g o t ht x (P ε)), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => hrow z (P ε z))
    have hlim := (hP4 y b h).const_mul 2
    have hval : 2 * metricExteriorInnerAt g y (h y) b =
        (twoFormMetricData g x).inner w (twoFormHeatKernel g o t ht x y b) := (hrow y b).symm
    rw [hval] at hlim
    refine Tendsto.congr' ?_ hlim
    filter_upwards [hpos] with ε hε
    rw [hint ε]
    exact congrArg (fun r => 2 * r) (integral_congr_ae (ae_of_all _ fun z =>
      (congrArg (fun v => metricExteriorInnerAt g z (h z) v) (hP ε hε z)).symm))
  -- L¹ bound of the columns
  obtain ⟨A2, hA20, hA2⟩ := hP2x
  obtain ⟨Cρ, hCρ0, hCρ⟩ := W.exists_sqrt_metricExteriorInnerAt_ρ_le g 2
  have hL1 : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ z, Real.sqrt ((twoFormMetricData g z).inner (P ε z) (P ε z))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ B := by
    refine ⟨Real.sqrt 2 * (Cρ * A2 * ‖β‖), ?_⟩
    have hI : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
    filter_upwards [hI] with ε hε
    have hc0 : Continuous (fun z => W.transfer 2 (G ε) z y) :=
      hP1.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun z => ⟨hε.1, mem_univ _⟩)
    have hcT : Continuous (fun z => ‖W.transfer 2 (G ε) z y‖) :=
      Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)) hc0
    have hpt : ∀ z, Real.sqrt ((twoFormMetricData g z).inner (P ε z) (P ε z)) ≤
        (Real.sqrt 2 * (Cρ * ‖β‖)) * ‖W.transfer 2 (G ε) z y‖ := by
      intro z
      rw [twoFormMetricData_inner_eq_two_mul, hP ε hε.1 z,
        ← W.ρ_ι 2 z (G ε z y b), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hCρ z _).trans ?_) (Real.sqrt_nonneg _)
      have hT : W.ι 2 z (G ε z y b) = W.transfer 2 (G ε) z y β := rfl
      rw [hT]
      calc Cρ * ‖W.transfer 2 (G ε) z y β‖ ≤ Cρ * (‖W.transfer 2 (G ε) z y‖ * ‖β‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hCρ0
        _ = _ := by ring
    calc ∫ z, Real.sqrt ((twoFormMetricData g z).inner (P ε z) (P ε z))
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
        ≤ ∫ z, (Real.sqrt 2 * (Cρ * ‖β‖)) * ‖W.transfer 2 (G ε) z y‖
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g :=
          integral_mono_of_nonneg (Eventually.of_forall (fun z => Real.sqrt_nonneg _))
            ((hcT.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
            (Eventually.of_forall hpt)
      _ = (Real.sqrt 2 * (Cρ * ‖β‖)) * ∫ z, ‖W.transfer 2 (G ε) z y‖
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g := integral_const_mul _ _
      _ ≤ (Real.sqrt 2 * (Cρ * ‖β‖)) * A2 := mul_le_mul_of_nonneg_left (hA2 ε hε y) (by positivity)
      _ = Real.sqrt 2 * (Cρ * A2 * ‖β‖) := by ring
  exact tendsto_twoFormHeat_shifted_column g o P y b t ht x hweak hL1

/-- **`Δ₂`: the glued Gaussian parametrix is within `O(t)` of the spectral heat kernel.** For
two-form kernels `G, R` with the properties of `exists_global_gaussianParametrixDeg` for `m = 2` (heat
equation, residual bound (P3) and its second shifted iterate, weak initial condition (P4'),
continuity (P1), point-variable column bound, joint smoothness), there is `C` with
`|E²_t(x, y)(ρ_y β) − G_t(x, y)(ρ_y β)|² ≤ (C t ‖β‖)²` in the two-form fibre metric at `x`, for
`0 < t ≤ 1` and all `x, y, β`. -/
theorem exists_twoForm_parametrix_heatKernel_sub_pow_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))
    (hheat : ∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun x' => G s x' y b) x - metricTwoFormCurvaturePotential g x (G s x y b))) s)
    (rate : ℕ)
    (hP3 : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 2 (R s) x y‖ ≤ A * s ^ (rate + 2))
    (hP4 : ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 2),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b)))
    (hP1 : ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hP2x : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hJ : ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ))
    (hI : ∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
            metricTwoFormCurvaturePotential g x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)) ≤ A * s ^ rate * ‖β‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
      (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g x).inner
        (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β)))
        (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β))) ≤
          (C * t ^ (rate + 1) * ‖β‖) ^ 2 := by
  classical
  let c₀ : ℝ := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  obtain ⟨C₀, hC₀, heng⟩ := exists_twoFormHeat_column_remainder_bound g o
  obtain ⟨A3raw, hA30raw, hA3raw⟩ := hP3
  obtain ⟨A5raw, hA50raw, hA5raw⟩ := hI c₀
  obtain ⟨Cρ, hCρ0, hCρ⟩ := W.exists_sqrt_metricExteriorInnerAt_ρ_le g 2
  let V : ℝ := 2 * (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g).real univ
  have hV : 0 ≤ V := mul_nonneg (by norm_num) measureReal_nonneg
  refine ⟨C₀ * (Real.sqrt V * (Cρ * A3raw + A5raw)), by positivity, fun t ht x y β => ?_⟩
  let A3 := A3raw * t ^ rate
  let A5 := A5raw * t ^ rate
  have hA30 : 0 ≤ A3 := mul_nonneg hA30raw (pow_nonneg ht.1.le _)
  have hA50 : 0 ≤ A5 := mul_nonneg hA50raw (pow_nonneg ht.1.le _)
  have hA3 (s : ℝ) (hs : s ∈ Ioo 0 t) (x' y' : M) :
      ‖W.transfer 2 (R s) x' y'‖ ≤ A3 * s ^ 2 := by
    have hb := hA3raw s ⟨hs.1, hs.2.le.trans ht.2⟩ x' y'
    refine hb.trans ?_
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le rate) hA30raw)
      (sq_nonneg s)
  have hA5 (s : ℝ) (hs : s ∈ Ioo 0 t) (y' x' : M)
      (β' : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :=
    (hA5raw s ⟨hs.1, hs.2.le.trans ht.2⟩ y' x' β').trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le rate) hA50raw)
        (norm_nonneg β'))
  let b := W.ρ 2 y β
  have key : ∀ a c : ℝ, 0 ≤ a → Real.sqrt a ≤ c → a ≤ c ^ 2 := fun a c ha h => by
    rw [← Real.sq_sqrt ha]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hRs : ∀ r : ℝ, 0 < r → ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x' => (⟨x', R r x' y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) := fun r hr => by
    have hι : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun x' : M => (r, x')) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp ((hJ y b).2.comp hι.contMDiffOn (fun x' _ => ⟨hr, mem_univ _⟩))
  let P : ℝ → DifferentialForm 𝓘(ℝ, E) M 2 := fun r =>
    if hr : 0 < r then ⟨fun x' => G r x' y b, (hheat r hr y b).1⟩ else 0
  let F : ℝ → DifferentialForm 𝓘(ℝ, E) M 2 := fun r =>
    if hr : 0 < r then ⟨fun x' => R r x' y b, hRs r hr⟩ else 0
  have hPv : ∀ r : ℝ, 0 < r → ∀ x', P r x' = G r x' y b := fun r hr x' => by
    simp only [P, hr, ↓reduceDIte]; rfl
  have hFv : ∀ r : ℝ, 0 < r → ∀ x', F r x' = R r x' y b := fun r hr x' => by
    simp only [F, hr, ↓reduceDIte]; rfl
  -- pointwise bound through the Whitney transfer
  have hmet : ∀ (K' : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) s x',
      Real.sqrt (metricExteriorInnerAt g x' (K' s x' y b) (K' s x' y b)) ≤
        Cρ * (‖W.transfer 2 (K' s) x' y‖ * ‖β‖) := by
    intro K' s x'
    rw [← W.ρ_ι 2 x' (K' s x' y b)]
    refine (hCρ x' _).trans (mul_le_mul_of_nonneg_left ?_ hCρ0)
    exact ContinuousLinearMap.le_opNorm (W.transfer 2 (K' s) x' y) β
  -- the forcing bounds
  have hF2 : ∀ s ∈ Ioo 0 t, ‖smoothFormToAlternatingL2 g 2 (F s)‖ ≤
      (Real.sqrt V * (Cρ * A3 + A5) * ‖β‖) * s ^ 2 := by
    intro s hs
    have hpt : ∀ x', metricExteriorInnerAt g x' (F s x') (F s x') ≤ (Cρ * A3 * s ^ 2 * ‖β‖) ^ 2 := by
      intro x'
      have h1 := hmet R s x'
      have h2 : Cρ * (‖W.transfer 2 (R s) x' y‖ * ‖β‖) ≤ Cρ * A3 * s ^ 2 * ‖β‖ := by
        have := mul_le_mul_of_nonneg_right (hA3 s hs x' y) (norm_nonneg β)
        nlinarith [mul_le_mul_of_nonneg_left this hCρ0]
      rw [hFv s hs.1 x']
      exact key _ _ (metricExteriorInnerAt_self_nonneg g x' _) (h1.trans h2)
    have hL2 := smoothFormToAlternatingL2_norm_sq_le_of_pointwise g (F s) _ hpt
    rw [Nat.factorial_two, Nat.cast_ofNat] at hL2
    have hsq : ‖smoothFormToAlternatingL2 g 2 (F s)‖ ≤ Real.sqrt V * (Cρ * A3 * s ^ 2 * ‖β‖) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ Cρ * A3 * s ^ 2 * ‖β‖),
        ← Real.sqrt_mul hV]
      exact Real.sqrt_le_sqrt hL2
    refine hsq.trans ?_
    have : Real.sqrt V * (Cρ * A3 * s ^ 2 * ‖β‖) ≤ Real.sqrt V * (Cρ * A3 + A5) * ‖β‖ * s ^ 2 := by
      have hA : Cρ * A3 ≤ Cρ * A3 + A5 := le_add_of_nonneg_right hA50
      have := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ Real.sqrt V * s ^ 2 * ‖β‖)
      nlinarith
    exact this
  have hF4 : ∀ s ∈ Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacianTwoForm g o +
        c₀ • (LinearMap.id : DifferentialForm 𝓘(ℝ, E) M 2 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 2)) ^ 2)
        (F s))‖ ≤ Real.sqrt V * (Cρ * A3 + A5) * ‖β‖ := by
    intro s hs
    have hFfun : (fun x' => F s x') = fun x' => R s x' y b := funext (hFv s hs.1)
    have hpt : ∀ x', metricExteriorInnerAt g x'
        ((((metricHodgeLaplacianTwoForm g o +
          c₀ • (LinearMap.id : DifferentialForm 𝓘(ℝ, E) M 2 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 2)) ^ 2)
          (F s)) x')
        ((((metricHodgeLaplacianTwoForm g o +
          c₀ • (LinearMap.id : DifferentialForm 𝓘(ℝ, E) M 2 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 2)) ^ 2)
          (F s)) x') ≤ (A5 * ‖β‖) ^ 2 := by
      intro x'
      have hc := congrFun (metricHodgeLaplacianTwoForm_add_smul_pow_coe g o c₀ 2 (F s)) x'
      rw [hc, hFfun]
      have h5 := hA5 s hs y x' β
      exact key _ _ (metricExteriorInnerAt_self_nonneg g x' _) h5
    have hL2 := smoothFormToAlternatingL2_norm_sq_le_of_pointwise g _ _ hpt
    rw [Nat.factorial_two, Nat.cast_ofNat] at hL2
    have hsq : ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          c₀ • (LinearMap.id : DifferentialForm 𝓘(ℝ, E) M 2 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 2)) ^ 2)
          (F s))‖ ≤ Real.sqrt V * (A5 * ‖β‖) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ A5 * ‖β‖),
        ← Real.sqrt_mul hV]
      exact Real.sqrt_le_sqrt hL2
    refine hsq.trans ?_
    have hA : A5 ≤ Cρ * A3 + A5 := le_add_of_nonneg_left (by positivity)
    have := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ Real.sqrt V * ‖β‖)
    nlinarith
  -- the strong L² equation
  let Df : ℝ → DifferentialForm 𝓘(ℝ, E) M 2 := fun r => F r - metricHodgeLaplacianTwoForm g o (P r)
  have hPfun : ∀ r : ℝ, 0 < r → (fun x' => P r x') = fun x' => G r x' y b := fun r hr =>
    funext (hPv r hr)
  have hDf : ∀ r : ℝ, 0 < r → ∀ x', Df r x' =
      @HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x' [⋀^Fin 2]→L[ℝ] ℝ)
        (TangentSpace 𝓘(ℝ, E) x' [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x' [⋀^Fin 2]→L[ℝ] ℝ) _
        (R r x' y b) (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (fun x'' => G r x'' y b) x' - metricTwoFormCurvaturePotential g x' (G r x' y b)) := by
    intro r hr x'
    show (F r - metricHodgeLaplacianTwoForm g o (P r)) x' = _
    rw [DifferentialForm.sub_apply, metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, hPfun r hr, hFv r hr x',
      hPv r hr x']
    congr 1
    have hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x' [⋀^Fin 2]→L[ℝ] ℝ, (-1 : ℝ) • -v = v := fun v => by
      ext u
      simp
    exact hneg _
  have hDsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, Df z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) := by
    have h := (hJ y b).2.add_bundle (contMDiffOn_twoFormGen_partial g (isOpen_Ioi.prod isOpen_univ)
      (σ := fun r x' => G r x' y b) (hJ y b).1)
    refine h.congr (fun z hz => ?_)
    rw [hDf z.1 hz.1 z.2]
  have hd : ∀ r ∈ Ioi (0 : ℝ), ∀ x' : M, HasDerivAt (fun r' => P r' x') (Df r x') r := by
    intro r hr x'
    rw [hDf r hr x']
    refine ((hheat r hr y b).2 x').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    exact hPv r' hr' x'
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => smoothFormToAlternatingL2 g 2 (P r))
      (smoothFormToAlternatingL2 g 2 (F s) -
        smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (P s))) s := by
    intro s hs
    have h := hasDerivAt_smoothFormToAlternatingL2_of_contMDiffOn g P Df isOpen_Ioi hDsm hd hs.1
    rwa [map_sub] at h
  -- terminal regularity
  have hsm2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (((metricHodgeLaplacianTwoForm g o +
        c₀ • (LinearMap.id : DifferentialForm 𝓘(ℝ, E) M 2 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 2)) ^ 2)
          (P z.1)) z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) := by
    have h1 := contMDiffOn_twoFormShiftedGen_partial g c₀ (isOpen_Ioi.prod isOpen_univ)
      (σ := fun r x' => G r x' y b) (hJ y b).1
    have h2 := contMDiffOn_twoFormShiftedGen_partial g c₀ (isOpen_Ioi.prod isOpen_univ)
      (σ := fun r => twoFormShiftedGen g c₀ (fun x' => G r x' y b)) h1
    refine h2.congr (fun z hz => ?_)
    have hc := congrFun (metricHodgeLaplacianTwoForm_add_smul_pow_coe g o c₀ 2 (P z.1)) z.2
    rw [hc, hPfun z.1 hz.1]
    rfl
  have hterm : ContinuousWithinAt (fun s => smoothFormToAlternatingL2 g 2
      (((metricHodgeLaplacianTwoForm g o +
        c₀ • (LinearMap.id : DifferentialForm 𝓘(ℝ, E) M 2 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 2)) ^ 2)
          (P s))) (Iic t) t :=
    ((continuousOn_smoothFormToAlternatingL2_of_contMDiffOn g _ isOpen_Ioi hsm2).continuousAt
      (Ioi_mem_nhds ht.1)).continuousWithinAt
  -- the shifted initial limit and the engine
  have hlim := tendsto_twoFormHeat_shifted_glued_column g o W G hP4 hP1 hP2x y β P hPv ht.1 x
  have hE := heng (Real.sqrt V * (Cρ * A3 + A5) * ‖β‖) (by positivity) P F t ht.1 ht.2 hderiv
    hF2 hF4 hterm x _ hlim
  rw [hPv t ht.1 x] at hE
  calc _ ≤ (C₀ * (Real.sqrt V * (Cρ * A3 + A5) * ‖β‖) * t) ^ 2 := hE
    _ = (C₀ * (Real.sqrt V * (Cρ * A3raw + A5raw)) * t ^ (rate + 1) * ‖β‖) ^ 2 := by
      dsimp [A3, A5]
      rw [pow_succ]
      ring


/-- The linear-error specialization of the rate-preserving comparison. -/
theorem exists_twoForm_parametrix_heatKernel_sub_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))
    (hheat : ∀ s : ℝ, 0 < s → ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun x => (⟨x, G s x y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) ∧
        ∀ x : M, HasDerivAt (F := TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (fun s' => G s' x y b)
          (@HAdd.hAdd (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (R s x y b)
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun x' => G s x' y b) x - metricTwoFormCurvaturePotential g x (G s x y b))) s)
    (hP3 : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        ‖W.transfer 2 (R s) x y‖ ≤ A * s ^ 2)
    (hP4 : ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (h : DifferentialForm 𝓘(ℝ, E) M 2),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (G s x y b)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (h y) b)))
    (hP1 : ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hP2x : ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : M,
        ∫ x, ‖W.transfer 2 (G s) x y‖ ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A)
    (hJ : ∀ (y : M) (b : E [⋀^Fin 2]→L[ℝ] ℝ),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, G z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : ℝ × M => (⟨z.2, R z.1 z.2 y b⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ))) (Ioi 0 ×ˢ univ))
    (hI : ∀ c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (y x : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          c₁ • σ x - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
            metricTwoFormCurvaturePotential g x (σ x))
        Real.sqrt (metricExteriorInnerAt g x ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)
          ((Λ₀^[2]) (fun x' => R s x' y (W.ρ 2 y β)) x)) ≤ A * ‖β‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
      (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g x).inner
        (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β)))
        (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β))) ≤
          (C * t * ‖β‖) ^ 2 := by
  simpa only [Nat.zero_add, pow_zero, mul_one, pow_one] using
    exists_twoForm_parametrix_heatKernel_sub_pow_le g o W G R hheat 0 hP3 hP4 hP1 hP2x hJ
      (by simpa only [pow_zero, mul_one] using hI)

end TwoFormParametrixHeatKernel


end IndexTheory
