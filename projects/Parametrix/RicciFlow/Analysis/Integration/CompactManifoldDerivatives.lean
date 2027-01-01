/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
import RicciFlow.Geometry.Operator.Laplacian.FiniteRegularity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiation of compact manifold kernel integrals

Actual first and second coordinate derivatives, the time derivative at a fixed
sample measure, and the canonical Levi-Civita Laplacian commute with the integral.
The kernel is smooth on its original open spatial domain; the sample weight is
only continuous. Integrability of the differentiated kernels is proved explicitly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Integration
variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem fderiv_fst_contMDiffOn {U : Set E} (hU : IsOpen U)
    {f : E × N → V}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) ∞ f (U ×ˢ univ)) :
    ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, E →L[ℝ] V) ∞
      (fun p : E × N => fderiv ℝ (fun x => f (x, p.2)) p.1) (U ×ˢ univ) := by
  intro p hp
  exact ((hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).fderiv_fst
    (m := ∞) (by simp)).contMDiffWithinAt

/-- Actual derivative of a weighted smooth kernel integral over a compact sample manifold. -/
theorem hasFDerivAt_integral_smul_continuous {U : Set E} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasure μ] (f : E × N → V)
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) ∞ f (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ y, φ y • f (z, y) ∂μ)
      (∫ y, φ y • fderiv ℝ (fun z => f (z, y)) x ∂μ) x := by
  apply hasFDerivAt_integral_compactOn μ hU
    (fun z y => φ y • f (z, y))
    (fun z y => φ y • fderiv ℝ (fun w => f (w, y)) z)
  · exact (hφ.comp continuous_snd).continuousOn.smul hf.continuousOn
  · exact (hφ.comp continuous_snd).continuousOn.smul
      (fderiv_fst_contMDiffOn hU hf).continuousOn
  · intro z hz y
    have hs : ContDiffOn ℝ ∞ (fun w => f (w, y)) U :=
      (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hw => ⟨hw, mem_univ _⟩)).contDiffOn
    exact (((hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).const_smul _
  · exact hx

/-- The actual time derivative of a smooth kernel is integrable against a continuous weight. -/
theorem integrable_mul_deriv_continuous {T : Set ℝ} (hT : IsOpen T)
    (μ : Measure N) [IsFiniteMeasure μ] (f : ℝ × N → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ f (T ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ T) :
    Integrable (fun y => φ y * deriv (fun r => f (r, y)) t) μ := by
  have hc : Continuous (fun y => φ y * deriv (fun r => f (r, y)) t) := by
    rw [← continuousOn_univ]
    have hd : ContinuousOn (fun p : ℝ × N => deriv (fun r => f (r, p.2)) p.1)
        (T ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
        (fderiv_fst_contMDiffOn hT hf).continuousOn
    exact ((hφ.comp continuous_snd).continuousOn.mul hd).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

/-- The time derivative at fixed sample measure is the integral of the actual kernel derivative. -/
theorem hasDerivAt_integral_mul_continuous {T : Set ℝ} (hT : IsOpen T)
    (μ : Measure N) [IsFiniteMeasure μ] (f : ℝ × N → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ f (T ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt (fun r => ∫ y, φ y * f (r, y) ∂μ)
      (∫ y, φ y * deriv (fun r => f (r, y)) t ∂μ) t := by
  have hi : Integrable (fun y => φ y • fderiv ℝ (fun r => f (r, y)) t) μ := by
    have hc : Continuous (fun y => φ y • fderiv ℝ (fun r => f (r, y)) t) := by
      rw [← continuousOn_univ]
      exact ((hφ.comp continuous_snd).continuousOn.smul
        (fderiv_fst_contMDiffOn hT hf).continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩)
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hd := (hasFDerivAt_integral_smul_continuous hT μ f hf φ hφ ht).hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at hd
  exact hd

variable [FiniteDimensional ℝ E]
omit [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] in
private theorem partialDeriv_fst_contMDiffOn {U : Set E} (hU : IsOpen U)
    {f : E × N → ℝ}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ univ))
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞
      (fun p : E × N => partialDeriv i (fun x => f (x, p.2)) p.1) (U ×ˢ univ) :=
  (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E i)).contDiff.contMDiff.comp_contMDiffOn
    (fderiv_fst_contMDiffOn hU hf)

/-- First coordinate derivatives commute with the actual weighted integral. -/
theorem partialDeriv_integral_mul_continuous {U : Set E} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasure μ] (f : E × N → ℝ)
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) (i : Fin (Module.finrank ℝ E))
    {x : E} (hx : x ∈ U) :
    partialDeriv i (fun z => ∫ y, φ y * f (z, y) ∂μ) x =
      ∫ y, φ y * partialDeriv i (fun z => f (z, y)) x ∂μ := by
  have hi : Integrable (fun y => φ y • fderiv ℝ (fun z => f (z, y)) x) μ := by
    have hc : Continuous (fun y => φ y • fderiv ℝ (fun z => f (z, y)) x) := by
      rw [← continuousOn_univ]
      exact ((hφ.comp continuous_snd).continuousOn.smul
        (fderiv_fst_contMDiffOn hU hf).continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hx, mem_univ _⟩)
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  change (fderiv ℝ (fun z => ∫ y, φ y • f (z, y) ∂μ) x) (chartModelBasis E i) = _
  rw [(hasFDerivAt_integral_smul_continuous hU μ f hf φ hφ hx).fderiv,
    ContinuousLinearMap.integral_apply hi]
  rfl

/-- Second coordinate derivatives commute with the actual weighted integral. -/
theorem two_partialDeriv_integral_mul_continuous {U : Set E} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasure μ] (f : E × N → ℝ)
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) (i j : Fin (Module.finrank ℝ E))
    {x : E} (hx : x ∈ U) :
    partialDeriv i (partialDeriv j (fun z => ∫ y, φ y * f (z, y) ∂μ)) x =
      ∫ y, φ y * partialDeriv i (partialDeriv j (fun z => f (z, y))) x ∂μ := by
  have he : partialDeriv j (fun z => ∫ y, φ y * f (z, y) ∂μ) =ᶠ[𝓝 x]
      (fun z => ∫ y, φ y * partialDeriv j (fun w => f (w, y)) z ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact partialDeriv_integral_mul_continuous hU μ f hf φ hφ j hz
  change (fderiv ℝ _ x) (chartModelBasis E i) = _
  rw [he.fderiv_eq]
  exact partialDeriv_integral_mul_continuous hU μ
    (fun p => partialDeriv j (fun z => f (z, p.2)) p.1)
    (partialDeriv_fst_contMDiffOn hU hf j) φ hφ i hx



omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_weighted_slice {U : Set E} {f : E × N → ℝ}
    (μ : Measure N) [IsFiniteMeasure μ]
    (hf : ContinuousOn f (U ×ˢ univ)) (φ : N → ℝ) (hφ : Continuous φ)
    {x : E} (hx : x ∈ U) : Integrable (fun y => φ y * f (x, y)) μ := by
  have hc : Continuous (fun y => φ y * f (x, y)) := by
    rw [← continuousOn_univ]
    exact ((hφ.comp continuous_snd).continuousOn.mul hf).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hx, mem_univ _⟩)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

variable {H' M : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] [T2Space M]
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped BigOperators

/-- The actual canonical Laplacian commutes with a smooth compact kernel integral.
The sample weight is only continuous and the spatial domain may be a proper open set. -/
private theorem laplacian_integral_data {U : Set M} (hU : IsOpen U)
    (g : SmoothRiemannianMetric I M) (μ : Measure N) [IsFiniteMeasure μ]
    (k : M × N → ℝ) (hk : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) {x : M} (hx : x ∈ U) :
    Integrable (fun y => φ y * laplacian (LeviCivita g) g (fun z => k (z, y)) x) μ ∧
    laplacian (LeviCivita g) g (fun z => ∫ y, φ y * k (z, y) ∂μ) x =
      ∫ y, φ y * laplacian (LeviCivita g) g (fun z => k (z, y)) x ∂μ := by
  classical
  let κ := extChartAt I x
  let W := κ.target ∩ κ.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hxW : κ x ∈ W := ⟨mem_extChartAt_target x, by
    change κ.symm (κ x) ∈ U
    rwa [κ.left_inv (mem_extChartAt_source x)]⟩
  let f : E × N → ℝ := fun p => k (κ.symm p.1, p.2)
  have hf : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, ℝ) ∞ f (W ×ˢ univ) :=
    hk.comp (((contMDiffOn_extChartAt_symm x).comp contMDiffOn_fst
      (fun _ hz => hz.1.1)).prodMk contMDiffOn_snd)
      (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hki (y : N) : ContMDiffOn I 𝓘(ℝ, ℝ) 2 (fun z => k (z, y)) U :=
    (hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hz => ⟨hz, mem_univ _⟩)).of_le (by simp)
  have hI : ContMDiffOn I 𝓘(ℝ, ℝ) 2 (fun z => ∫ y, φ y * k (z, y) ∂μ) U :=
    (hk.integral_smul_continuous hU μ k φ hφ).of_le (by simp)
  let D (i : Fin (Module.finrank ℝ E)) (y : N) := partialDeriv i (fun z => f (z, y)) (κ x)
  let DD (i j : Fin (Module.finrank ℝ E)) (y : N) :=
    partialDeriv i (partialDeriv j (fun z => f (z, y))) (κ x)
  have hD (i : Fin (Module.finrank ℝ E)) : Integrable (fun y => φ y * D i y) μ :=
    integrable_weighted_slice μ (partialDeriv_fst_contMDiffOn hW hf i).continuousOn φ hφ hxW
  have hDD (i j : Fin (Module.finrank ℝ E)) : Integrable (fun y => φ y * DD i j y) μ :=
    integrable_weighted_slice μ
      (partialDeriv_fst_contMDiffOn hW (partialDeriv_fst_contMDiffOn hW hf j) i).continuousOn
      φ hφ hxW
  let a (i j : Fin (Module.finrank ℝ E)) := chartInvGramMatrix g x x i j
  let b (i j l : Fin (Module.finrank ℝ E)) := chartChristoffel g x i j l (κ x)
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun y => a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y))) μ :=
    ((hDD i j).sub (integrable_finsetSum _ (fun l _ => (hD l).const_mul _))).const_mul _
  have heq (y : N) :
      (∑ i, ∑ j, a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y))) =
        φ y * laplacian (LeviCivita g) g (fun z => k (z, y)) x := by
    rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g x hU (hki y) hx
      (mem_chart_source _ _)]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def]
    change a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y)) =
      φ y * (a i j * (DD i j y - ∑ l, b i j l * D l y))
    simp only [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro l _
      ring
  refine ⟨(integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))).congr
      (Filter.Eventually.of_forall heq), ?_⟩
  calc
    _ = ∑ i, ∑ j, a i j *
        ((∫ y, φ y * DD i j y ∂μ) - ∑ l, b i j l * (∫ y, φ y * D l y ∂μ)) := by
      rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g x hU hI hx
        (mem_chart_source _ _)]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [chartHessianTensor_def, chartIteratedPartialDeriv_def]
      change partialDeriv i (partialDeriv j (fun z => ∫ y, φ y * f (z, y) ∂μ)) (κ x) -
        ∑ l, b i j l * partialDeriv l (fun z => ∫ y, φ y * f (z, y) ∂μ) (κ x) = _
      rw [two_partialDeriv_integral_mul_continuous hW μ f hf φ hφ i j hxW]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [partialDeriv_integral_mul_continuous hW μ f hf φ hφ l hxW]
    _ = ∫ y, ∑ i, ∑ j, a i j * (φ y * DD i j y - ∑ l, b i j l * (φ y * D l y)) ∂μ := by
      symm
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_sub (hDD i j)
        (integrable_finsetSum _ (fun l _ => (hD l).const_mul _)),
        integral_finsetSum _ (fun l _ => (hD l).const_mul _)]
      simp_rw [integral_const_mul]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall heq)


/-- The actual canonical Laplacian of the smooth kernel is integrable
against a continuous weight. -/
theorem integrable_mul_laplacian_continuous {U : Set M} (hU : IsOpen U)
    (g : SmoothRiemannianMetric I M) (μ : Measure N) [IsFiniteMeasure μ]
    (k : M × N → ℝ) (hk : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) {x : M} (hx : x ∈ U) :
    Integrable (fun y => φ y * laplacian (LeviCivita g) g (fun z => k (z, y)) x) μ :=
  (laplacian_integral_data hU g μ k hk φ hφ hx).1

/-- The canonical Laplacian commutes with the actual compact integral of a smooth kernel. -/
theorem laplacian_integral_mul_continuous {U : Set M} (hU : IsOpen U)
    (g : SmoothRiemannianMetric I M) (μ : Measure N) [IsFiniteMeasure μ]
    (k : M × N → ℝ) (hk : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) {x : M} (hx : x ∈ U) :
    laplacian (LeviCivita g) g (fun z => ∫ y, φ y * k (z, y) ∂μ) x =
      ∫ y, φ y * laplacian (LeviCivita g) g (fun z => k (z, y)) x ∂μ :=
  (laplacian_integral_data hU g μ k hk φ hφ hx).2

end RicciFlow.Analysis.Integration
