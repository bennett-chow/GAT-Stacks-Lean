/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRankOneGramImprovement
import RicciFlow.Bamler.Structure.OriginalRowUnitRescaling
import RicciFlow.Bamler.Structure.OneCoordinateWedgeContinuation
import RicciFlow.Bamler.Structure.StrongBranchOldSliceEnergy
import RicciFlow.Bamler.Structure.StoppingCostBandError
import RicciFlow.Analysis.Heat.Evolving.ConjugateDeviationScaling
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # The rank-one strict Gram improvement at a passing radius

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates` and
`Prop_Transformation_Theorem`, case `k = 1`. At a passing radius `r` the
normalized first shifted original coordinate is rescaled by `c = r⁻²`. The checked
unit estimate `one_coordinate_gram_error_le_actual_wedge_evolution` bounds its Gram
error by the unit band heat error and a power of `Tlarge`. The band heat error is
the physical one of `original_row_stopping_cost_band_heat_error_le` at the outer
radius `R = sqrt(Tlarge) r`, and the prefix integral there is bounded through the
old-slice energy `strongBranch_old_slice_energy_lt` of the strong branch.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Geometry.Operator DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure

/-- On a probability space, an `L²` bound gives the same `L¹` bound. -/
theorem rankOne_integral_le_of_integral_sq_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) {A : ℝ} (hA : 0 < A)
    (h : ∫ x, f x ^ 2 ∂ν ≤ A ^ 2) : ∫ x, f x ∂ν ≤ A := by
  have hpt : ∀ x, f x ≤ f x ^ 2 / (2 * A) + A / 2 := by
    intro x
    have h2A : 0 < 2 * A := by positivity
    rw [div_add_div _ _ h2A.ne' (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (f x - A)]
  have hint : Integrable (fun x => f x ^ 2 / (2 * A) + A / 2) ν :=
    (hf2.div_const _).add (integrable_const _)
  calc ∫ x, f x ∂ν ≤ ∫ x, (f x ^ 2 / (2 * A) + A / 2) ∂ν := integral_mono hf hint hpt
    _ = (∫ x, f x ^ 2 ∂ν) / (2 * A) + A / 2 := by
        rw [integral_add (hf2.div_const _) (integrable_const _), integral_div,
          integral_const]
        simp
    _ ≤ A ^ 2 / (2 * A) + A / 2 := by gcongr
    _ = A := by field_simp; ring

section Generic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- A slice of a jointly smooth family on `J × M` is differentiable. -/
theorem rankOne_slice_mdifferentiable {J : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {τ : ℝ} (hτ : τ ∈ J) : MDifferentiable I 𝓘(ℝ, ℝ) (u τ) := by
  have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) := by
    apply contMDiffOn_univ.mp
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ ↦ ⟨hτ, mem_univ _⟩)
  exact h.mdifferentiable (by simp)

/-- Kernel evolution is homogeneous in the initial datum. -/
theorem rankOne_kernelEvolution_const_mul (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s : ℝ) (φ : M → ℝ) (a t : ℝ) (x : M) :
    kernelEvolution g K s (fun y => a * φ y) t x = a * kernelEvolution g K s φ t x := by
  unfold kernelEvolution
  split_ifs
  · rfl
  · rw [← integral_const_mul]
    congr 1
    funext y
    ring

omit [T2Space M] [CompactSpace M] in
/-- The unit-scale gradient length of rescaled coordinates is the physical one. -/
theorem rankOne_unit_regularizedGradientLength (g : ℝ → SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) (t : ℝ) {ι : Type*} (w : ι → ℝ → M → ℝ) (i : ι) (s : ℝ) (x : M)
    (hw : MDifferentiableAt I 𝓘(ℝ) (w i (t + s / c)) x) :
    regularizedGradientLength (rescaledMetricFamily g c hc t)
      (rescaledSplittingCoordinates c t w i) 0 s x =
    regularizedGradientLength g (w i) 0 (t + s / c) x := by
  have h : normGradSqFun (rescaledMetricFamily g c hc t s)
      (rescaledSplittingCoordinates c t w i s) x =
      normGradSqFun (g (t + s / c)) (w i (t + s / c)) x :=
    rescaled_gradient_pairing g hc t w s x i i hw hw
  simp only [regularizedGradientLength, h]

/-- The unit-scale slice energy of rescaled coordinates is the physical one. -/
theorem rankOne_unit_slice_normGradSq (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {c : ℝ} (hc : 0 < c) (t : ℝ) (q : M) {ι : Type*}
    (w : ι → ℝ → M → ℝ) (i : ι) (s : ℝ)
    (hw : ∀ x, MDifferentiableAt I 𝓘(ℝ) (w i (t + s / c)) x) :
    (∫ x, normGradSqFun (rescaledMetricFamily g c hc t s)
        (rescaledSplittingCoordinates c t w i s) x
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s) =
      ∫ x, normGradSqFun (g (t + s / c)) (w i (t + s / c)) x
        ∂conjugateKernelMeasure g K t q (t + s / c) := by
  have hμ := conjugateKernelMeasure_rescaled g K hc t t (t + s / c) q
  have hback : c * (t + s / c - t) = s := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  rw [hback, sub_self, mul_zero] at hμ
  rw [hμ]
  apply integral_congr_ae
  filter_upwards with x
  exact rescaled_gradient_pairing g hc t w s x i i (hw x) (hw x)

end Generic

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- **Rank-one strict Gram improvement.** -/
theorem originalRankOneGramImprovement : OriginalRankOneGramImprovementStatement.{u, uE} := by
  intro A F
  obtain ⟨η₀, hη₀, hη₀10, hen⟩ := strongBranch_old_slice_energy_lt.{uE, uE, u}
  refine ⟨min η₀ (1 / 20), lt_min hη₀ (by norm_num), min_le_right _ _, ?_⟩
  intro κ hκ
  have hκ0 : 0 < κ := hκ.1
  have hκη : κ ≤ η₀ := hκ.2.trans (min_le_left _ _)
  have hκ20 : κ ≤ 1 / 20 := hκ.2.trans (min_le_right _ _)
  obtain ⟨Cw, C, hCw, hC, hw⟩ :=
    one_coordinate_gram_error_le_actual_wedge_evolution.{uE, uE, u} 4 κ
      ⟨hκ0, by linarith only [hκ20]⟩
  have hκinv : 20 ≤ κ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hκ0]; linarith only [hκ20]
  have hL : 0 < κ⁻¹ - κ := by linarith only [hκinv, hκ20]
  have hC0 : 0 < C := by linarith only [hC]
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (κ / (4 * (κ⁻¹ - κ) * C)) ^ 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hW : 0 < Cw + Real.sqrt (2 / κ) := by positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ε / (4 * (Cw + Real.sqrt (2 / κ))) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  obtain ⟨Tlarge, hTdef⟩ : ∃ T : ℝ, T = max (2 * κ⁻¹ + 1) (θ ^ (-10 : ℝ)) := ⟨_, rfl⟩
  have hT1 : 2 * κ⁻¹ + 1 ≤ Tlarge := hTdef ▸ le_max_left _ _
  have hTθ : θ ^ (-10 : ℝ) ≤ Tlarge := hTdef ▸ le_max_right _ _
  have hTκ : 2 * κ⁻¹ < Tlarge := by linarith only [hT1]
  have hTge1 : 1 ≤ Tlarge := by linarith only [hT1, hκinv]
  have hT0 : 0 < Tlarge := by linarith only [hTge1]
  have hRw : 2 * ((Cw + Real.sqrt (2 / κ)) * Tlarge ^ (κ / 2 - 1 / 6)) ≤ ε / 2 := by
    have h1 : Tlarge ^ (κ / 2 - 1 / 6) ≤ Tlarge ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hTge1 (by linarith only [hκ20])
    have h2 : Tlarge ^ (-(1 / 10) : ℝ) ≤ (θ ^ (-10 : ℝ)) ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hTθ (by norm_num)
    have h3 : (θ ^ (-10 : ℝ)) ^ (-(1 / 10) : ℝ) = θ := by
      rw [← Real.rpow_mul hθ.le]; norm_num
    have h4 : Tlarge ^ (κ / 2 - 1 / 6) ≤ θ := h1.trans (h2.trans h3.le)
    calc 2 * ((Cw + Real.sqrt (2 / κ)) * Tlarge ^ (κ / 2 - 1 / 6))
        ≤ 2 * ((Cw + Real.sqrt (2 / κ)) * θ) := by gcongr
      _ = ε / 2 := by rw [hθdef]; field_simp; ring
  obtain ⟨b, hb, hbcap, hw⟩ := hw Tlarge hTκ
  have hbκ : b ≤ κ / 2 := hbcap.trans (min_le_left _ _)
  have hbT : b ≤ (2 * Tlarge)⁻¹ := hbcap.trans (min_le_right _ _)
  have hb1 : b < 1 := by linarith only [hbκ, hκ20]
  obtain ⟨A', hA'def⟩ : ∃ A' : ℝ, A' = Real.sqrt (10 * Tlarge ^ κ) := ⟨_, rfl⟩
  have hA' : 0 < A' := by rw [hA'def]; positivity
  have hA'sq : A' ^ 2 = 10 * Tlarge ^ κ := by
    rw [hA'def, Real.sq_sqrt (by positivity)]
  refine ⟨min (1 / 2) (min (κ / Tlarge) (ε / (2 * A'))),
    ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _⟩, ?_⟩
  intro σ hσ
  have hσ0 : 0 < σ := hσ.1
  have hσT : σ * Tlarge ≤ κ := by
    have h := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hT0] at h
  have hσA : σ * A' ≤ ε / 2 := by
    have h := hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hsqT : 1 ≤ Real.sqrt Tlarge := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hTge1
  refine ⟨min (1 / 10) (min ((10 * Real.sqrt Tlarge)⁻¹) (κ * b / 8)),
    ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _⟩,
    1 / 512, by norm_num, le_rfl, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq g z M1 M2 r hr hpass
    hbranch
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hr0 : 0 < r := hr.1
  have hr10 : r ≤ 1 / 10 := hr.2.trans (min_le_left _ _)
  have hrT : r ≤ (10 * Real.sqrt Tlarge)⁻¹ :=
    hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrb : r ≤ κ * b / 8 := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2b' : r ^ 2 ≤ κ * b / 80 := by
    have h := mul_le_mul hr10 hrb hr0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith only [h]
  have hr2b : r ^ 2 / b ≤ κ / 80 := by
    rw [div_le_iff₀ hb]; linarith only [hr2b']
  have hκr : κ⁻¹ * r ^ 2 ≤ 1 / 80 := by
    calc κ⁻¹ * r ^ 2 ≤ κ⁻¹ * (κ / 80) := by
          gcongr; linarith only [hr2b', mul_le_mul_of_nonneg_left hb1.le hκ0.le]
      _ = 1 / 80 := by field_simp
  have hbinv : b⁻¹ * r ^ 2 ≤ 1 / 80 := by
    rw [inv_mul_eq_div]; linarith only [hr2b, hκ20]
  have h4κb : (κ / 4)⁻¹ * (r ^ 2 / b) ≤ 1 / 20 := by
    calc (κ / 4)⁻¹ * (r ^ 2 / b) ≤ (κ / 4)⁻¹ * (κ / 80) := by gcongr
      _ = 1 / 20 := by field_simp; norm_num
  -- the outer radius `R = sqrt(Tlarge) r`
  have hsqT0 : 0 < Real.sqrt Tlarge := by positivity
  have hR2 : (Real.sqrt Tlarge * r) ^ 2 = Tlarge * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT0.le]
  have hRr : r ≤ Real.sqrt Tlarge * r := le_mul_of_one_le_left hr0.le hsqT
  have hR10 : Real.sqrt Tlarge * r ≤ 1 / 10 := by
    calc Real.sqrt Tlarge * r ≤ Real.sqrt Tlarge * (10 * Real.sqrt Tlarge)⁻¹ := by gcongr
      _ = 1 / 10 := by field_simp
  have hTr2 : Tlarge * r ^ 2 ≤ 1 / 100 := by
    rw [← hR2]; nlinarith only [hR10, hRr, hr0]
  -- the energy radius `Rb = r / sqrt b`
  obtain ⟨Rb, hRbdef⟩ : ∃ Rb : ℝ, Rb = Real.sqrt (r ^ 2 / b) := ⟨_, rfl⟩
  have hRb2 : Rb ^ 2 = r ^ 2 / b := by rw [hRbdef, Real.sq_sqrt (by positivity)]
  have hrRb : r ≤ Rb := by
    rw [hRbdef]; exact Real.le_sqrt_of_sq_le (le_div_self hr2.le hb hb1.le)
  have hRb1 : Rb ≤ 1 := by
    rw [hRbdef, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith only [hr2b, hκ20])
  have hRRb : Tlarge * r ^ 2 ≤ Rb ^ 2 := by
    rw [hRb2, le_div_iff₀ hb]
    have h : b * (2 * Tlarge) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hbT (by positivity : (0 : ℝ) ≤ 2 * Tlarge)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    nlinarith only [h, hr2]
  -- the original row
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hgX : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hδ512 : δ ≤ 1 / 512 := hδ.2
  have hδinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]; linarith only [hδ512]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have ha3 : X.kernelStart ≤ -3 := by linarith only [haδ, hδinv]
  have hDsplit : Icc (-3 : ℝ) (-1) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, hδ512]
  have hy0s : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y 0)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
    (hy.smooth 0).mono (prod_mono hDsplit Subset.rfl)
  have hzs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z 0)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
    hy0s.sub contMDiffOn_const
  have hzh (v : ℝ) (hv : v ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      HasDerivWithinAt (fun s => z 0 s x) (sliceLaplacian g v (z 0 v) x)
        (Icc (-3 : ℝ) (-1)) v := by
    have h := ((hy.heat 0 v (hDsplit hv) x).mono hDsplit).sub_const (y 0 t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (y 0 t q)
      (fun _ => (rankOne_slice_mdifferentiable hy0s hv) _) x).symm
  have hzJ (J : Set ℝ) (hJ3 : J ⊆ Icc (-3 : ℝ) (-1)) :
      (∀ i : Fin 1, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (z i)) (J ×ˢ univ)) ∧
      (∀ (i : Fin 1) (v : ℝ), v ∈ J → ∀ x,
        HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x) J v) :=
    ⟨fun _ => hzs.mono (prod_mono hJ3 Subset.rfl),
      fun _ v hv x => (hzh v (hJ3 hv) x).mono hJ3⟩
  -- the normalizer at `r`
  obtain ⟨B, hBn, -, -, hBdiag, hBnorm⟩ := hbranch r ⟨le_rfl, by linarith only [hr10]⟩
  have hB00 : 0 < B 0 0 := hBn.2.1 0
  refine ⟨B, hBn, ?_, hBdiag, hBnorm⟩
  intro i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  -- time windows inside `[-3, -1]`
  have hκ1 : κ ∈ Ioo (0 : ℝ) 1 := ⟨hκ0, by linarith only [hκ20]⟩
  have hsplitκ : Icc (splittingStart t κ r) (splittingEnd t κ r) ⊆ Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, mem_Icc] at hv ⊢
    constructor <;> nlinarith only [hv.1, hv.2, hκr, ht.1, ht.2, hκ0, hr2]
  have hsplitb : Icc (splittingStart t b r) (splittingEnd t b r) ⊆ Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, mem_Icc] at hv ⊢
    constructor <;> nlinarith only [hv.1, hv.2, hbinv, ht.1, ht.2, hb, hr2]
  have hEwin : Icc (splittingStart t (κ / 4) Rb) t ⊆ Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, mem_Icc, hRb2] at hv ⊢
    constructor <;> linarith only [hv.1, hv.2, h4κb, ht.1, ht.2]
  have hsκ : X.kernelStart ≤ splittingStart t κ r := by
    have h := hsplitκ ⟨le_rfl, (splitting_time_order (T := t) hκ0 hκ1.2 hr0).1.le⟩
    linarith only [h.1, ha3]
  have hsE : X.kernelStart ≤ splittingStart t (κ / 4) Rb := by
    have h := hEwin ⟨le_rfl, by
      have : 0 ≤ (κ / 4)⁻¹ * Rb ^ 2 := by positivity
      simp only [splittingStart]; linarith only [this]⟩
    linarith only [h.1, ha3]
  have hregE : Ioo (splittingStart t (κ / 4) Rb) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨hsE.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcarE : Icc (splittingStart t (κ / 4) Rb) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ' ⟨hsE.trans hv.1, hv.2.trans ht0⟩)
  -- the transformed first coordinate
  have hws : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (splittingLinearAction B z 0)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
    splittingLinearAction_contMDiffOn z B (hzJ _ subset_rfl).1 0
  have hwd (v : ℝ) (hv : v ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (splittingLinearAction B z 0 v) x :=
    rankOne_slice_mdifferentiable hws hv x
  -- old-slice energy on the strong branch over `[r, Rb]`
  have hbranch' : ∀ r' ∈ Icc r Rb, ∃ Q : Matrix (Fin 1) (Fin 1) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t κ r' q z) Q ∧
      IsStrongSplittingMap g X.kernel t κ r' q (splittingLinearAction Q z) := by
    intro r' hr'
    obtain ⟨Q, h1, h2, -⟩ := hbranch r' ⟨hr'.1, hr'.2.trans hRb1⟩
    exact ⟨Q, h1, h2⟩
  have hE (s : ℝ) (hs1 : t - Rb ^ 2 ≤ s) (hs2 : s ≤ t - r ^ 2) :
      (∫ x, normGradSqFun (g s) (splittingLinearAction B z 0 s) x
        ∂conjugateKernelMeasure g X.kernel t q s) < 10 * ((t - s) / r ^ 2) ^ κ :=
    hen κ hκ0 hκη E E X.data.M 𝓘(ℝ, E) X.domain X.data.S X.data.isSolution X.kernel
      X.kernelStart 0 t r Rb hK hg hsE ht0 hr0 hrRb hregE hcarE q 1 (by norm_num) z
      (hzJ _ hEwin).1 hbranch' B hBn s hs1 hs2 0
  -- the unit rescaling at `(q, t)` by `c = r⁻²`
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (r ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hcr : c * r ^ 2 = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hr2.ne'
  have hcinv : c⁻¹ = r ^ 2 := by rw [hcdef, inv_inv]
  have htcar : t ∈ X.domain.carrier :=
    X.domain.regular_subset (hJ' ⟨by linarith only [ha3, ht.1], ht0⟩)
  have hstartb : X.kernelStart ≤ t - r ^ 2 / b := by
    linarith only [ha3, ht.1, hr2b, hκ20]
  have hregb : Icc (t - r ^ 2 / b) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨hstartb.trans hv.1, hv.2.trans ht0⟩
  obtain ⟨hSu, hKu, hgu, hregu, hcaru⟩ := X.unitRescaling_contract hb hr0 hc hcr htcar
    hstartb (le_of_le_of_eq ht0 htime.symm) hregb hgX
  have hsh := unitRescaled_linearAction_smooth_heat g hc hcr ⟨hb, hb1⟩ hr0 z B
    (hzJ _ hsplitb).1 (hzJ _ hsplitb).2
  have htime_unit (s : ℝ) : t + s / c = t + s * r ^ 2 := by rw [div_eq_mul_inv, hcinv]
  have henu : ∀ s ∈ Icc (-(b⁻¹)) (-1),
      (∫ x, normGradSqFun ((parabolicSolution X.data.S t c hc htcar).base.metric s)
        (rescaledSplittingCoordinates c t (splittingLinearAction B z) 0 s) x
        ∂conjugateKernelMeasure (parabolicSolution X.data.S t c hc htcar).base.metric
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤ 10 * |s| ^ κ := by
    intro s hs
    have hs1 : t - Rb ^ 2 ≤ t + s / c := by
      rw [htime_unit, hRb2]
      have h := mul_le_mul_of_nonneg_right hs.1 hr2.le
      have he : -(b⁻¹) * r ^ 2 = -(r ^ 2 / b) := by ring
      linarith only [h, he]
    have hs2 : t + s / c ≤ t - r ^ 2 := by
      rw [htime_unit]; nlinarith only [hs.2, hr2]
    have hsD : t + s / c ∈ Icc (-3 : ℝ) (-1) := by
      constructor
      · rw [hRb2] at hs1; linarith only [hs1, ht.1, hr2b, hκ20]
      · linarith only [hs2, ht.2, hr2]
    have hslice := rankOne_unit_slice_normGradSq g X.kernel hc t q
      (splittingLinearAction B z) 0 s (hwd _ hsD)
    have h := hE _ hs1 hs2
    have hts : (t - (t + s / c)) / r ^ 2 = |s| := by
      rw [htime_unit, abs_of_nonpos (by linarith only [hs.2])]
      field_simp; ring
    rw [hts] at h
    exact (le_of_eq hslice).trans h.le
  have hnu := unit_normalized_gram_of_normalizer hK hg hc hcr hr0 hκ1 hsκ ht0 q z
    (hzJ _ hsplitκ).1 B hBn 0 0
  simp only [↓reduceIte] at hnu
  have hge := transformedSplittingGramError_eq_unit g X.kernel hc hcr hκ1 q z B
    (hzJ _ hsplitκ).1 0 0
  simp only [↓reduceIte] at hge
  have hwres := hw κ ⟨hκ0, by linarith only [hκ20]⟩ b hb le_rfl E E X.data.M 𝓘(ℝ, E) hdim
    (parabolicSolution X.data.S t c hc htcar) hSu
    (rescaledKernel (Module.finrank ℝ E) X.kernel c t) hKu hgu hregu hcaru q
    (rescaledSplittingCoordinates c t (splittingLinearAction B z) 0) (hsh.1 0) (hsh.2 0)
    henu hnu
  dsimp only at hwres
  -- the physical gradient length of the transformed coordinate is `B₀₀ U1`
  have hWl (v : ℝ) (hv : v ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      regularizedGradientLength g (splittingLinearAction B z 0) 0 v x =
        B 0 0 * regularizedGradientLength g (y 0) 0 v x := by
    have hyd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (y 0 v) x :=
      rankOne_slice_mdifferentiable hy0s hv x
    have hfun : splittingLinearAction B z 0 v = fun x => B 0 0 * (y 0 v x - y 0 t q) := by
      funext x
      simp [splittingLinearAction, z, firstPoleCoordinate, poleShiftedCoordinates]
    have hsub : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun x => y 0 v x - y 0 t q) x :=
      hyd.sub mdifferentiableAt_const
    simp only [regularizedGradientLength, hfun]
    rw [normGradSqFun_const_mul (g v) hsub, normGradSqFun_sub_const (g v) hyd]
    simp only [sq (0 : ℝ), mul_zero, add_zero]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB00.le]
  have hs0D : t - Tlarge * r ^ 2 ∈ Icc (-3 : ℝ) (-1) :=
    ⟨by linarith only [ht.1, hTr2], by linarith only [ht.2, mul_pos hT0 hr2]⟩
  have hcd : t - κ⁻¹ * r ^ 2 ≤ t - κ * r ^ 2 :=
    (splitting_time_order (T := t) hκ0 hκ1.2 hr0).1.le
  obtain ⟨EB1, hEB1⟩ : ∃ e : ℝ, e = ∫ v in (t - κ⁻¹ * r ^ 2)..(t - κ * r ^ 2), ∫ x,
      |regularizedGradientLength g (y 0) 0 v x -
        kernelEvolution g X.kernel (t - Tlarge * r ^ 2)
          (regularizedGradientLength g (y 0) 0 (t - Tlarge * r ^ 2)) v x|
        ∂conjugateKernelMeasure g X.kernel t q v := ⟨_, rfl⟩
  have hphys : (∫ v in (t - κ⁻¹ * r ^ 2)..(t - κ * r ^ 2), ∫ x,
      |regularizedGradientLength g (splittingLinearAction B z 0) 0 v x -
        kernelEvolution g X.kernel (t - Tlarge * r ^ 2)
          (regularizedGradientLength g (splittingLinearAction B z 0) 0
            (t - Tlarge * r ^ 2)) v x|
        ∂conjugateKernelMeasure g X.kernel t q v) = B 0 0 * EB1 := by
    rw [hEB1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hcd] at hv
    have hs0 : regularizedGradientLength g (splittingLinearAction B z 0) 0
        (t - Tlarge * r ^ 2) =
        fun x => B 0 0 * regularizedGradientLength g (y 0) 0 (t - Tlarge * r ^ 2) x :=
      funext (hWl _ hs0D)
    dsimp only
    rw [hs0, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hWl v (hsplitκ hv) x, rankOne_kernelEvolution_const_mul, ← mul_sub, abs_mul,
      abs_of_pos hB00]
  -- transport of the band heat error to unit scale
  have hdev := conjugate_deviation_band_rescaled g X.kernel hc t t (t - Tlarge * r ^ 2)
    (t - κ⁻¹ * r ^ 2) (t - κ * r ^ 2) q
    (regularizedGradientLength g (splittingLinearAction B z 0) 0)
  have escale (a : ℝ) : c * (t - a * r ^ 2 - t) = -a := by
    have h : c * (t - a * r ^ 2 - t) = -(a * (c * r ^ 2)) := by ring
    rw [h, hcr, mul_one]
  have e0 : c * (t - t) = 0 := by ring
  dsimp only at hdev
  rw [escale, escale, escale, e0] at hdev
  have hκorder : -(κ⁻¹) ≤ -κ := by linarith only [hκinv, hκ20]
  have hunit : (∫ s in (-(κ⁻¹))..(-κ), ∫ x,
      |regularizedGradientLength (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t (splittingLinearAction B z) 0) 0 s x -
        kernelEvolution (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) (-Tlarge)
          (regularizedGradientLength (rescaledMetricFamily g c hc t)
            (rescaledSplittingCoordinates c t (splittingLinearAction B z) 0) 0 (-Tlarge)) s x|
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) =
      c * (B 0 0 * EB1) := by
    rw [← hphys, ← hdev]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hκorder] at hs
    have hsD : t + s / c ∈ Icc (-3 : ℝ) (-1) := by
      rw [htime_unit]
      have h1 := mul_le_mul_of_nonneg_right hs.1 hr2.le
      have h2 := mul_le_mul_of_nonneg_right hs.2 hr2.le
      constructor
      · linarith only [h1, hκr, ht.1]
      · nlinarith only [h2, ht.2, hκ0, hr2]
    have hTD : t + -Tlarge / c ∈ Icc (-3 : ℝ) (-1) := by
      rw [htime_unit, neg_mul, ← sub_eq_add_neg]; exact hs0D
    have hfun : regularizedGradientLength (rescaledMetricFamily g c hc t)
        (rescaledSplittingCoordinates c t (splittingLinearAction B z) 0) 0 (-Tlarge) =
        fun x => regularizedGradientLength g (splittingLinearAction B z 0) 0
          (t + -Tlarge / c) x :=
      funext fun x => rankOne_unit_regularizedGradientLength g hc t
        (splittingLinearAction B z) 0 (-Tlarge) x (hwd _ hTD x)
    dsimp only
    rw [hfun]
    apply integral_congr_ae
    filter_upwards with x
    rw [rankOne_unit_regularizedGradientLength g hc t (splittingLinearAction B z) 0 s x
      (hwd _ hsD x)]
  -- the passing test at `R = sqrt(Tlarge) r`
  have hpassR := hpass (Real.sqrt Tlarge * r) ⟨hRr, hR10⟩
  have hband := (original_row_stopping_cost_band_heat_error_le X htime ⟨hδ.1, hδ512⟩ ha hJ
    y hy ht q ⟨hκ0, by linarith only [hκ20]⟩ hTκ.le hσ0 hσT hr0 hR10
    (by linarith only [hTr2]) hpassR).1
  obtain ⟨M1R, hM1R⟩ : ∃ m : ℝ, m = ∫ v in (t - (Real.sqrt Tlarge * r) ^ 2)..
      (t - (Real.sqrt Tlarge * r) ^ 2 / 2), ∫ x, regularizedGradientLength g (y 0) 0 v x
        ∂conjugateKernelMeasure g X.kernel t q v := ⟨_, rfl⟩
  have hband' : EB1 ≤ (κ⁻¹ - κ) * r ^ 2 * (σ / (Real.sqrt Tlarge * r) ^ 2) * M1R := by
    rw [hEB1, hM1R]; exact hband
  -- the prefix integral at `R` through the old-slice energy
  have hg0 : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc X.kernelStart 0) := hg
  have hgD : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc (-3 : ℝ) (-1)) :=
    hg0.mono (Icc_subset_Icc ha3 (by norm_num))
  have hUc := regularizedGradientLength_continuousOn g (splittingLinearAction B z 0) hgD hws 0
  have hM : B 0 0 * M1R ≤ (Real.sqrt Tlarge * r) ^ 2 / 2 * A' := by
    rw [hM1R, ← intervalIntegral.integral_const_mul]
    have hab : t - (Real.sqrt Tlarge * r) ^ 2 ≤ t - (Real.sqrt Tlarge * r) ^ 2 / 2 := by
      nlinarith only [sq_nonneg (Real.sqrt Tlarge * r)]
    have h2T : 2 * r ^ 2 ≤ Tlarge * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hT1, hκinv]) hr2.le
    have hpt : ∀ v ∈ Icc (t - (Real.sqrt Tlarge * r) ^ 2) (t - (Real.sqrt Tlarge * r) ^ 2 / 2),
        B 0 0 * ∫ x, regularizedGradientLength g (y 0) 0 v x
          ∂conjugateKernelMeasure g X.kernel t q v ≤ A' := by
      intro v hv
      rw [hR2] at hv
      have hv1 : t - Rb ^ 2 ≤ v := by linarith only [hv.1, hRRb]
      have hv2 : v ≤ t - r ^ 2 := by linarith only [hv.2, h2T]
      have hvD : v ∈ Icc (-3 : ℝ) (-1) :=
        ⟨by linarith only [hv.1, ht.1, hTr2], by linarith only [hv2, ht.2, hr2]⟩
      have hvt : v ≤ t := by linarith only [hv2, hr2]
      have : IsProbabilityMeasure (conjugateKernelMeasure g X.kernel t q v) :=
        hK.isProbabilityMeasure_conjugate (by linarith only [hvD.1, ha3]) hvt ht0 q
      rw [← integral_const_mul]
      have hcongr : (∫ x, B 0 0 * regularizedGradientLength g (y 0) 0 v x
          ∂conjugateKernelMeasure g X.kernel t q v) =
          ∫ x, regularizedGradientLength g (splittingLinearAction B z 0) 0 v x
            ∂conjugateKernelMeasure g X.kernel t q v :=
        integral_congr_ae (Eventually.of_forall fun x => (hWl v hvD x).symm)
      rw [hcongr]
      have hcont : Continuous (regularizedGradientLength g (splittingLinearAction B z 0) 0 v) :=
        continuousOn_univ.mp
          (ContinuousOn.uncurry_left (sα := Icc (-3 : ℝ) (-1)) (sβ := univ) v hvD hUc)
      have hsq (x : X.data.M) :
          regularizedGradientLength g (splittingLinearAction B z 0) 0 v x ^ 2 =
            normGradSqFun (g v) (splittingLinearAction B z 0 v) x := by
        simp only [regularizedGradientLength]
        rw [Real.sq_sqrt (add_nonneg (normGradSqFun_nonneg _ _ _) (sq_nonneg 0))]
        ring
      apply rankOne_integral_le_of_integral_sq_le
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hA'
      simp only [hsq]
      have h := hE v hv1 hv2
      have hratio : (t - v) / r ^ 2 ≤ Tlarge := by
        rw [div_le_iff₀ hr2]; linarith only [hv.1]
      have hpow : ((t - v) / r ^ 2) ^ κ ≤ Tlarge ^ κ :=
        Real.rpow_le_rpow (div_nonneg (by linarith only [hvt]) hr2.le) hratio hκ0.le
      rw [hA'sq]
      linarith only [h, hpow]
    by_cases hint : IntervalIntegrable (fun v => B 0 0 * ∫ x,
        regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g X.kernel t q v)
        volume (t - (Real.sqrt Tlarge * r) ^ 2) (t - (Real.sqrt Tlarge * r) ^ 2 / 2)
    · calc _ ≤ ∫ v in (t - (Real.sqrt Tlarge * r) ^ 2)..(t - (Real.sqrt Tlarge * r) ^ 2 / 2),
            A' := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hpt
        _ = (Real.sqrt Tlarge * r) ^ 2 / 2 * A' := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · rw [intervalIntegral.integral_undef hint]; positivity
  -- the unit band heat error
  have hR2pos : 0 < (Real.sqrt Tlarge * r) ^ 2 := by positivity
  have hEb : (∫ s in (-(κ⁻¹))..(-κ), ∫ x,
      |regularizedGradientLength (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t (splittingLinearAction B z) 0) 0 s x -
        kernelEvolution (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) (-Tlarge)
          (regularizedGradientLength (rescaledMetricFamily g c hc t)
            (rescaledSplittingCoordinates c t (splittingLinearAction B z) 0) 0 (-Tlarge)) s x|
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤
      (κ⁻¹ - κ) * σ * A' / 2 := by
    rw [hunit]
    have hk : 0 ≤ (κ⁻¹ - κ) * σ * (c * r ^ 2) / (Real.sqrt Tlarge * r) ^ 2 := by positivity
    calc c * (B 0 0 * EB1)
        ≤ c * (B 0 0 * ((κ⁻¹ - κ) * r ^ 2 * (σ / (Real.sqrt Tlarge * r) ^ 2) * M1R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hband' hB00.le) hc.le
      _ = (κ⁻¹ - κ) * σ * (c * r ^ 2) / (Real.sqrt Tlarge * r) ^ 2 * (B 0 0 * M1R) := by
          ring
      _ ≤ (κ⁻¹ - κ) * σ * (c * r ^ 2) / (Real.sqrt Tlarge * r) ^ 2 *
          ((Real.sqrt Tlarge * r) ^ 2 / 2 * A') := mul_le_mul_of_nonneg_left hM hk
      _ = (κ⁻¹ - κ) * σ * A' / 2 := by rw [hcr]; field_simp
  -- the final numerical choice
  have harith : ∀ e : ℝ, e ≤ (κ⁻¹ - κ) * σ * A' / 2 →
      2 * (κ⁻¹ - κ) * C * Real.sqrt (2 * e / (κ⁻¹ - κ) +
        2 * ((Cw + Real.sqrt (2 / κ)) * Tlarge ^ (κ / 2 - 1 / 6))) < κ := by
    intro e he
    have h1 : 2 * e / (κ⁻¹ - κ) ≤ σ * A' := by
      rw [div_le_iff₀ hL]; linarith only [he]
    have h2 : 2 * e / (κ⁻¹ - κ) +
        2 * ((Cw + Real.sqrt (2 / κ)) * Tlarge ^ (κ / 2 - 1 / 6)) ≤ ε := by
      linarith only [h1, hσA, hRw]
    have h3 : Real.sqrt (2 * e / (κ⁻¹ - κ) +
        2 * ((Cw + Real.sqrt (2 / κ)) * Tlarge ^ (κ / 2 - 1 / 6))) ≤
        κ / (4 * (κ⁻¹ - κ) * C) := by
      calc _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt h2
        _ = κ / (4 * (κ⁻¹ - κ) * C) := by rw [hεdef, Real.sqrt_sq (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (κ⁻¹ - κ) * C)
    have h5' : ∀ L' : ℝ, L' ≠ 0 → 2 * L' * C * (κ / (4 * L' * C)) = κ / 2 := by
      intro L' hL'
      have hCne : C ≠ 0 := hC0.ne'
      field_simp; ring
    have h5 := h5' (κ⁻¹ - κ) hL.ne'
    linarith only [h4, h5, hκ0]
  rw [hge]
  exact lt_of_le_of_lt hwres (harith _ hEb)

end RicciFlow.Bamler.Structure
