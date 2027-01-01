/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryLocalDual
import RicciFlow.Analysis.Sobolev.ScalarChartWeakPartial
import RicciFlow.Analysis.Sobolev.ScalarChartGradientVolume
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity
import DifferentialGeometry.Analysis.Integration.Lp.Product
import DifferentialGeometry.Analysis.Integration.Lp.ZeroExtension
import DifferentialGeometry.Analysis.Sobolev.Chart.ChartPullbackLp
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Calculus.ContinuousMapDerivative
import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
import DifferentialGeometry.Geometry.Operator.WithBoundary.TimeLaplacian
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Local chart equation for moving weak scalar evolution

The actual coordinate scalar and partials are produced from the native H¹ and
L² maps. Compact space-time tests retain the original lower boundary datum.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal BigOperators Matrix InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma uncurry_clm_norm {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [SFinite μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X →L[ℝ] Lp ℝ 2 μ) (V : Lp X 2 ν) :
    ‖Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν V)‖ ≤
      ‖Q‖ * ‖V‖ := by
  rw [LinearIsometry.norm_map]
  exact (Q.compLpL 2 ν).le_opNorm V |>.trans
    (mul_le_mul_of_nonneg_right (Q.norm_compLpL_le (μ := ν)) (norm_nonneg V))

private lemma weak_partial_ae_congr {d : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin d))} {i : Fin d}
    {u v p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : _root_.DeGiorgi.HasWeakPartialDeriv i p u O)
    (hpq : p =ᵐ[volume.restrict O] q) (huv : u =ᵐ[volume.restrict O] v) :
    _root_.DeGiorgi.HasWeakPartialDeriv i q v O := by
  intro φ hφ hφc hφs
  calc
    _ = ∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [huv] with x hx
      rw [hx]
    _ = -(∫ x in O, p x * φ x) := hp φ hφ hφc hφs
    _ = -(∫ x in O, q x * φ x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hpq] with x hx
      rw [hx]


private lemma subtype_extend_apply {A : Type*} {K : Set A} (f : K → ℝ)
    (x : A) (hx : x ∈ K) : Function.extend Subtype.val f (fun _ => 0) x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f (fun _ => 0) ⟨x, hx⟩

private lemma compact_ext_memLp {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] {K : Set A} [CompactSpace K]
    (hK : MeasurableSet K) (μ : Measure A) [IsFiniteMeasure (μ.restrict K)]
    (f : C(K, ℝ)) :
    MemLp (Function.extend Subtype.val f (fun _ => 0)) 2 (μ.restrict K) := by
  apply MemLp.of_bound
    ((MeasurableEmbedding.subtype_coe hK).stronglyMeasurable_extend
      f.continuous.stronglyMeasurable stronglyMeasurable_const).aestronglyMeasurable ‖f‖
  filter_upwards [self_mem_ae_restrict hK] with x hx
  rw [subtype_extend_apply _ x hx]
  exact f.norm_coe_le_norm ⟨x, hx⟩

private def compactContinuousToLp {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] {K : Set A} [CompactSpace K]
    (hK : MeasurableSet K) (μ : Measure A) [IsFiniteMeasure (μ.restrict K)] :
    C(K, ℝ) →L[ℝ] Lp ℝ 2 μ := by
  classical
  let ext (f : C(K, ℝ)) : A → ℝ := Function.extend Subtype.val f (fun _ => 0)
  let hm := compact_ext_memLp hK μ
  let L : C(K, ℝ) →ₗ[ℝ] Lp ℝ 2 (μ.restrict K) :=
    { toFun := fun f => (hm f).toLp (ext f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hm (f + g)),
          Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _),
          MemLp.coeFn_toLp (hm f), MemLp.coeFn_toLp (hm g), self_mem_ae_restrict hK]
          with x hsum hadd hf hg hx
        rw [hsum, hadd, Pi.add_apply, hf, hg]
        simp only [subtype_extend_apply _ x hx, ContinuousMap.add_apply]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hm (c • f)),
          Lp.coeFn_smul c ((hm f).toLp _), MemLp.coeFn_toLp (hm f),
          self_mem_ae_restrict hK] with x hsmul hc hf hx
        simp only [RingHom.id_apply]
        rw [hsmul, hc, Pi.smul_apply, hf]
        simp only [subtype_extend_apply _ x hx, ContinuousMap.smul_apply] }
  let Lc : C(K, ℝ) →L[ℝ] Lp ℝ 2 (μ.restrict K) := L.mkContinuous
    ((measureUnivNNReal (μ.restrict K) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹) (by
      intro f
      apply Lp.norm_le_of_ae_bound (norm_nonneg f)
      filter_upwards [MemLp.coeFn_toLp (hm f), self_mem_ae_restrict hK] with x hx hk
      change ‖((hm f).toLp (ext f)) x‖ ≤ ‖f‖
      rw [hx, subtype_extend_apply _ x hk]
      exact f.norm_coe_le_norm ⟨x, hk⟩)
  exact (Lp.zeroExtendₗᵢ (𝕜 := ℝ) (p := 2) hK).toContinuousLinearMap.comp Lc

private lemma compactContinuousToLp_coe {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] {K : Set A} [CompactSpace K]
    (hK : MeasurableSet K) (μ : Measure A) [IsFiniteMeasure (μ.restrict K)]
    (f : C(K, ℝ)) (h : A → ℝ) (heq : ∀ x : K, f x = h x)
    (hz : ∀ x ∉ K, h x = 0) : compactContinuousToLp hK μ f =ᵐ[μ] h := by
  have hcoef : (compactContinuousToLp hK μ f : A → ℝ) =ᵐ[μ]
      K.indicator (Function.extend Subtype.val f (fun _ => (0 : ℝ))) := by
    unfold compactContinuousToLp
    dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    refine (Lp.coeFn_zeroExtend hK _).trans ?_
    have hh := MemLp.coeFn_toLp (compact_ext_memLp hK μ f)
    rw [EventuallyEq, ae_restrict_iff' hK] at hh
    filter_upwards [hh] with x hx
    by_cases hk : x ∈ K
    · simp only [indicator_of_mem hk]
      exact hx hk
    · simp only [indicator_of_notMem hk]
  apply hcoef.trans (Filter.Eventually.of_forall _)
  intro x
  by_cases hk : x ∈ K
  · rw [indicator_of_mem hk]
    rw [subtype_extend_apply _ x hk]
    exact heq ⟨x, hk⟩
  · simp only [indicator_of_notMem hk, hz x hk]

private lemma finite_quadratic_upper {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (ξ : ι → ℝ) :
    (∑ i, ∑ j, A i j * ξ i * ξ j) ≤ B * Fintype.card ι * ∑ i, (ξ i) ^ 2 := by
  have hp (i j : ι) : A i j * ξ i * ξ j ≤ (B / 2) * ((ξ i)^2 + (ξ j)^2) := by
    have h : A i j * ξ i * ξ j ≤ B * |ξ i| * |ξ j| := by
      calc
        _ ≤ |A i j * ξ i * ξ j| := le_abs_self _
        _ = |A i j| * |ξ i| * |ξ j| := by rw [abs_mul, abs_mul]
        _ ≤ _ := by gcongr; exact hA i j
    have hsq := sq_nonneg (|ξ i| - |ξ j|)
    have hm := mul_nonneg hB hsq
    rw [sub_sq, sq_abs, sq_abs] at hm
    nlinarith
  calc
    _ ≤ ∑ i, ∑ j, (B / 2) * ((ξ i)^2 + (ξ j)^2) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring


private lemma spatial_fderiv_eq {d : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => φ (t,z)) y v = fderiv ℝ φ (t,y) (0,v) := by
  exact (hφ.differentiable (by simp) (t,y)).fderiv_prodMk_right_apply v


private lemma product_test_integrabilities {d : ℕ} {lo hi : ℝ} (hlt : lo ≤ hi)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (ρ S : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : ContinuousOn ρ (Icc lo hi ×ˢ closure O))
    (hS : ContinuousOn S (Icc lo hi ×ˢ closure O))
    (hA : ∀ i j, ContinuousOn (A i j) (Icc lo hi ×ˢ closure O))
    (U Hsrc : Lp ℝ 2 ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (DU : Fin d → Lp ℝ 2 ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (f₀ : Lp ℝ 2 (volume.restrict O))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let μ := (volume.restrict (Icc lo hi)).prod (volume.restrict O)
    MemLp (fun p => ρ p * (Hsrc p - S p * U p)) 2 μ ∧
    Integrable (fun p => ρ p * U p * fderiv ℝ φ p (1,0)) μ ∧
    Integrable (fun p => ρ p * Hsrc p * φ p) μ ∧
    Integrable (fun p => ρ p * S p * U p * φ p) μ ∧
    Integrable (fun p => ∑ i, ∑ j, A i j p * DU i p *
      fderiv ℝ (fun y => φ (p.1,y)) p.2 (EuclideanSpace.single j 1)) μ ∧
    Integrable (fun y => ρ (lo,y) * f₀ y * φ (lo,y)) (volume.restrict O) := by
  dsimp only
  let μ := (volume.restrict (Icc lo hi)).prod (volume.restrict O)
  have : Fact ((volume : Measure (EuclideanSpace ℝ (Fin d))) O < (⊤ : ℝ≥0∞)) :=
    ⟨(measure_mono subset_closure).trans_lt hOc.measure_lt_top⟩
  have htop (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (hf : ContinuousOn f (Icc lo hi ×ˢ closure O)) : MemLp f ∞ μ := by
    change MemLp f ∞ ((volume.restrict (Icc lo hi)).prod (volume.restrict O))
    rw [Measure.prod_restrict]
    exact hf.memLp_top_of_subset_isCompact (isCompact_Icc.prod hOc)
      (measurableSet_Icc.prod hO.measurableSet) (prod_mono Subset.rfl subset_closure)
  have hρm := htop ρ hρ
  have hSm := htop S hS
  have hφm := htop φ hφ.continuous.continuousOn
  have hdm (v : ℝ × EuclideanSpace ℝ (Fin d)) :
      MemLp (fun p => fderiv ℝ φ p v) ∞ μ :=
    htop _ ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  refine ⟨hρm.fun_mul (r := 2)
    ((Lp.memLp Hsrc).sub (hSm.fun_mul (r := 2) (Lp.memLp U))), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hρm.fun_mul (r := 2) (Lp.memLp U)).fun_mul (r := 2) (hdm (1,0))).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  · exact ((hρm.fun_mul (r := 2) (Lp.memLp Hsrc)).fun_mul (r := 2) hφm).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  · exact (((hρm.fun_mul (r := ∞) hSm).fun_mul (r := 2) (Lp.memLp U)).fun_mul
      (r := 2) hφm).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  · apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    simp_rw [spatial_fderiv_eq hφ]
    exact (((htop _ (hA i j)).fun_mul (r := 2) (Lp.memLp (DU i))).fun_mul (r := 2)
      (hdm (0,EuclideanSpace.single j 1))).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  · have hr : MemLp (fun y => ρ (lo,y)) ∞ (volume.restrict O) :=
      (hρ.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨⟨le_rfl,hlt⟩,hy⟩)).memLp_top_of_subset_isCompact
          hOc hO.measurableSet subset_closure
    have hp : MemLp (fun y => φ (lo,y)) ∞ (volume.restrict O) := by
      have hh : ContinuousOn (fun y => φ (lo,y)) (closure O) :=
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      exact hh.memLp_top_of_subset_isCompact hOc hO.measurableSet subset_closure
    exact ((hr.fun_mul (r := 2) (Lp.memLp f₀)).fun_mul (r := 2) hp).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)



private lemma product_test_equation {d : ℕ} {lo hi : ℝ}
    {O : Set (EuclideanSpace ℝ (Fin d))}
    (ρ S U Hsrc : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (DU : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (du : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ fraw : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ∀ᵐ t ∂volume.restrict (Icc lo hi), (fun y => U (t, y)) =ᵐ[volume.restrict O] u t)
    (hH : ∀ᵐ t ∂volume.restrict (Icc lo hi), (fun y => Hsrc (t, y)) =ᵐ[volume.restrict O] h t)
    (hDU : ∀ i, ∀ᵐ t ∂volume.restrict (Icc lo hi),
      (fun y => DU i (t, y)) =ᵐ[volume.restrict O] du i t)
    (hRf : f₀ =ᵐ[volume.restrict O] fraw)
    (hT : Integrable (fun p => ρ p * U p * fderiv ℝ φ p (1, 0))
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (hSrc : Integrable (fun p => ρ p * Hsrc p * φ p)
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (hCurv : Integrable (fun p => ρ p * S p * U p * φ p)
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (hFlux : Integrable (fun p => ∑ i, ∑ j, A i j p * DU i p *
      fderiv ℝ (fun y => φ (p.1, y)) p.2 (EuclideanSpace.single j 1))
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (hphys : (∫ r in Icc lo hi,
      (∫ y in O, ρ (r, y) * u r y * fderiv ℝ φ (r, y) (1, 0)) +
      (∫ y in O, ρ (r, y) * h r y * φ (r, y)) -
      (∫ y in O, ρ (r, y) * S (r, y) * u r y * φ (r, y)) -
      (∫ y in O, ∑ i, ∑ j, A i j (r, y) * du i r y *
        fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1))) =
      -(∫ y in O, ρ (lo, y) * fraw y * φ (lo, y))) :
    (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) + ρ p * Hsrc p * φ p -
      ρ p * S p * U p * φ p - ∑ i, ∑ j, A i j p * DU i p *
        fderiv ℝ (fun y => φ (p.1, y)) p.2 (EuclideanSpace.single j 1)
      ∂(volume.restrict (Icc lo hi)).prod (volume.restrict O)) =
      -(∫ y in O, ρ (lo, y) * f₀ y * φ (lo, y)) := by
  let TimeTerm := fun p => ρ p * U p * fderiv ℝ φ p (1, 0)
  let SourceTerm := fun p => ρ p * Hsrc p * φ p
  let CurvatureTerm := fun p => ρ p * S p * U p * φ p
  let FluxTerm := fun p : ℝ × EuclideanSpace ℝ (Fin d) => ∑ i, ∑ j, A i j p * DU i p *
    fderiv ℝ (fun y => φ (p.1, y)) p.2 (EuclideanSpace.single j 1)
  have htotal : Integrable (fun p =>
      TimeTerm p + SourceTerm p - CurvatureTerm p - FluxTerm p)
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O)) :=
    ((hT.add hSrc).sub hCurv).sub hFlux
  rw [integral_prod (fun p =>
    TimeTerm p + SourceTerm p - CurvatureTerm p - FluxTerm p) htotal]
  calc
    _ = ∫ r in Icc lo hi,
        (∫ y in O, ρ (r, y) * u r y * fderiv ℝ φ (r, y) (1, 0)) +
        (∫ y in O, ρ (r, y) * h r y * φ (r, y)) -
        (∫ y in O, ρ (r, y) * S (r, y) * u r y * φ (r, y)) -
        (∫ y in O, ∑ i, ∑ j, A i j (r, y) * du i r y *
          fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1)) := by
      apply integral_congr_ae
      filter_upwards [hU, hH, ae_all_iff.mpr hDU, hT.prod_right_ae, hSrc.prod_right_ae,
        hCurv.prod_right_ae, hFlux.prod_right_ae] with r hu hh hdu ht hs hc hf
      rw [integral_sub (f := fun y => TimeTerm (r, y) + SourceTerm (r, y) -
          CurvatureTerm (r, y)) (g := fun y => FluxTerm (r, y)) ((ht.add hs).sub hc) hf,
        integral_sub (f := fun y => TimeTerm (r, y) + SourceTerm (r, y))
          (g := fun y => CurvatureTerm (r, y)) (ht.add hs) hc,
        integral_add (f := fun y => TimeTerm (r, y)) (g := fun y => SourceTerm (r, y)) ht hs]
      congr 1
      · congr 1
        · congr 1
          · apply integral_congr_ae
            filter_upwards [hu] with y hy
            change _ * U (r, y) * _ = _
            rw [hy]
          · apply integral_congr_ae
            filter_upwards [hh] with y hy
            change _ * Hsrc (r, y) * _ = _
            rw [hy]
        · apply integral_congr_ae
          filter_upwards [hu] with y hy
          change _ * _ * U (r, y) * _ = _
          rw [hy]
      · apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hdu] with y hy
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hy i]
    _ = -(∫ y in O, ρ (lo, y) * fraw y * φ (lo, y)) := hphys
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hRf] with y hy
      rw [hy]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def nativeMetricFamily (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I M) : MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := g
  connection t := leviCivitaConnectionOfMetric (g t)
  metricCompatible t := leviCivitaConnectionOfMetric_isMetricCompatible (g t)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_density_smooth {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (α : M) {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2)
      (D.regular ×ˢ O) :=
  (densityOnEuclid_family_contDiffOn (G := nativeMetricFamily D g) hg Subset.rfl α).mono
    (prod_mono Subset.rfl hOs)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma chart_weighted_smooth {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (α : M) {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2)
      (D.regular ×ˢ O) := by
  apply weightedInvGramOnEuclid_family_contDiffOn
    (G := nativeMetricFamily D g) hg Subset.rfl α _ i j
  simpa only [Chart.chartTargetEuclid,
    (isOpen_extChartAt_target (I := I) α).interior_eq] using hOs

omit [SigmaCompactSpace M] in
private lemma chart_density_derivative {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular)
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {y : Eucl} (hy : y ∈ Chart.chartTargetEuclid (I := I) α) :
    HasDerivAt (fun r => densityOnEuclid (g r) α y)
      (-metricScalarAt (g t) ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        densityOnEuclid (g t) α y) t := by
  have hd := hasDerivAt_densityOnEuclid (G := nativeMetricFamily D g) hg ht α hy
  change HasDerivAt (fun r => densityOnEuclid (g r) α y)
    ((1 / 2) * traceTimeDerivMetric (I := I) g t
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
      densityOnEuclid (g t) α y) t at hd
  rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde] at hd
  convert hd using 1; ring

private lemma chart_product_slices
    (g₀ : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {ν : Measure ℝ} (V : Lp (TensorH1Compl g₀ 0 0) 2 ν) :
    let Q := (chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2).comp
      (scalarH1ToL2 g₀)
    let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν V)
    let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)
    (∀ᵐ t ∂ν, (fun y => U (t, y)) =ᵐ[volume.restrict O]
      fun y => scalarH1ToL2 g₀ (V t)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ∧
    (∀ i, ∀ᵐ t ∂ν, (fun y => DU i (t, y)) =ᵐ[volume.restrict O]
      (scalarChartPartial g₀ α hO hOc hOs i (V t) : Eucl → ℝ)) ∧
    (∀ᵐ t ∂ν, ∀ i, _root_.DeGiorgi.HasWeakPartialDeriv i
      (fun y => DU i (t, y)) (fun y => U (t, y)) O) := by
  dsimp only
  let Q := (chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2).comp
    (scalarH1ToL2 g₀)
  have hU := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Q V
  have hDU := fun i => Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (scalarChartPartial g₀ α hO hOc hOs i) V
  refine ⟨?_, hDU, ?_⟩
  · filter_upwards [hU] with t ht
    exact ht.trans (chartRestrictionLp_coeFn g₀ α hO.measurableSet hOc hOs 2
      (scalarH1ToL2 g₀ (V t)))
  · filter_upwards [hU, ae_all_iff.mpr hDU] with t ht hdt
    intro i
    exact weak_partial_ae_congr
      (scalarChartPartial_hasWeakPartialDeriv g₀ α hO hOc hOs (V t) i)
      (hdt i).symm ht.symm

omit [I.Boundaryless] in
private lemma chart_source_slices
    (g₀ : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {ν : Measure ℝ} (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 ν) :
    let R := chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2
    ∀ᵐ t ∂ν, (fun y => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (R.compLpL 2 ν F) (t, y)) =ᵐ[volume.restrict O]
      fun y => F t ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  dsimp only
  filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2) F] with t ht
  exact ht.trans (chartRestrictionLp_coeFn g₀ α hO.measurableSet hOc hOs 2 (F t))


private lemma scalarCore_eq_adjoint_green (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    {k : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hk : k =ᵐ[riemannianVolumeMeasure I M g] fun x => f x - ΔG g ⟨f, hf⟩ x) :
    (scalarH1ToL2 g).adjoint k = smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g f hf hfc⟩ := by
  open scoped RealInnerProductSpace in
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq ((scalarH1ToL2 g).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) ?_
  intro S
  let h := TensorRSField.scalar0 S.toCcTensor.toSection
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h := TensorRSField.scalar0_smooth _
  let lap := ΔG g ⟨f, hf⟩
  have hlap : ContMDiff I 𝓘(ℝ, ℝ) ∞ lap := Δ_g_contMDiff g ⟨f, hf⟩
  have hlapc : HasCompactSupport lap :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨f, hf⟩ hfc)
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hi : Integrable (fun x => h x * f x) (riemannianVolumeMeasure I M g) :=
    (hh.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hil : Integrable (fun x => h x * lap x) (riemannianVolumeMeasure I M g) :=
    (hh.continuous.mul hlap.continuous).integrable_of_hasCompactSupport hlapc.mul_left
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g hh hf hfc
  change (∫ x, g.inner x (gradFun g h x) (gradFun g f x)
    ∂riemannianVolumeMeasure I M g) =
      -(∫ x, h x * lap x ∂riemannianVolumeMeasure I M g) at hgreen
  rw [show scalarH1ToL2 g (S : TensorH1Compl g 0 0) =
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).toLp
      (TensorRSField.scalar0 S.toCcTensor.toSection) from
      scalarH1ToL2_smoothToTensorH1Compl g S, L2.inner_def]
  change _ = inner ℝ (S : TensorH1Compl g 0 0)
    ((⟨SmoothCcTensor.ofScalar g f hf hfc⟩ : SmoothCcTensorH1 g 0 0) : TensorH1Compl g 0 0)
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_eq_scalar0_energy]
  simp only [SmoothCcTensor.scalar0_ofScalar]
  change _ = (∫ x, h x * f x ∂riemannianVolumeMeasure I M g) +
    (∫ x, g.inner x (gradFun g h x) (gradFun g f x)
      ∂riemannianVolumeMeasure I M g)
  rw [hgreen]
  calc
    _ = ∫ x, h x * (f x - lap x) ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2), hk]
        with x hx hkx
      simp only [Real.inner_apply, hx, hkx, h, lap]
    _ = _ := by simp only [mul_sub]; rw [integral_sub hi hil]; rfl

omit [SigmaCompactSpace M] [T2Space M] in
private lemma laplacian_boundary_eq (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hi : tsupport f ⊆ I.interior M) :
    Geometry.Operator.WithBoundary.ΔGWithBoundary g hf hi = ΔG g ⟨f, hf⟩ := by
  funext x
  rw [Geometry.Operator.WithBoundary.Δ_g_with_boundary_def,
    WithBoundary.divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint
      g _ (by rw [I.interior_eq_univ]; trivial)]
  rfl


private lemma scalarCore_time_regular (g : SmoothRiemannianMetric I M)
    (f f' : ℝ → M → ℝ)
    (hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f))
    (hf' : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f'))
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    {K : Set M} (hK : IsCompact K)
    (hfs : ∀ t, tsupport (f t) ⊆ K) (hfs' : ∀ t, tsupport (f' t) ⊆ K) :
    let hs := fun t x => (hf (t, x)).curry_right
    let hs' := fun t x => (hf' (t, x)).curry_right
    let hc := fun t => hK.of_isClosed_subset (isClosed_tsupport _) (hfs t)
    let hc' := fun t => hK.of_isClosed_subset (isClosed_tsupport _) (hfs' t)
    let Z := fun t => smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g (f t) (hs t) (hc t)⟩
    let Z' := fun t => smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (f' t) (hs' t) (hc' t)⟩
    ContDiff ℝ 1 Z ∧ ∀ t, HasDerivAt Z (Z' t) t := by
  dsimp only
  let hs : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f t) := fun t x => (hf (t, x)).curry_right
  let hs' : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f' t) := fun t x => (hf' (t, x)).curry_right
  have hi : ∀ t, tsupport (f t) ⊆ I.interior M := by
    intro t; rw [I.interior_eq_univ]; exact subset_univ _
  have hi' : ∀ t, tsupport (f' t) ⊆ I.interior M := by
    intro t; rw [I.interior_eq_univ]; exact subset_univ _
  have hKi : K ⊆ I.interior M := by rw [I.interior_eq_univ]; exact subset_univ _
  let lap (t : ℝ) := ΔG g ⟨f t, hs t⟩
  let lap' (t : ℝ) := ΔG g ⟨f' t, hs' t⟩
  have hlc : Continuous (fun p : ℝ × M => lap' p.1 p.2) := by
    have hh := Geometry.Operator.WithBoundary.continuousOn_Δ_g_with_boundary_prod
      g f' hs' hi' isOpen_univ hf'.contMDiffOn hK.isClosed hKi (fun t _ => hfs' t)
    simpa only [lap', laplacian_boundary_eq, univ_prod_univ, continuousOn_univ] using hh
  have hld (t : ℝ) (x : M) : HasDerivAt (fun s => lap s x) (lap' t x) t := by
    have hh := Geometry.Operator.WithBoundary.hasDerivAt_Δ_g_with_boundary
      g f hs hi isOpen_univ hf.contMDiffOn (mem_univ t) (hs' t) (hi' t) (hd t) x
    simpa only [lap, lap', laplacian_boundary_eq] using hh
  have hlz (t : ℝ) (x : M) (hx : x ∉ K) : lap t x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx'
    apply hx (hfs t _)
    change x ∈ tsupport (ΔG g ⟨f t, hs t⟩) at hx'
    rw [← laplacian_boundary_eq g (hs t) (hi t)] at hx'
    exact Geometry.Operator.WithBoundary.tsupport_Δ_g_with_boundary_subset g (hs t) (hi t) hx'
  have hlz' (t : ℝ) (x : M) (hx : x ∉ K) : lap' t x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx'
    apply hx (hfs' t _)
    change x ∈ tsupport (ΔG g ⟨f' t, hs' t⟩) at hx'
    rw [← laplacian_boundary_eq g (hs' t) (hi' t)] at hx'
    exact Geometry.Operator.WithBoundary.tsupport_Δ_g_with_boundary_subset g (hs' t) (hi' t) hx'
  let μ := riemannianVolumeMeasure I M g
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  let F : ℝ → C(K, ℝ) := fun t => ⟨fun x => f t x - lap t x,
    ((hs t).continuous.sub (Δ_g_contMDiff g ⟨f t, hs t⟩).continuous).comp
      continuous_subtype_val⟩
  let F' : ℝ → C(K, ℝ) := fun t => ⟨fun x => f' t x - lap' t x,
    ((hs' t).continuous.sub (Δ_g_contMDiff g ⟨f' t, hs' t⟩).continuous).comp
      continuous_subtype_val⟩
  have hFc : Continuous (fun p : ℝ × K => F' p.1 p.2) :=
    (hf'.continuous.sub hlc).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hFd (t : ℝ) (x : K) : HasDerivAt (fun s => F s x) (F' t x) t :=
    (hd t x).sub (hld t x)
  have hFC1 : ContDiff ℝ 1 F := by
    simpa only [contDiffOn_univ] using
      ContinuousMap.contDiffOn_one_of_hasDerivAt_apply isOpen_univ
        hFc.continuousOn (fun t _ x => hFd t x)
  let L := (scalarH1ToL2 g).adjoint.comp (compactContinuousToLp hK.measurableSet μ)
  have hL (t : ℝ) : L (F t) = smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (f t) (hs t)
        (hK.of_isClosed_subset (isClosed_tsupport _) (hfs t))⟩ := by
    apply scalarCore_eq_adjoint_green
    apply compactContinuousToLp_coe hK.measurableSet μ (F t) _ (fun _ => rfl)
    intro x hx
    change f t x - lap t x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hfs t hh)), hlz t x hx]
    exact sub_self 0
  have hL' (t : ℝ) : L (F' t) = smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (f' t) (hs' t)
        (hK.of_isClosed_subset (isClosed_tsupport _) (hfs' t))⟩ := by
    apply scalarCore_eq_adjoint_green
    apply compactContinuousToLp_coe hK.measurableSet μ (F' t) _ (fun _ => rfl)
    intro x hx
    change f' t x - lap' t x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hfs' t hh)), hlz' t x hx]
    exact sub_self 0
  constructor
  · simpa only [Function.comp_def, hL] using (L.contDiff.comp hFC1)
  · intro t
    have hFder : HasDerivAt F (F' t) t :=
      ContinuousMap.hasDerivAt_of_hasDerivAt_apply
        (ContinuousMap.continuous_of_continuous_uncurry F' hFc).continuousAt
        (Filter.Eventually.of_forall (fun s x => hFd s x))
    have hh := L.hasFDerivAt.comp_hasDerivAt t hFder
    rw [hL'] at hh
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => (hL s).symm))


private lemma exists_chartCore_time_regular (g : SmoothRiemannianMetric I M)
    (α : M) {φ : ℝ × Eucl → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ univ ×ˢ Chart.chartTargetEuclid (I := I) α) :
    ∃ Z Z' : ℝ → TensorH1Compl g 0 0, ContDiff ℝ 1 Z ∧
      (∀ t, HasDerivAt Z (Z' t) t) ∧
      (∀ t, scalarH1ToL2 g (Z t) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => φ (t, y))) ∧
      (∀ t, scalarH1ToL2 g (Z' t) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => fderiv ℝ φ (t, y) (1, 0))) := by
  let φ' : ℝ × Eucl → ℝ := fun p => fderiv ℝ φ p (1, 0)
  have hφ' : ContDiff ℝ ∞ φ' :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφ'c : HasCompactSupport φ' := hφc.fderiv_apply ℝ (1, 0)
  have hφ's : tsupport φ' ⊆ univ ×ˢ Chart.chartTargetEuclid (I := I) α :=
    (tsupport_fderiv_apply_subset ℝ (1, 0)).trans hφs
  let f : ℝ → M → ℝ := fun t => Chart.chartPullback I α (fun y => φ (t, y))
  let f' : ℝ → M → ℝ := fun t => Chart.chartPullback I α (fun y => φ' (t, y))
  have hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) :=
    Chart.chartPullback_contMDiff_prod_of_hasCompactSupport (I := I) α hφ hφc hφs
  have hf' : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f') :=
    Chart.chartPullback_contMDiff_prod_of_hasCompactSupport (I := I) α hφ' hφ'c hφ's
  have hfc : HasCompactSupport (Function.uncurry f) :=
    Chart.hasCompactSupport_chartPullback_prod (I := I) (φ := φ) α hφc hφs
  have hfc' : HasCompactSupport (Function.uncurry f') :=
    Chart.hasCompactSupport_chartPullback_prod (I := I) (φ := φ') α hφ'c hφ's
  let K := (Prod.snd '' tsupport (Function.uncurry f)) ∪
    (Prod.snd '' tsupport (Function.uncurry f'))
  have hK : IsCompact K := (hfc.image continuous_snd).union (hfc'.image continuous_snd)
  have hs (t : ℝ) : tsupport (f t) ⊆ K := by
    intro x hx
    have hh := tsupport_comp_subset_preimage (Function.uncurry f)
      (f := fun x : M => (t, x)) (continuous_const.prodMk continuous_id) hx
    exact Or.inl ⟨(t, x), hh, rfl⟩
  have hs' (t : ℝ) : tsupport (f' t) ⊆ K := by
    intro x hx
    have hh := tsupport_comp_subset_preimage (Function.uncurry f')
      (f := fun x : M => (t, x)) (continuous_const.prodMk continuous_id) hx
    exact Or.inr ⟨(t, x), hh, rfl⟩
  have hd (t : ℝ) (x : M) : HasDerivAt (fun s => f s x) (f' t x) t := by
    change HasDerivAt (fun s => Chart.chartPullback I α (fun y => φ (s, y)) x)
      (Chart.chartPullback I α (fun y => φ' (t, y)) x) t
    by_cases hx : x ∈ (chartAt H α).source
    · simp_rw [Chart.chartPullback_apply_of_mem (I := I) α _ hx]
      exact (hφ.differentiable (by simp) (t, toEuclidean (extChartAt I α x))).hasFDerivAt
        |>.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (toEuclidean (extChartAt I α x))))
    · simp_rw [Chart.chartPullback_apply_of_notMem (I := I) α _ hx]
      exact hasDerivAt_const t 0
  let hsm : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f t) := fun t x => (hf (t, x)).curry_right
  let hsm' : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f' t) := fun t x => (hf' (t, x)).curry_right
  let hcp : ∀ t, HasCompactSupport (f t) :=
    fun t => hK.of_isClosed_subset (isClosed_tsupport _) (hs t)
  let hcp' : ∀ t, HasCompactSupport (f' t) :=
    fun t => hK.of_isClosed_subset (isClosed_tsupport _) (hs' t)
  let Z := fun t => smoothToTensorH1Compl g 0 0
    ⟨SmoothCcTensor.ofScalar g (f t) (hsm t) (hcp t)⟩
  let Z' := fun t => smoothToTensorH1Compl g 0 0
    ⟨SmoothCcTensor.ofScalar g (f' t) (hsm' t) (hcp' t)⟩
  have hreg : ContDiff ℝ 1 Z ∧ ∀ t, HasDerivAt Z (Z' t) t :=
    scalarCore_time_regular g f f' hf hf' hd hK hs hs'
  refine ⟨Z, Z', hreg.1, hreg.2, ?_, ?_⟩
  · intro t
    change scalarH1ToL2 g (smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (f t) (hsm t) (hcp t)⟩) =ᵐ[_] _
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g
        (SmoothCcTensor.ofScalar g (f t) (hsm t) (hcp t)) 2)
  · intro t
    change scalarH1ToL2 g (smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (f' t) (hsm' t) (hcp' t)⟩) =ᵐ[_] _
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g
        (SmoothCcTensor.ofScalar g (f' t) (hsm' t) (hcp' t)) 2)


omit [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private lemma chartPullback_support (α : M) {ψ : Eucl → ℝ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Chart.chartTargetEuclid (I := I) α) :
    HasCompactSupport (Chart.chartPullback I α ψ) ∧
      tsupport (Chart.chartPullback I α ψ) ⊆ (chartAt H α).source := by
  let e := toEuclidean (E := E)
  have ht : e.symm '' tsupport ψ ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    have hh := hs hz
    rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hh
  have hk := (hc.image e.symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hsup := Chart.tsupport_chartPullback_subset (I := I) α hc hs
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hsup, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hsup hx
  simpa only [extChartAt_source] using (extChartAt I α).map_target (ht hy)

omit [I.Boundaryless] in
private lemma integral_chartPullback (g : SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu : Measurable u) {ψ : Eucl → ℝ} (hψ : Measurable ψ)
    (hψc : HasCompactSupport ψ) {O : Set Eucl}
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) (hψs : tsupport ψ ⊆ O) :
    (∫ x, u x * Chart.chartPullback I α ψ x ∂riemannianVolumeMeasure I M g) =
      ∫ y in O, densityOnEuclid g α y *
        u ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨hpc, hps⟩ := chartPullback_support α hψc (hψs.trans hOs)
  have hf : HasCompactSupport (fun x => u x * Chart.chartPullback I α ψ x) := hpc.mul_left
  have hfs : tsupport (fun x => u x * Chart.chartPullback I α ψ x) ⊆
      (chartAt H α).source := tsupport_mul_subset_right.trans hps
  have hm : Measurable (fun x => u x * Chart.chartPullback I α ψ x) :=
    hu.mul (Chart.measurable_chartPullback α hψ)
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g α hf hfs hm.aestronglyMeasurable]
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume (E := E)⟩
  have hpoint {y : E} (hy : y ∈ (extChartAt I α).target) :
      Chart.chartPullback I α ψ ((extChartAt I α).symm y) = ψ (e y) := by
    have hh := (extChartAt I α).map_target hy
    rw [extChartAt_source] at hh
    rw [Chart.chartPullback_apply_of_mem α ψ hh, (extChartAt I α).right_inv hy]
  calc
    _ = ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) * u ((extChartAt I α).symm y) *
          ψ (e y) ∂modelHaar := by
      apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
      intro y hy
      dsimp only
      rw [hpoint hy, mul_assoc]
    _ = ∫ y in e '' (extChartAt I α).target,
        densityOnEuclid g α y * u ((extChartAt I α).symm (e.symm y)) * ψ y := by
      rw [he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
      simp only [densityOnEuclid, e, ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_extChartAt_target (I := I) α)) hOs (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hy.2 (hψs hh)), mul_zero])

private lemma scalarChartPartial_metric (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) (a : TensorH1Compl g 0 0) :
    scalarChartPartial h α hO hOc hOs i (scalarH1MetricEquiv g h hb a) =
      scalarChartPartial g α hO hOc hOs i a := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq ((scalarChartPartial h α hO hOc hOs i).continuous.comp
      (scalarH1MetricEquiv g h hb).continuous)
      (scalarChartPartial g α hO hOc hOs i).continuous) ?_
  intro S
  change scalarChartPartial h α hO hOc hOs i
    (scalarH1MetricMap g h hb (smoothToTensorH1Compl g 0 0 S)) =
      scalarChartPartial g α hO hOc hOs i (smoothToTensorH1Compl g 0 0 S)
  rw [scalarH1MetricMap_core, scalarChartPartial_apply_core, scalarChartPartial_apply_core]
  apply Lp.ext
  exact (scalarChartPartialCore_coeFn h α hO hOc hOs i (scalarH1MetricCore g h S)).trans
    (by simpa only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar] using
      (scalarChartPartialCore_coeFn g α hO hOc hOs i S).symm)


private lemma chart_gradient_pairing (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : TensorH1Compl g 0 0) :
    let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
    let β := scalarChartPartial g α hO hOc hOs
    let f := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y * β i a y * β j b y
    Integrable f (volume.restrict O) ∧
      (∫ x in W, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) = ∫ y in O, f y := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, hall⟩ :=
    DifferentialGeometry.Tensor.Coordinates.exists_chartMetricVector_riemannianVolume_bounds
      g α hO hOc hOs
  have ht := hall (fun i => scalarChartPartial g α hO hOc hOs i a)
    (fun i => scalarChartPartial g α hO hOc hOs i b)
  have heq : (fun y =>
      ((fun i => scalarChartPartial g α hO hOc hOs i a y) ⬝ᵥ
        (chartInvGramMatrix g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *ᵥ
          (fun j => scalarChartPartial g α hO hOc hOs j b y))) *
        chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
        scalarChartPartial g α hO hOc hOs i a y * scalarChartPartial g α hO hOc hOs j b y) := by
    funext y
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
      weightedInvGramOnEuclid, densityOnEuclid, invGramOnEuclid]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨by simpa only [heq] using ht.2.2.2.2.1, ?_⟩
  rw [← heq, ← ht.2.2.2.2.2.1]
  apply integral_congr_ae
  filter_upwards [scalarGlobalGradient_local g a α hO hOc hOs,
    scalarGlobalGradient_local g b α hO hOc hOs] with x ha hb
  change scalarGlobalGradient g a x = _ at ha
  change scalarGlobalGradient g b x = _ at hb
  rw [ha, hb]
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private lemma chartPullback_support_domain (α : M) {ψ : Eucl → ℝ}
    (hc : HasCompactSupport ψ) {O : Set Eucl}
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) (hψs : tsupport ψ ⊆ O) :
    tsupport (Chart.chartPullback I α ψ) ⊆
      (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O := by
  intro x hx
  have hxs := (chartPullback_support α hc (hψs.trans hOs)).2 hx
  refine ⟨hxs, ?_⟩
  obtain ⟨y, hy, rfl⟩ := Chart.tsupport_chartPullback_subset (I := I) α hc
    (hψs.trans hOs) hx
  obtain ⟨z, hz, rfl⟩ := hy
  have ht := hOs (hψs hz)
  rw [Chart.chartTargetEuclid_eq_preimage_symm] at ht
  simpa only [mem_preimage, (extChartAt I α).right_inv ht,
    ContinuousLinearEquiv.apply_symm_apply] using hψs hz

private lemma scalarMinimalEnergy_chartPullback (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (ψ : Eucl → ℝ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ O)
    (hf : ContMDiff I 𝓘(ℝ) ∞ (Chart.chartPullback I α ψ)) :
    let f := Chart.chartPullback I α ψ
    let b := smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g f hf (chartPullback_support α hψc
        (hψs.trans (subset_closure.trans hOs))).1⟩
    let flux := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
      scalarChartPartial g α hO hOc hOs i a y * fderiv ℝ ψ y (EuclideanSpace.single j 1)
    Integrable flux (volume.restrict O) ∧
      scalarMinimalEnergy g a b = ∫ y in O, flux y := by
  dsimp only
  let f := Chart.chartPullback I α ψ
  let hfc := (chartPullback_support α hψc (hψs.trans (subset_closure.trans hOs))).1
  let S : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f hf hfc⟩
  let b := smoothToTensorH1Compl g 0 0 S
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  have hb (j : Fin (Module.finrank ℝ E)) :
      (scalarChartPartial g α hO hOc hOs j b : Eucl → ℝ) =ᵐ[volume.restrict O]
        fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1) := by
    rw [scalarChartPartial_apply_core]
    simpa only [S, SmoothCcTensor.scalar0_ofScalar, f,
      Chart.chartPushedRaw_chartPullback α (hψs.trans (subset_closure.trans hOs))] using
      scalarChartPartialCore_coeFn g α hO hOc hOs j S
  have heq := chart_gradient_pairing g α hO hOc hOs a b
  have hflux : (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
      scalarChartPartial g α hO hOc hOs i a y * scalarChartPartial g α hO hOc hOs j b y)
      =ᵐ[volume.restrict O] (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
        scalarChartPartial g α hO hOc hOs i a y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) := by
    filter_upwards [ae_all_iff.mpr hb] with y hy
    simp only [hy]
  refine ⟨heq.1.congr hflux, ?_⟩
  have hpair := scalarGlobalGradient_pairing g a b
  have hzero : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      =ᵐ[riemannianVolumeMeasure I M g]
        W.indicator (fun x => g.inner x (scalarGlobalGradient g a x)
          (scalarGlobalGradient g b x)) := by
    filter_upwards [scalarGlobalGradient_apply_core g S] with x hx
    by_cases hw : x ∈ W
    · simp only [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      simp only [S, SmoothCcTensor.scalar0_ofScalar] at hx
      change scalarGlobalGradient g b x = gradFun g f x at hx
      rw [hx]
      have hg : gradFun g f x = 0 := by
        by_contra hh
        exact hw (chartPullback_support_domain α hψc (subset_closure.trans hOs) hψs
          (support_gradFun_subset g f hh))
      simp only [hg, map_zero]
  calc
    scalarMinimalEnergy g a b = ∫ x, g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g b x) ∂riemannianVolumeMeasure I M g := by
      change ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = _
      linarith [hpair.2]
    _ = ∫ x in W, g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g := by
      rw [integral_congr_ae hzero, integral_indicator]
      exact (exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs).2.1
    _ = _ := heq.2.trans (integral_congr_ae hflux)


private lemma transportedEnergy_chartPullback
    (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (ψ : Eucl → ℝ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ O)
    (hf : ContMDiff I 𝓘(ℝ) ∞ (Chart.chartPullback I α ψ)) :
    let f := Chart.chartPullback I α ψ
    let b := smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g f hf (chartPullback_support α hψc
        (hψs.trans (subset_closure.trans hOs))).1⟩
    let flux := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid h α i j y *
      scalarChartPartial g α hO hOc hOs i a y * fderiv ℝ ψ y (EuclideanSpace.single j 1)
    Integrable flux (volume.restrict O) ∧
      scalarMinimalEnergy h (scalarH1MetricEquiv g h hb a) (scalarH1MetricEquiv g h hb b) =
        ∫ y in O, flux y := by
  dsimp only
  rw [scalarH1MetricEquiv_ofScalar]
  simpa only [scalarChartPartial_metric g h hb] using
    scalarMinimalEnergy_chartPullback h α hO hOc hOs (scalarH1MetricEquiv g h hb a)
      ψ hψc hψs hf


omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma dual_testing_contDiff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {lo hi : ℝ} (hlt : lo ≤ hi)
    (p q : ℝ → Y →L[ℝ] ℝ) (p₀ p₁ : Y →L[ℝ] ℝ)
    (htest : ∀ ζ : timeH1 Y (hi-lo),
      Integrable (fun t => p (lo+t) (ζ.deriv t)) (timeMeasure (hi-lo)) ∧
      Integrable (fun t => q (lo+t) (ζ.toFun t)) (timeMeasure (hi-lo)) ∧
      (∫ t, p (lo+t) (ζ.deriv t) ∂timeMeasure (hi-lo)) +
        (∫ t, q (lo+t) (ζ.toFun t) ∂timeMeasure (hi-lo)) =
        p₁ (ζ.toFun (hi-lo)) - p₀ (ζ.toFun 0))
    (Z Z' : ℝ → Y) (hZ : ContDiff ℝ 1 Z) (hd : ∀ t, HasDerivAt Z (Z' t) t)
    (hz : Z hi = 0) :
    Integrable (fun r => p r (Z' r)) (volume.restrict (Icc lo hi)) ∧
    Integrable (fun r => q r (Z r)) (volume.restrict (Icc lo hi)) ∧
    (∫ r in Icc lo hi, p r (Z' r) + q r (Z r)) = -p₀ (Z lo) := by
  have hT : 0 ≤ hi-lo := sub_nonneg.mpr hlt
  let z : ℝ → Y := fun t => Z (lo+t)
  have hzc : ContDiff ℝ 1 z := hZ.comp (contDiff_const.add contDiff_id)
  let ζ := timeH1.ofContDiffOn hT z hzc.contDiffOn
  have he := timeH1.toFun_ofContDiffOn hT z hzc.contDiffOn
  have hde : ζ.deriv =ᵐ[timeMeasure (hi-lo)] fun t => Z' (lo+t) := by
    refine (timeH1.deriv_ofContDiffOn hT z hzc.contDiffOn).trans (ae_of_all _ fun t => ?_)
    have ht : HasDerivAt z (Z' (lo+t)) t := (hd (lo+t)).comp_const_add lo t
    exact ht.deriv
  have heae : ζ.toFun =ᵐ[timeMeasure (hi-lo)] z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact he ht
  have hh := htest ζ
  have hp : Integrable (fun t => p (lo+t) (Z' (lo+t))) (timeMeasure (hi-lo)) :=
    hh.1.congr (hde.mono fun t ht => congrArg (p (lo+t)) ht)
  have hq : Integrable (fun t => q (lo+t) (Z (lo+t))) (timeMeasure (hi-lo)) :=
    hh.2.1.congr (heae.mono fun t ht => congrArg (q (lo+t)) ht)
  have hshift : MeasurePreserving (fun t : ℝ => lo+t) (timeMeasure (hi-lo))
      (volume.restrict (Icc lo hi)) := by
    have h := (measurePreserving_add_right volume lo).restrict_image_emb
      (Homeomorph.addRight lo).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (hi-lo))
    simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm lo] using h
  have hem := (Homeomorph.addLeft lo).isClosedEmbedding.measurableEmbedding
  refine ⟨(hshift.integrable_comp_emb hem).mp hp,
    (hshift.integrable_comp_emb hem).mp hq, ?_⟩
  rw [← hshift.integral_comp hem]
  change (∫ t, p (lo+t) (Z' (lo+t)) + q (lo+t) (Z (lo+t)) ∂timeMeasure (hi-lo)) = _
  rw [integral_add hp hq]
  rw [← integral_congr_ae (hde.mono fun t ht => congrArg (p (lo+t)) ht),
    ← integral_congr_ae (heae.mono fun t ht => congrArg (q (lo+t)) ht), hh.2.2]
  rw [he ⟨hT, le_rfl⟩, he ⟨le_rfl, hT⟩]
  simp only [z, add_sub_cancel, add_zero, hz, map_zero, zero_sub]


omit [I.Boundaryless] in
private lemma compact_cutoff_one {K : Set M} (hK : IsCompact K) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ K, χ x = 1 := by
  have : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace E H I M
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨χ, hχ, _, hs, hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := I) (n := (⊤ : ℕ∞)) isOpen_interior hK.isClosed hKK
  refine ⟨χ, hχ, ?_, fun x hx => (hone x).mp hx⟩
  apply hK'.of_isClosed_subset (isClosed_tsupport _)
  change closure (support χ) ⊆ K'
  rw [hs]
  exact (closure_mono interior_subset).trans hK'.isClosed.closure_subset

private lemma physical_time_testing
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (hw : ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let pt := projIcc lo hi hlt.le
      let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
      let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) -
        scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
        Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) (volume.restrict (Icc lo hi)) ∧
        (∫ r in Icc lo hi, deriv η r * Pψ r + η r * Qψ r) =
          -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))
    (Z Z' : ℝ → TensorH1Compl g₀ 0 0) (hZ : ContDiff ℝ 1 Z)
    (hd : ∀ t, HasDerivAt Z (Z' t) t) (hz : Z hi = 0)
    (f f' : ℝ → M → ℝ)
    (hf : ∀ r, scalarH1ToL2 g₀ (Z r) =ᵐ[riemannianVolumeMeasure I M g₀] f r)
    (hf' : ∀ r, scalarH1ToL2 g₀ (Z' r) =ᵐ[riemannianVolumeMeasure I M g₀] f' r)
    {Kx : Set M} (hKx : IsCompact Kx)
    (hs : ∀ r, support (f r) ⊆ Kx) (hs' : ∀ r, support (f' r) ⊆ Kx) :
    let pt := projIcc lo hi hlt.le
    let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
    let L := fun r => (∫ x, scalarH1ToL2 g₀ (V r) x * f' r x ∂μ r) +
      (∫ x, F r x * f r x ∂μ r) - scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) (Z r) -
      ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * f r x ∂μ r
    Integrable L (volume.restrict (Icc lo hi)) ∧
      (∫ r in Icc lo hi, L r) = -(∫ x, f₀ x * f lo x ∂riemannianVolumeMeasure I M (g lo)) := by
  dsimp only
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  obtain ⟨χ, hχ, hχc, hone⟩ := compact_cutoff_one (I := I) hKx
  have hχf (r x) : χ x * f r x = f r x := by
    by_cases hx : f r x = 0
    · simp only [hx, mul_zero]
    · rw [hone x (hs r hx), one_mul]
  have hχf' (r x) : χ x * f' r x = f' r x := by
    by_cases hx : f' r x = 0
    · simp only [hx, mul_zero]
    · rw [hone x (hs' r hx), one_mul]
  have hac (h : SmoothRiemannianMetric I M) :
      riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M g₀ := by
    rw [riemannianVolumeMeasure_eq_withDensity g₀ h]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨A, B, hA, hB, ha, hgrad, N, _, hdual⟩ :=
    scalarWeakBoundaryLocalDual g₀ hg hlt hKD hb hpde χ hχ hχc
  let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
  obtain ⟨p, q, p₀, hp, hp₀, _, _, hq, _, hpm, hqm, _, _, w,
    _, _, _, _, _, _, _, _, _, _, _, htest⟩ := hdual f₀ F V hw
  have hL (r : ℝ) : Lχ (Z r) = Z r := by
    apply scalarH1ToL2_injective g₀
    obtain ⟨hm, he⟩ := scalarH1Mul_scalar g₀ χ hχ A B hA hB ha hgrad (Z r)
    change scalarH1ToL2 g₀ (Lχ (Z r)) = _ at he
    rw [he]
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp, hf r] with x hx hfx
    rw [hx, hfx, hχf]
  have hp' (r : ℝ) : p r (Z' r) = ∫ x, scalarH1ToL2 g₀ (V r) x * f' r x ∂μ r := by
    rw [(hp r (Z' r)).2]
    apply integral_congr_ae
    filter_upwards [(hac (g (pt r))).ae_eq (hf' r)] with x hx
    rw [hx, mul_assoc, hχf']
  have hq' (r : ℝ) : q r (Z r) = (∫ x, F r x * f r x ∂μ r) -
      scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) (Z r) -
      ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * f r x ∂μ r := by
    rw [(hq r (Z r)).2.2.2.2, hL]
    congr 1
    · congr 1
      apply integral_congr_ae
      filter_upwards [(hac (g (pt r))).ae_eq (hf r)] with x hx
      rw [hx, mul_assoc, hχf]
    · apply integral_congr_ae
      filter_upwards [(hac (g (pt r))).ae_eq (hf r)] with x hx
      rw [hx, mul_assoc, hχf]
  have hp₀' : p₀ (Z lo) = ∫ x, f₀ x * f lo x ∂riemannianVolumeMeasure I M (g lo) := by
    rw [(hp₀ (Z lo)).2]
    apply integral_congr_ae
    filter_upwards [(hac (g lo)).ae_eq (hf lo)] with x hx
    rw [hx, mul_assoc, hχf]
  have ht := dual_testing_contDiff hlt.le p q p₀ (w.toFun (hi-lo)) htest Z Z' hZ hd hz
  have heq : (fun r => p r (Z' r) + q r (Z r)) =
      (fun r => (∫ x, scalarH1ToL2 g₀ (V r) x * f' r x ∂μ r) +
      (∫ x, F r x * f r x ∂μ r) - scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) (Z r) -
      ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * f r x ∂μ r) := by
    funext r
    rw [hp', hq']
    ring
  refine ⟨?_, ?_⟩
  · have hh := ht.1.add ht.2.1
    change Integrable (fun r => p r (Z' r) + q r (Z r)) _ at hh
    rwa [heq] at hh
  · rw [← heq, ht.2.2, hp₀']


omit [SigmaCompactSpace M] in
private lemma chart_scalar_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {K : Set ℝ} (hKD : K ⊆ D.regular)
    (hpde : ∀ t ∈ K, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ContinuousOn (fun p : ℝ × Eucl => metricScalarAt (g p.1)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) (K ×ˢ O) := by
  have ht := (traceTimeDerivMetric_comp_chartInverse_continuousOn
    (G := nativeMetricFamily D g) hg hKD α).mono (prod_mono Subset.rfl hOs)
  apply (ht.const_mul (-1/2)).congr
  intro p hp
  change metricScalarAt (g p.1) _ = (-1/2) * traceTimeDerivMetric (I := I) g p.1 _
  rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde p.1 hp.1)]
  ring

omit [SigmaCompactSpace M] in
private lemma chart_uniform_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ}
    (hKD : Icc lo hi ⊆ D.regular)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) (R : ℝ) :
    ∃ N : ℝ, 1 ≤ N ∧ R ≤ N ∧
      (∀ t ∈ Icc lo hi, ∀ y ∈ closure O,
        N⁻¹ ≤ densityOnEuclid (g t) α y ∧ densityOnEuclid (g t) α y ≤ N ∧
        |metricScalarAt (g t) ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))| ≤ N) ∧
      (∀ t ∈ Icc lo hi, ∀ y ∈ closure O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
        N⁻¹ * (∑ i, (ξ i)^2) ≤
          ∑ i, ∑ j, weightedInvGramOnEuclid (g t) α i j y * ξ i * ξ j) ∧
      (∀ t ∈ Icc lo hi, ∀ y ∈ closure O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
        (∑ i, ∑ j, weightedInvGramOnEuclid (g t) α i j y * ξ i * ξ j) ≤
          N * ∑ i, (ξ i)^2) ∧
      (∀ t ∈ Icc lo hi, ∀ y ∈ closure O, ∀ i j,
        |weightedInvGramOnEuclid (g t) α i j y| ≤ N) := by
  let K := Icc lo hi ×ˢ closure O
  have hK : IsCompact K := isCompact_Icc.prod hOc
  have hρ := (chart_density_smooth hg α hOs).continuousOn.mono (prod_mono hKD Subset.rfl)
  have hρpos (p : ℝ × Eucl) (hp : p ∈ K) : 0 < densityOnEuclid (g p.1) α p.2 :=
    densityOnEuclid_pos (g p.1) α (hOs hp.2)
  have hS := chart_scalar_continuous hg hKD hpde α hOs
  have hAc : ContinuousOn (fun p : ℝ × Eucl =>
      fun i j : Fin (Module.finrank ℝ E) => weightedInvGramOnEuclid (g p.1) α i j p.2) K :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (chart_weighted_smooth hg α hOs i j).continuousOn.mono (prod_mono hKD Subset.rfl)
  obtain ⟨Br, hBr⟩ := hK.exists_bound_of_continuousOn hρ
  have hρi : ContinuousOn (fun p : ℝ × Eucl =>
      (densityOnEuclid (g p.1) α p.2)⁻¹) K :=
    hρ.inv₀ (fun p hp => (hρpos p hp).ne')
  obtain ⟨Bi, hBi⟩ := hK.exists_bound_of_continuousOn hρi
  obtain ⟨Bs, hBs⟩ := hK.exists_bound_of_continuousOn hS
  obtain ⟨Ba, hBa⟩ := hK.exists_bound_of_continuousOn hAc
  obtain ⟨c, hc, hcoer⟩ := exists_uniform_weighted_inv_gram_quadratic_lower_bound
    (G := nativeMetricFamily D g) hg isCompact_Icc hKD α hOc hOs
  let d : ℝ := Fintype.card (Fin (Module.finrank ℝ E))
  let N := 1 + |R| + |Br| + |Bi| + |Bs| + |Ba| + |Ba| * d + c⁻¹
  have hd : 0 ≤ d := by positivity
  have hc' : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hprod : 0 ≤ |Ba| * d := mul_nonneg (abs_nonneg _) hd
  have hN : 1 ≤ N := by
    dsimp only [N]
    linarith [abs_nonneg R, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bs, abs_nonneg Ba]
  have hRN : R ≤ N := by
    dsimp only [N]
    linarith [le_abs_self R, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bs, abs_nonneg Ba]
  have hrN : Br ≤ N := by
    dsimp only [N]
    linarith [le_abs_self Br, abs_nonneg R, abs_nonneg Bi, abs_nonneg Bs, abs_nonneg Ba]
  have hiN : Bi ≤ N := by
    dsimp only [N]
    linarith [le_abs_self Bi, abs_nonneg R, abs_nonneg Br, abs_nonneg Bs, abs_nonneg Ba]
  have hsN : Bs ≤ N := by
    dsimp only [N]
    linarith [le_abs_self Bs, abs_nonneg R, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Ba]
  have haN : |Ba| ≤ N := by
    dsimp only [N]
    linarith [abs_nonneg R, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bs]
  have hadN : |Ba| * d ≤ N := by
    dsimp only [N]
    linarith [abs_nonneg R, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bs, abs_nonneg Ba]
  have hcN : N⁻¹ ≤ c := inv_le_of_inv_le₀ hc (by
    dsimp only [N]
    linarith [abs_nonneg R, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bs, abs_nonneg Ba])
  have hentry (t y) (ht : t ∈ Icc lo hi) (hy : y ∈ closure O) (i j) :
      |weightedInvGramOnEuclid (g t) α i j y| ≤ |Ba| := by
    have he := (norm_le_pi_norm (fun j => weightedInvGramOnEuclid (g t) α i j y) j).trans
      (norm_le_pi_norm (fun i j => weightedInvGramOnEuclid (g t) α i j y) i)
    have he' : |weightedInvGramOnEuclid (g t) α i j y| ≤
        ‖fun i j => weightedInvGramOnEuclid (g t) α i j y‖ := by
      simpa only [Real.norm_eq_abs] using he
    exact he'.trans ((hBa (t,y) ⟨ht,hy⟩).trans (le_abs_self Ba))
  refine ⟨N, hN, hRN, ?_, ?_, ?_, ?_⟩
  · intro t ht y hy
    have hp := hρpos (t,y) ⟨ht,hy⟩
    refine ⟨inv_le_of_inv_le₀ hp ?_, ?_, ?_⟩
    · have hh : |(densityOnEuclid (g t) α y)⁻¹| ≤ Bi := by
        simpa only [Real.norm_eq_abs] using hBi (t,y) ⟨ht,hy⟩
      exact (le_abs_self _).trans (hh.trans hiN)
    · have hh : |densityOnEuclid (g t) α y| ≤ Br := by
        simpa only [Real.norm_eq_abs] using hBr (t,y) ⟨ht,hy⟩
      exact (le_abs_self _).trans (hh.trans hrN)
    · have hh : |metricScalarAt (g t)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))| ≤ Bs := by
        simpa only [Real.norm_eq_abs] using hBs (t,y) ⟨ht,hy⟩
      exact hh.trans hsN
  · intro t ht y hy ξ
    have h := hcoer t ht y hy (WithLp.toLp 2 ξ)
    have hn : ‖(WithLp.toLp 2 ξ : Eucl)‖ ^ 2 = ∑ i, (ξ i)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      change ‖ξ i‖^2 = (ξ i)^2
      simp only [Real.norm_eq_abs, sq_abs]
    have he : ⟪(WithLp.toLp 2 ξ : Eucl), _root_.DeGiorgi.matMulE
        (Matrix.of fun i j => weightedInvGramOnEuclid (g t) α i j y)
        (WithLp.toLp 2 ξ)⟫_ℝ =
        ∑ i, ∑ j, weightedInvGramOnEuclid (g t) α i j y * ξ i * ξ j := by
      change (_root_.DeGiorgi.matMulE _ _).ofLp ⬝ᵥ star (WithLp.toLp 2 ξ).ofLp = _
      rw [_root_.DeGiorgi.matMulE_ofLp, dotProduct_comm]
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Matrix.of_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change ξ i * (weightedInvGramOnEuclid (g t) α i j y * ξ j) = _
      ring
    change c * ‖(WithLp.toLp 2 ξ : Eucl)‖ ^ 2 ≤
      ⟪(WithLp.toLp 2 ξ : Eucl), _root_.DeGiorgi.matMulE
        (Matrix.of fun i j => weightedInvGramOnEuclid (g t) α i j y)
        (WithLp.toLp 2 ξ)⟫_ℝ at h
    rw [hn, he] at h
    exact (mul_le_mul_of_nonneg_right hcN (Finset.sum_nonneg fun i _ => sq_nonneg (ξ i))).trans h
  · intro t ht y hy ξ
    exact (finite_quadratic_upper _ (abs_nonneg Ba) (hentry t y ht hy) ξ).trans
      (mul_le_mul_of_nonneg_right hadN (Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)))
  · intro t ht y hy i j
    exact (hentry t y ht hy i j).trans haN

private lemma physical_chart_testing
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (hw : ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let pt := projIcc lo hi hlt.le
      let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
      let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) -
        scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) b -
        ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
        Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) (volume.restrict (Icc lo hi)) ∧
        (∫ r in Icc lo hi, deriv η r * Pψ r + η r * Qψ r) =
          -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ univ ×ˢ O) (hφhi : ∀ y, φ (hi,y) = 0) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let L := fun r =>
      (∫ y in O, densityOnEuclid (g r) α y * scalarH1ToL2 g₀ (V r) (κ y) *
        fderiv ℝ φ (r,y) (1,0)) +
      (∫ y in O, densityOnEuclid (g r) α y * F r (κ y) * φ (r,y)) -
      (∫ y in O, densityOnEuclid (g r) α y * metricScalarAt (g r) (κ y) *
        scalarH1ToL2 g₀ (V r) (κ y) * φ (r,y)) -
      (∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g r) α i j y *
        scalarChartPartial g₀ α hO hOc hOs i (V r) y *
        fderiv ℝ (fun z => φ (r,z)) y (EuclideanSpace.single j 1))
    Integrable L (volume.restrict (Icc lo hi)) ∧
      (∫ r in Icc lo hi, L r) =
        -(∫ y in O, densityOnEuclid (g lo) α y * f₀ (κ y) * φ (lo,y)) := by
  dsimp only
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let φ' : ℝ × Eucl → ℝ := fun p => fderiv ℝ φ p (1,0)
  have hφ' : ContDiff ℝ ∞ φ' :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφ'c : HasCompactSupport φ' := hφc.fderiv_apply ℝ (1,0)
  have hφ's : tsupport φ' ⊆ univ ×ˢ O :=
    (tsupport_fderiv_apply_subset ℝ (1,0)).trans hφs
  have htarget : (univ : Set ℝ) ×ˢ O ⊆ univ ×ˢ Chart.chartTargetEuclid (I := I) α :=
    prod_mono Subset.rfl (subset_closure.trans hOs)
  let f : ℝ → M → ℝ := fun t => Chart.chartPullback I α (fun y => φ (t,y))
  let f' : ℝ → M → ℝ := fun t => Chart.chartPullback I α (fun y => φ' (t,y))
  have hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) :=
    Chart.chartPullback_contMDiff_prod_of_hasCompactSupport (I := I) α hφ hφc
      (hφs.trans htarget)
  have hfc : HasCompactSupport (Function.uncurry f) :=
    Chart.hasCompactSupport_chartPullback_prod (I := I) (φ := φ) α hφc (hφs.trans htarget)
  have hfc' : HasCompactSupport (Function.uncurry f') :=
    Chart.hasCompactSupport_chartPullback_prod (I := I) (φ := φ') α hφ'c (hφ's.trans htarget)
  let Kx := Prod.snd '' tsupport (Function.uncurry f) ∪
    Prod.snd '' tsupport (Function.uncurry f')
  have hKx : IsCompact Kx := (hfc.image continuous_snd).union (hfc'.image continuous_snd)
  have hs (r : ℝ) : support (f r) ⊆ Kx := by
    intro x hx
    exact Or.inl ⟨(r,x), subset_tsupport (Function.uncurry f) hx, rfl⟩
  have hs' (r : ℝ) : support (f' r) ⊆ Kx := by
    intro x hx
    exact Or.inr ⟨(r,x), subset_tsupport (Function.uncurry f') hx, rfl⟩
  obtain ⟨Z,Z',hZ,hd,hZf,hZf'⟩ :=
    exists_chartCore_time_regular g₀ α hφ hφc (hφs.trans htarget)
  have hz : Z hi = 0 := by
    apply scalarH1ToL2_injective g₀
    rw [map_zero]
    apply Lp.ext
    filter_upwards [hZf hi, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g₀)] with x hx hz
    rw [hx, hz]
    have hh : (fun y => φ (hi,y)) = 0 := funext hφhi
    rw [hh]
    by_cases hx : x ∈ (chartAt H α).source
    · rw [Chart.chartPullback_apply_of_mem (I := I) α _ hx]
      rfl
    · rw [Chart.chartPullback_apply_of_notMem (I := I) α _ hx]
      rfl
  have ht := physical_time_testing g₀ hg hlt hKD hb hpde f₀ F V hw
    Z Z' hZ hd hz f f' hZf hZf' hKx hs hs'
  have hslice (r : ℝ) : tsupport (fun y => φ (r,y)) ⊆ O := by
    intro y hy
    exact (hφs (tsupport_comp_subset_preimage φ
      (continuous_const.prodMk continuous_id) hy)).2
  have hslice' (r : ℝ) : tsupport (fun y => φ' (r,y)) ⊆ O := by
    intro y hy
    exact (hφ's (tsupport_comp_subset_preimage φ'
      (continuous_const.prodMk continuous_id) hy)).2
  let hsm : ∀ r, ContMDiff I 𝓘(ℝ) ∞ (f r) := fun r x => (hf (r,x)).curry_right
  have hcore (r : ℝ) : Z r = smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ (f r) (hsm r)
        (chartPullback_support α (hφc.comp_prodMk_right r)
          ((hslice r).trans (subset_closure.trans hOs))).1⟩ := by
    apply scalarH1ToL2_injective g₀
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    apply Lp.ext
    filter_upwards [hZf r, MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g₀
      (SmoothCcTensor.ofScalar g₀ (f r) (hsm r)
        (chartPullback_support α (hφc.comp_prodMk_right r)
          ((hslice r).trans (subset_closure.trans hOs))).1) 2)] with x hx hy
    exact hx.trans ((congrFun (SmoothCcTensor.scalar0_ofScalar g₀ (f r) (hsm r)
      (chartPullback_support α (hφc.comp_prodMk_right r)
        ((hslice r).trans (subset_closure.trans hOs))).1) x).symm.trans hy.symm)
  have heq : (fun r =>
      (∫ x, scalarH1ToL2 g₀ (V r) x * f' r x
        ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) +
      (∫ x, F r x * f r x ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) -
      scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le r) (V r) (Z r) -
      ∫ x, metricScalarAt (g (projIcc lo hi hlt.le r)) x *
        scalarH1ToL2 g₀ (V r) x * f r x
        ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r =>
      (∫ y in O, densityOnEuclid (g r) α y * scalarH1ToL2 g₀ (V r) (κ y) * φ' (r,y)) +
      (∫ y in O, densityOnEuclid (g r) α y * F r (κ y) * φ (r,y)) -
      (∫ y in O, densityOnEuclid (g r) α y * metricScalarAt (g r) (κ y) *
        scalarH1ToL2 g₀ (V r) (κ y) * φ (r,y)) -
      ∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g r) α i j y *
        scalarChartPartial g₀ α hO hOc hOs i (V r) y *
        fderiv ℝ (fun z => φ (r,z)) y (EuclideanSpace.single j 1)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with r hr
    have hpt : (projIcc lo hi hlt.le r : ℝ) = r := congrArg Subtype.val (projIcc_of_mem hlt.le hr)
    simp only [hpt]
    have he := (transportedEnergy_chartPullback g₀ (g r) (hb r hr) α hO hOc hOs
      (V r) (fun y => φ (r,y)) (hφc.comp_prodMk_right r) (hslice r)
      (hsm r)).2
    have he' : scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le r) (V r) (Z r) =
        ∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g r) α i j y *
          scalarChartPartial g₀ α hO hOc hOs i (V r) y *
          fderiv ℝ (fun z => φ (r,z)) y (EuclideanSpace.single j 1) := by
      rw [projIcc_of_mem hlt.le hr, hcore]
      exact he
    rw [he']
    have htime := integral_chartPullback (g r) α (ψ := fun y => φ' (r,y))
      (Lp.stronglyMeasurable (scalarH1ToL2 g₀ (V r))).measurable
      ((hφ'.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      (hφ'c.comp_prodMk_right r) (subset_closure.trans hOs) (hslice' r)
    have hsource := integral_chartPullback (g r) α (ψ := fun y => φ (r,y))
      (Lp.stronglyMeasurable (F r)).measurable
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      (hφc.comp_prodMk_right r) (subset_closure.trans hOs) (hslice r)
    have hcurv := integral_chartPullback (g r) α
      (u := fun x => metricScalarAt (g r) x * scalarH1ToL2 g₀ (V r) x)
      (ψ := fun y => φ (r,y))
      ((metricScalar_smooth (g r)).continuous.measurable.mul
        (Lp.stronglyMeasurable (scalarH1ToL2 g₀ (V r))).measurable)
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      (hφc.comp_prodMk_right r) (subset_closure.trans hOs) (hslice r)
    simp only [f, f']
    rw [htime, hsource, hcurv]
    simp only [mul_assoc]
    ring
  have hinit := integral_chartPullback (g lo) α (ψ := fun y => φ (lo,y))
    (Lp.stronglyMeasurable f₀).measurable
    ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    (hφc.comp_prodMk_right lo) (subset_closure.trans hOs) (hslice lo)
  refine ⟨ht.1.congr heq, ?_⟩
  rw [← integral_congr_ae heq, ht.2]
  exact congrArg Neg.neg hinit

private def chartEquationConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let μO := (volume : Measure Eucl).restrict O
  let μProd := ν.prod μO
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let R := chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 g₀)
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let ρ := fun t y => densityOnEuclid (I := I) (g t) α y
  let A := fun t i j y => weightedInvGramOnEuclid (I := I) (g t) α i j y
  let S := fun t y => metricScalarAt (g t) (κ y)
  ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => ρ p.1 p.2) (D.regular ×ˢ O) ∧
  (∀ i j : Fin (Module.finrank ℝ E),
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => A p.1 i j p.2) (D.regular ×ˢ O)) ∧
  (∀ t ∈ K, ∀ y ∈ O, HasDerivAt (fun r => ρ r y) (-S t y * ρ t y) t) ∧
  ∃ N : ℝ, 1 ≤ N ∧
    (∀ t ∈ K, ∀ y ∈ closure O, N⁻¹ ≤ ρ t y ∧ ρ t y ≤ N ∧ |S t y| ≤ N) ∧
    (∀ t ∈ K, ∀ y ∈ closure O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      N⁻¹ * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, A t i j y * ξ i * ξ j) ∧
    (∀ t ∈ K, ∀ y ∈ closure O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      (∑ i, ∑ j, A t i j y * ξ i * ξ j) ≤ N * (∑ i, (ξ i) ^ 2)) ∧
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      let U : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (Q.compLpL 2 ν V)
      let DU : Fin (Module.finrank ℝ E) → Lp ℝ 2 μProd := fun i =>
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
          ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)
      let Hsrc : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (R.compLpL 2 ν F)
      (‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) + ‖Hsrc‖ ^ 2 ≤
        N * (‖V‖ ^ 2 + ‖F‖ ^ 2)) ∧
      ((R f₀ : Eucl → ℝ) =ᵐ[μO] fun y => f₀ (κ y)) ∧
      (∀ᵐ t ∂ν, (fun y => U (t, y)) =ᵐ[μO]
        fun y => scalarH1ToL2 g₀ (V t) (κ y)) ∧
      (∀ᵐ t ∂ν, (fun y => Hsrc (t, y)) =ᵐ[μO] fun y => F t (κ y)) ∧
      (∀ i, ∀ᵐ t ∂ν, (fun y => DU i (t, y)) =ᵐ[μO]
        (scalarChartPartial g₀ α hO hOc hOs i (V t) : Eucl → ℝ)) ∧
      (∀ᵐ t ∂ν, ∀ i : Fin (Module.finrank ℝ E),
        _root_.DeGiorgi.HasWeakPartialDeriv i
          (fun y => DU i (t, y)) (fun y => U (t, y)) O) ∧
      MemLp (fun p => ρ p.1 p.2 * (Hsrc p - S p.1 p.2 * U p)) 2 μProd ∧
      ∀ (φ : ℝ × Eucl → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ univ ×ˢ O → (∀ y, φ (hi, y) = 0) →
        let TimeTerm := fun p : ℝ × Eucl => ρ p.1 p.2 * U p * fderiv ℝ φ p (1, 0)
        let SourceTerm := fun p : ℝ × Eucl => ρ p.1 p.2 * Hsrc p * φ p
        let CurvatureTerm := fun p : ℝ × Eucl => ρ p.1 p.2 * S p.1 p.2 * U p * φ p
        let FluxTerm := fun p : ℝ × Eucl => ∑ i, ∑ j,
          A p.1 i j p.2 * DU i p * fderiv ℝ (fun y => φ (p.1, y)) p.2
            (EuclideanSpace.single j 1)
        let InitialTerm := fun y : Eucl => ρ lo y * R f₀ y * φ (lo, y)
        Integrable TimeTerm μProd ∧ Integrable SourceTerm μProd ∧
        Integrable CurvatureTerm μProd ∧ Integrable FluxTerm μProd ∧
        Integrable InitialTerm μO ∧
        (∫ p, TimeTerm p + SourceTerm p - CurvatureTerm p - FluxTerm p ∂μProd) =
          -(∫ y, InitialTerm y ∂μO)

/-- The actual local coordinate weak equation, with geometry-first coefficient bounds and
product-L² coordinate data, for the original moving scalar weak-boundary law. -/
theorem scalarWeakBoundaryChartEquation
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    chartEquationConclusion g₀ hg hlt hKD hb hpde α hO hOc hOs := by
  unfold chartEquationConclusion
  intro μ₀ L X K ν μO μProd pt μ e R Q κ ρ A S
  let P := fun i => scalarChartPartial g₀ α hO hOc hOs i
  let B := ‖Q‖^2 + (∑ i, ‖P i‖^2) + ‖R‖^2
  have hρ := (chart_density_smooth hg α hOs).continuousOn.mono
    (prod_mono hKD Subset.rfl)
  have hS := chart_scalar_continuous hg hKD hpde α hOs
  have hA := fun i j => (chart_weighted_smooth hg α hOs i j).continuousOn.mono
    (prod_mono hKD Subset.rfl)
  obtain ⟨N,hN,hBN,hρN,hAl,hAu,_⟩ := chart_uniform_bounds hg hKD hpde α hOc hOs B
  refine And.intro (chart_density_smooth hg α (subset_closure.trans hOs)) ?_
  refine And.intro (fun i j => chart_weighted_smooth hg α
    (subset_closure.trans hOs) i j) ?_
  refine And.intro (fun t ht y hy => chart_density_derivative hg (hKD ht)
    (hpde t ht) α (hOs (subset_closure hy))) ?_
  refine ⟨N, hN, hρN, hAl, hAu, ?_⟩
  intro f₀ F V hw U DU Hsrc
  have hUn : ‖U‖^2 ≤ ‖Q‖^2 * ‖V‖^2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg U) (uncurry_clm_norm Q V) 2
  have hHn : ‖Hsrc‖^2 ≤ ‖R‖^2 * ‖F‖^2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg Hsrc) (uncurry_clm_norm R F) 2
  have hDn : (∑ i, ‖DU i‖^2) ≤ (∑ i, ‖P i‖^2) * ‖V‖^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (DU i)) (uncurry_clm_norm (P i) V) 2
  have hsum : 0 ≤ ∑ i, ‖P i‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm : ‖U‖^2 + (∑ i, ‖DU i‖^2) + ‖Hsrc‖^2 ≤ N * (‖V‖^2 + ‖F‖^2) := by
    have hbound := mul_le_mul_of_nonneg_right hBN (add_nonneg (sq_nonneg ‖V‖)
      (sq_nonneg ‖F‖))
    dsimp only [B] at hbound
    nlinarith [mul_nonneg (sq_nonneg ‖Q‖) (sq_nonneg ‖F‖),
      mul_nonneg hsum (sq_nonneg ‖F‖), mul_nonneg (sq_nonneg ‖R‖) (sq_nonneg ‖V‖)]
  have hRf := chartRestrictionLp_coeFn g₀ α hO.measurableSet hOc hOs 2 f₀
  obtain ⟨hU,hDU,hweak⟩ := chart_product_slices g₀ α hO hOc hOs V
  have hH := chart_source_slices g₀ α hO hOc hOs F
  have hbase := product_test_integrabilities hlt.le hO hOc
    (fun p => densityOnEuclid (g p.1) α p.2)
    (fun p => metricScalarAt (g p.1)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2)))
    (fun i j p => weightedInvGramOnEuclid (g p.1) α i j p.2)
    hρ hS hA U Hsrc DU (R f₀)
  refine ⟨hnorm,hRf,hU,hH,hDU,hweak,(hbase 0 contDiff_const).1, ?_⟩
  intro φ hφ hφc hφs hφhi TimeTerm SourceTerm CurvatureTerm FluxTerm InitialTerm
  obtain ⟨_,hT,hSrc,hCurv,hFlux,hInit⟩ := hbase φ hφ
  refine ⟨hT,hSrc,hCurv,hFlux,hInit, ?_⟩
  have hphys := physical_chart_testing g₀ hg hlt hKD hb hpde f₀ F V hw
    α hO hOc hOs φ hφ hφc hφs hφhi
  exact product_test_equation (fun p => ρ p.1 p.2) (fun p => S p.1 p.2)
    U Hsrc (fun i j p => A p.1 i j p.2) (fun i => DU i)
    (fun r y => scalarH1ToL2 g₀ (V r) (κ y)) (fun r y => F r (κ y))
    (fun i r => scalarChartPartial g₀ α hO hOc hOs i (V r))
    (R f₀) (fun y => f₀ (κ y)) φ hU hH hDU hRf hT hSrc hCurv hFlux hphys.2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
