/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.HeatKernel.DirichletInteriorKernelPositivity

/-!
# Continuous space-time Dirichlet kernels

Full support and the exact semigroup representation identify evaluation vectors
at different positive times. The bounded C₀ semigroup then gives joint continuity
in time and space. Half-time factorization produces a nonnegative symmetric
kernel, with its L² row evolution and convolution identity over the manifold.
All conclusions concern interior chart regions of a compact manifold with
boundary. Smoothness, strict positivity, and complete exhaustion remain separate.
-/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
attribute [local instance] Measure.Subtype.measureSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

/-- Heat-evaluation vectors are jointly continuous in positive time and the interior chart point,
and evolve by the original Dirichlet semigroup. -/
theorem exists_dirichletHeatInteriorTimeContinuousRiesz (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) :
    ∃ p : Ioi (0 : ℝ) × V → L2, Continuous p ∧
      (∀ (t : Ioi (0 : ℝ)) (u : L2), (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => inner ℝ (p (t, z)) u) ∧
      (∀ (a b : Ioi (0 : ℝ)), (a : ℝ) ≤ b → ∀ z,
        p (b, z) = dirichletHeatSemigroup g ((b : ℝ) - a) (p (a, z))) := by
  choose p hpc hpr hpb using fun t : Ioi (0 : ℝ) =>
    exists_dirichletHeatInteriorContinuousRiesz g α hΩ hΩc hΩs hV hVΩ t.property
  let : (volume : Measure V).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hV.isOpenEmbedding_subtypeVal
  have hsym (t : ℝ) (u v : L2) :
      inner ℝ (dirichletHeatSemigroup g t u) v =
        inner ℝ u (dirichletHeatSemigroup g t v) :=
    abstractSpectralSemigroup_inner (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) t u v
  have hfac (a b : Ioi (0 : ℝ)) (hab : (a : ℝ) ≤ b) (z : V) :
      p b z = dirichletHeatSemigroup g ((b : ℝ) - a) (p a z) := by
    apply ext_inner_right ℝ
    intro u
    have hsem : dirichletHeatSemigroup g b u =
        dirichletHeatSemigroup g a (dirichletHeatSemigroup g ((b : ℝ) - a) u) := by
      have hab0 : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab
      have heq : (b : ℝ) = (a : ℝ) + ((b : ℝ) - a) := by ring
      conv_lhs => rw [heq]
      rw [(dirichletHeatSemigroup g).apply_add _ _ a.property.le hab0]
      rfl
    have ha := hpr a (dirichletHeatSemigroup g ((b : ℝ) - a) u)
    have hb := hpr b u
    rw [hsem] at hb
    have heq : (fun w => inner ℝ (p b w) u) =ᵐ[volume]
        fun w => inner ℝ (dirichletHeatSemigroup g ((b : ℝ) - a) (p a w)) u := by
      filter_upwards [ha, hb] with w hwa hwb
      rw [hsym]
      exact hwb.symm.trans hwa
    have hp := Measure.eq_of_ae_eq heq ((hpc b).inner continuous_const)
      (((dirichletHeatSemigroup g ((b : ℝ) - a)).continuous.comp (hpc a)).inner
        continuous_const)
    exact congrFun hp z
  refine ⟨fun tz => p tz.1 tz.2, ?_, hpr, hfac⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  let a : Ioi (0 : ℝ) := ⟨(t : ℝ) / 2, by exact half_pos (show 0 < (t : ℝ) from t.property)⟩
  have hat : (a : ℝ) < t := half_lt_self t.property
  have htime : Continuous (fun tz : Ioi (0 : ℝ) × V => (tz.1 : ℝ) - a) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hdata : Continuous (fun tz : Ioi (0 : ℝ) × V => p a tz.2) :=
    (hpc a).comp continuous_snd
  have hlocal : ContinuousAt
      (fun tz : Ioi (0 : ℝ) × V =>
        dirichletHeatSemigroup g ((tz.1 : ℝ) - a) (p a tz.2)) (t, z) := by
    have hS : ContinuousAt (fun tv : ℝ × L2 => dirichletHeatSemigroup g tv.1 tv.2)
        ((t : ℝ) - a, p a z) :=
      (dirichletHeatSemigroup g).continuousOn_uncurry.continuousAt
        (prod_mem_nhds (Ici_mem_nhds (sub_pos.mpr hat)) Filter.univ_mem)
    exact hS.comp_of_eq (htime.continuousAt.prodMk hdata.continuousAt) rfl
  apply hlocal.congr_of_eventuallyEq
  have htlarge : ∀ᶠ tz : Ioi (0 : ℝ) × V in 𝓝 (t, z), (a : ℝ) < tz.1 :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds hat)
  filter_upwards [htlarge] with tz htz
  exact hfac a tz.1 htz.le tz.2

/-- One jointly continuous interior kernel has nonnegative symmetric values, the exact heat
integral formula, row evolution, and the convolution identity for two positive times. -/
theorem exists_dirichletHeatInteriorSpaceTimeKernel (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) :
    ∃ (K : Ioi (0 : ℝ) × (V × V) → ℝ) (q : Ioi (0 : ℝ) × V → L2),
      Continuous K ∧ Continuous q ∧
      (∀ t z w, K (t, z, w) = K (t, w, z)) ∧
      (∀ t z w, 0 ≤ K (t, z, w)) ∧
      (∀ t z, (fun w : V => q (t, z)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm w))) =ᵐ[volume]
          fun w => K (t, z, w)) ∧
      (∀ (t : Ioi (0 : ℝ)) (u : L2), (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => ∫ y, q (t, z) y * u y ∂(riemannianVolumeMeasure I_hs M g)) ∧
      (∀ (a b : Ioi (0 : ℝ)), (a : ℝ) ≤ b → ∀ z,
        q (b, z) = dirichletHeatSemigroup g ((b : ℝ) - a) (q (a, z))) ∧
      (∀ (a b : Ioi (0 : ℝ)) z w,
        K (⟨(a : ℝ) + b, show (0 : ℝ) < (a : ℝ) + b from
          add_pos a.property b.property⟩, z, w) =
          ∫ y, q (a, z) y * q (b, w) y ∂(riemannianVolumeMeasure I_hs M g)) := by
  obtain ⟨p, hpc, hpr, hfac⟩ := exists_dirichletHeatInteriorTimeContinuousRiesz
    g α hΩ hΩc hΩs hV hVΩ
  let half : Ioi (0 : ℝ) → Ioi (0 : ℝ) :=
    fun t => ⟨(t : ℝ) / 2, by exact half_pos (show 0 < (t : ℝ) from t.property)⟩
  have hhalf : Continuous half :=
    (continuous_subtype_val.div_const 2).subtype_mk _
  have hhalf_le (t : Ioi (0 : ℝ)) : ((half t : Ioi (0 : ℝ)) : ℝ) ≤ t :=
    (half_le_self_iff).mpr t.property.le
  have hsub (t : Ioi (0 : ℝ)) : (t : ℝ) - half t = half t := by
    dsimp only [half]
    ring
  let K : Ioi (0 : ℝ) × (V × V) → ℝ :=
    fun tzw => inner ℝ (p (half tzw.1, tzw.2.1)) (p (half tzw.1, tzw.2.2))
  have hVc := hΩc.of_isClosed_subset isClosed_closure (hVΩ.trans subset_closure)
  have hVs : closure V ⊆ toEuclidean (E := EuN) '' (extChartAt I_hs α).target :=
    (hVΩ.trans subset_closure |>.trans hΩs).trans (image_mono interior_subset)
  let : (volume : Measure V).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hV.isOpenEmbedding_subtypeVal
  have hpnonneg (t : Ioi (0 : ℝ)) (z : V) :
      ∀ᵐ x ∂(riemannianVolumeMeasure I_hs M g), 0 ≤ p (t, z) x := by
    apply MeasureTheory.L2.ae_nonneg_of_inner_nonneg
    intro u hu
    have hheat := dirichletHeatSemigroup_nonneg g t.property.le u hu
    have hchart := (ae_restrict_iff_subtype hV.measurableSet).mp
      (ae_chartInverse_of_ae g α hV.measurableSet hVc hVs hheat)
    have ha : ∀ᵐ w : V ∂volume, 0 ≤ inner ℝ (p (t, w)) u := by
      filter_upwards [hchart, hpr t u] with w hw heq
      rw [← heq]
      exact hw
    have heq := Measure.eq_of_ae_eq (ha.mono fun w hw => min_eq_right hw)
      (((hpc.comp (continuous_const.prodMk continuous_id)).inner continuous_const).min
        continuous_const) continuous_const
    exact min_eq_right_iff.mp (congrFun heq z)
  have hK : Continuous K :=
    (hpc.comp ((hhalf.comp continuous_fst).prodMk continuous_snd.fst)).inner
      (hpc.comp ((hhalf.comp continuous_fst).prodMk continuous_snd.snd))
  have hrow (t : Ioi (0 : ℝ)) (z : V) :
      (fun w : V => p (t, z)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm w))) =ᵐ[volume]
          fun w => K (t, z, w) := by
    rw [hfac (half t) t (hhalf_le t) z, hsub]
    filter_upwards [hpr (half t) (p (half t, z))] with w hw
    exact hw.trans (real_inner_comm _ _)
  refine ⟨K, p, hK, hpc, ?_, ?_, hrow, ?_, hfac, ?_⟩
  · intro t z w
    exact real_inner_comm _ _
  · intro t z w
    change 0 ≤ inner ℝ (p (half t, z)) (p (half t, w))
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hpnonneg (half t) z, hpnonneg (half t) w] with x hz hw
    change 0 ≤ inner ℝ (p (half t, z) x) (p (half t, w) x)
    simpa only [RCLike.inner_apply, conj_trivial] using mul_nonneg hw hz
  · intro t u
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using hpr t u
  · intro a b z w
    let c : Ioi (0 : ℝ) := ⟨(a : ℝ) + b,
      show (0 : ℝ) < (a : ℝ) + b from add_pos a.property b.property⟩
    have hac : (a : ℝ) ≤ c :=
      le_add_of_nonneg_right (show 0 ≤ (b : ℝ) from b.property.le)
    have hca : (c : ℝ) - a = b := by dsimp only [c]; ring
    have hevol : p (c, z) = dirichletHeatSemigroup g b (p (a, z)) := by
      rw [hfac a c hac z, hca]
    have hae : (fun v => K (c, z, v)) =ᵐ[volume]
        fun v => inner ℝ (p (b, v)) (p (a, z)) := by
      have hr := hrow c z
      rw [hevol] at hr
      exact hr.symm.trans (hpr b (p (a, z)))
    have heq := Measure.eq_of_ae_eq hae
      (hK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      ((hpc.comp (continuous_const.prodMk continuous_id)).inner continuous_const)
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial] using congrFun heq w

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
