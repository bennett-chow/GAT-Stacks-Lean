/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.HeatKernel.DirichletInteriorContinuousKernel
import RicciFlow.Analysis.Parabolic.DirichletHeatPositivity
import RicciFlow.MeasureTheory.Function.LpPositivity

/-!
# Nonnegative continuous interior Dirichlet kernels

Heat positivity and full support of chart volume make the Riesz evaluation
vectors nonnegative. Their positive-time Gram kernel is therefore nonnegative
everywhere and retains symmetry, continuity, and the actual integral formula.
This is a fixed-time interior result on a compact manifold with boundary;
strict positivity and complete-manifold exhaustion require further analysis.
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

/-- A continuous, symmetric, nonnegative interior kernel representing the actual heat semigroup. -/
theorem exists_dirichletHeatInteriorNonnegativeContinuousKernel (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) {t : ℝ} (ht : 0 < t) :
    ∃ (K : V × V → ℝ) (q : V → L2), Continuous K ∧ Continuous q ∧
      (∀ z w, K (z, w) = K (w, z)) ∧
      (∀ z w, 0 ≤ K (z, w)) ∧
      (∀ z, (fun w : V => q z
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm w))) =ᵐ[volume]
          fun w => K (z, w)) ∧
      (∀ u : L2, (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => ∫ y, q z y * u y ∂(riemannianVolumeMeasure I_hs M g)) := by
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have hst : s + s = t := add_halves t
  obtain ⟨p, hpc, hpr, _⟩ := exists_dirichletHeatInteriorContinuousRiesz
    g α hΩ hΩc hΩs hV hVΩ hs
  have hVc := hΩc.of_isClosed_subset isClosed_closure (hVΩ.trans subset_closure)
  have hVs : closure V ⊆ toEuclidean (E := EuN) '' (extChartAt I_hs α).target :=
    (hVΩ.trans subset_closure |>.trans hΩs).trans (image_mono interior_subset)
  let : (volume : Measure V).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hV.isOpenEmbedding_subtypeVal
  have hpairpos (u : L2)
      (hu : ∀ᵐ x ∂(riemannianVolumeMeasure I_hs M g), 0 ≤ u x) (z : V) :
      0 ≤ inner ℝ (p z) u := by
    have hheat := dirichletHeatSemigroup_nonneg g hs.le u hu
    have hchart := (ae_restrict_iff_subtype hV.measurableSet).mp
      (ae_chartInverse_of_ae g α hV.measurableSet hVc hVs hheat)
    have ha : ∀ᵐ w : V ∂volume, 0 ≤ inner ℝ (p w) u := by
      filter_upwards [hchart, hpr u] with w hw heq
      rw [← heq]
      exact hw
    have heq := Measure.eq_of_ae_eq (ha.mono fun w hw => min_eq_right hw)
      ((hpc.inner continuous_const).min continuous_const) continuous_const
    exact min_eq_right_iff.mp (congrFun heq z)
  have hpnonneg (z : V) : ∀ᵐ x ∂(riemannianVolumeMeasure I_hs M g), 0 ≤ p z x :=
    MeasureTheory.L2.ae_nonneg_of_inner_nonneg (p z) (fun u hu => hpairpos u hu z)
  let S := dirichletHeatSemigroup g s
  let K : V × V → ℝ := fun zw => inner ℝ (p zw.1) (p zw.2)
  let q : V → L2 := fun z => S (p z)
  have hsym (u v : L2) : inner ℝ (S u) v = inner ℝ u (S v) :=
    abstractSpectralSemigroup_inner (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) s u v
  refine ⟨K, q, (hpc.comp continuous_fst).inner (hpc.comp continuous_snd),
    S.continuous.comp hpc, ?_, ?_, ?_, ?_⟩
  · intro z w
    exact real_inner_comm _ _
  · intro z w
    change 0 ≤ inner ℝ (p z) (p w)
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hpnonneg z, hpnonneg w] with x hz hw
    change 0 ≤ inner ℝ (p z x) (p w x)
    simpa only [RCLike.inner_apply, conj_trivial] using mul_nonneg hw hz
  · intro z
    filter_upwards [hpr (p z)] with w hw
    exact hw.trans (real_inner_comm _ _)
  · intro u
    have hsem : dirichletHeatSemigroup g t u = S (S u) := by
      rw [← hst, (dirichletHeatSemigroup g).apply_add s s hs.le hs.le]
      rfl
    rw [hsem]
    have hpair : (fun z : V => S (S u)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => inner ℝ (q z) u := by
      simpa only [q, hsym] using hpr (S u)
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using hpair
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
