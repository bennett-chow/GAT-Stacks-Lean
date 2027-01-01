/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.ClosedGraphLift
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.InnerProductSpace.Dual
import RicciFlow.Analysis.Elliptic.DirichletDomainInteriorRegularity
import RicciFlow.Analysis.Parabolic.DirichletHeatDomainPowers

/-!
# Interior representation of the Dirichlet heat semigroup

At positive time, the actual spectral Dirichlet heat semigroup admits a unique
bounded linear lift from L² to bounded continuous functions on a precompact
interior chart region. Smooth local representatives come from elliptic domain
regularity; the closed graph theorem supplies the operator bound. Riesz
representation then gives uniformly bounded, weakly continuous L² kernel
sections and an integral formula for the original semigroup.

These are interior compact-domain results. They do not assert joint kernel
smoothness, positivity, complete-manifold existence, or Gaussian bounds.
-/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
attribute [local instance] Measure.Subtype.measureSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

omit [NeZero n] in
private theorem finiteVolume_subtype {V : Set EuStd} (hV : IsOpen V)
    (hVc : IsCompact (closure V)) : IsFiniteMeasure (volume : Measure V) := by
  constructor
  rw [Measure.Subtype.volume_def, comap_subtype_coe_apply hV.measurableSet,
    Set.image_univ, Subtype.range_coe]
  exact lt_of_le_of_lt (measure_mono subset_closure) hVc.measure_lt_top

private def heatChartRestriction (α : M) {V : Set EuStd} (hV : IsOpen V)
    (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ toEuclidean (E := EuN) '' (extChartAt I_hs α).target) (t : ℝ) :
    L2 →L[ℝ] Lp ℝ 2 (volume : Measure V) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : V → EuStd)
    (measurePreserving_subtype_coe hV.measurableSet)).toContinuousLinearMap.comp
      ((chartRestrictionLp g α hV.measurableSet hVc hVs 2).comp (dirichletHeatSemigroup g t))

private theorem heatChartRestriction_coeFn (α : M) {V : Set EuStd} (hV : IsOpen V)
    (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ toEuclidean (E := EuN) '' (extChartAt I_hs α).target) (t : ℝ) (u : L2) :
    (heatChartRestriction g α hV hVc hVs t u : V → ℝ) =ᵐ[volume]
      fun z => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) := by
  have h₁ := Lp.coeFn_compMeasurePreserving
    (chartRestrictionLp g α hV.measurableSet hVc hVs 2 (dirichletHeatSemigroup g t u))
    (measurePreserving_subtype_coe hV.measurableSet)
  have h₂ := (ae_restrict_iff_subtype hV.measurableSet).mp
    (chartRestrictionLp_coeFn g α hV.measurableSet hVc hVs 2 (dirichletHeatSemigroup g t u))
  exact h₁.trans h₂

/-- Positive-time Dirichlet heat evolution has a unique bounded linear lift to
bounded continuous functions on a precompact interior chart region. -/
theorem exists_unique_dirichletHeatInteriorLift (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) {t : ℝ} (ht : 0 < t) :
    ∃! R : L2 →L[ℝ] (V →ᵇ ℝ), ∀ u : L2,
      (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume] R u := by
  have hVc := hΩc.of_isClosed_subset isClosed_closure (hVΩ.trans subset_closure)
  have hVs : closure V ⊆ toEuclidean (E := EuN) '' (extChartAt I_hs α).target :=
    (hVΩ.trans subset_closure |>.trans hΩs).trans (image_mono interior_subset)
  let : IsFiniteMeasure (volume : Measure V) := finiteVolume_subtype hV hVc
  let : (volume : Measure V).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume hV.isOpenEmbedding_subtypeVal
  let T := heatChartRestriction g α hV hVc hVs t
  have hT : ∀ u : L2, ∃ f : V →ᵇ ℝ, T u = BoundedContinuousFunction.toLp 2 volume ℝ f := by
    intro u
    obtain ⟨W, hW, hVW, hWΩ⟩ := hVc.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hVΩ)
    obtain ⟨uH, ⟨huH, huP⟩, _⟩ := exists_unique_dirichletHeat_lift_all_domainPowers g ht u
    obtain ⟨v, hv, huv⟩ := exists_smooth_chartInverse_of_mem_all_dirichletLaplacianDomainPow
      g α hΩ hΩc hΩs hW hWΩ uH huP
    have hvcont := hv.continuousOn.mono hVW
    obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hvcont
    let f : V →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun z => v z, continuousOn_iff_continuous_domRestrict.mp
        (hv.continuousOn.mono (subset_closure.trans hVW))⟩
      (2 * C) (fun x y => by
        calc
          dist (v x) (v y) ≤ ‖v x‖ + ‖v y‖ := dist_le_norm_add_norm _ _
          _ ≤ 2 * C := by
            linarith [hC x (subset_closure x.property), hC y (subset_closure y.property)])
    refine ⟨f, Lp.ext ?_⟩
    have huvV := (ae_restrict_iff_subtype hV.measurableSet).mp
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVW) huv)
    rw [huH] at huvV
    filter_upwards [heatChartRestriction_coeFn g α hV hVc hVs t u, huvV,
      BoundedContinuousFunction.coeFn_toLp (μ := volume) (p := 2) (𝕜 := ℝ) f] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hrange : T.range ≤ (BoundedContinuousFunction.toLp 2 (volume : Measure V) ℝ).range := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨f, hf⟩ := hT u
    exact ⟨f, hf.symm⟩
  obtain ⟨R, hR, _⟩ := ContinuousLinearMap.exists_unique_lift_of_range_le T
    (BoundedContinuousFunction.toLp 2 volume ℝ)
    (BoundedContinuousFunction.toLp_injective volume) hrange
  have hreal (u : L2) : (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume] R u := by
    have heq : T u = BoundedContinuousFunction.toLp 2 volume ℝ (R u) :=
      (congrArg (fun S : L2 →L[ℝ] Lp ℝ 2 (volume : Measure V) => S u) hR).symm
    have hTu : (T u : V → ℝ) =ᵐ[volume] R u := by
      rw [heq]
      exact BoundedContinuousFunction.coeFn_toLp (μ := volume) (p := 2) (𝕜 := ℝ) (R u)
    exact (heatChartRestriction_coeFn g α hV hVc hVs t u).symm.trans hTu
  refine ⟨R, hreal, ?_⟩
  intro S hS
  ext u z
  exact congrFun (Measure.eq_of_ae_eq ((hS u).symm.trans (hreal u))
    (S u).continuous (R u).continuous) z

/-- Interior evaluation is represented by uniformly bounded L² vectors, varying
weakly continuously with the chart point. -/
theorem exists_dirichletHeatInteriorRiesz (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) {t : ℝ} (ht : 0 < t) :
    ∃ k : V → L2,
      (∀ u : L2, Continuous (fun z => inner ℝ (k z) u)) ∧
      (∀ u : L2, (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
          fun z => inner ℝ (k z) u) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖k z‖ ≤ C := by
  obtain ⟨R, hR, _⟩ := exists_unique_dirichletHeatInteriorLift g α hΩ hΩc hΩs hV hVΩ ht
  let k : V → L2 := fun z => (InnerProductSpace.toDual ℝ L2).symm
    ((BoundedContinuousFunction.evalCLM ℝ z).comp R)
  have hk (z : V) (u : L2) : inner ℝ (k z) u = R u z :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨k, ?_, ?_, ‖R‖, norm_nonneg R, ?_⟩
  · intro u
    simp_rw [hk]
    exact (R u).continuous
  · intro u
    simpa only [hk] using hR u
  · intro z
    change ‖(InnerProductSpace.toDual ℝ L2).symm
      ((BoundedContinuousFunction.evalCLM ℝ z).comp R)‖ ≤ ‖R‖
    rw [(InnerProductSpace.toDual ℝ L2).symm.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
    intro u
    exact ((R u).norm_coe_le_norm z).trans (R.le_opNorm u)

/-- The Riesz vectors give an integral representation of the actual Dirichlet
heat semigroup, almost everywhere on each precompact interior chart region. -/
theorem exists_dirichletHeatInteriorIntegralRepresentation (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω) {t : ℝ} (ht : 0 < t) :
    ∃ k : V → L2, ∀ u : L2,
      (fun z : V => dirichletHeatSemigroup g t u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume]
      fun z => ∫ y, k z y * u y ∂(riemannianVolumeMeasure I_hs M g) := by
  obtain ⟨k, _, hrep, _⟩ := exists_dirichletHeatInteriorRiesz g α hΩ hΩc hΩs hV hVΩ ht
  refine ⟨k, fun u => ?_⟩
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using hrep u

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
