import IndexTheory.DeRham.FundamentalClassExistence
import IndexTheory.DeRham.FundamentalClassUniqueness
import IndexTheory.DeRham.OrientedBallIntegral
import IndexTheory.DeRham.OrientedBallExistence
import IndexTheory.DeRham.SmoothLocalHomologyBall
import IndexTheory.DeRham.DeRhamFundamentalClass

/-! # Periods and uniqueness of the smooth fundamental class

The local orientation condition fixes the period of every top form supported in a small
oriented chart ball. A partition of unity then fixes the periods of all top forms on a compact
manifold, without a connectedness assumption.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Set Function
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

/-- Equality with the local orientation class fixes the period of every top form supported
in the corresponding open chart ball. -/
theorem kroneckerChain_eq_integralSimplex_of_locRelClass_eq
    (z : smoothCycles I M (m + 1)) (ψ : OrientedBallParam m o) {r : ℝ}
    (hr : r < 1 / ((m : ℝ) + 1))
    (hz : locRelClass I (ψ.ballImage r)ᶜ (m + 1)
        ⟨z, smoothCycles_le_locRelCycles _ _ z.2⟩ =
      locRelClass I (ψ.ballImage r)ᶜ (m + 1)
        ⟨Finsupp.single ψ.simplex 1, ψ.simplex_mem_locRelCycles hr⟩)
    (η : DifferentialForm I M (m + 1))
    (hsupp : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r) :
    kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η) z =
      integralSimplex η ψ.simplex := by
  have hfA : ∀ σ : SmoothSimplex I M (m + 1),
      (∀ x, σ.1 x ∈ (ψ.ballImage r)ᶜ) → deRhamCochainMap (m + 1) η σ = 0 := by
    intro σ hσ
    rw [deRhamCochainMap_apply]
    refine integralSimplex_eq_zero_of_forall η σ fun x => eq_zero_of_not_mem_formTSupport ?_
    intro hx
    obtain ⟨y, hy, hyx⟩ := hsupp hx
    exact hσ x ⟨y, Metric.ball_subset_closedBall hy, hyx⟩
  have hδ : smoothCoboundary (m + 1) (deRhamCochainMap (m + 1) η) = 0 := by
    rw [← deRhamCochainMap_exteriorDerivative, exteriorDerivative_eq_zero_of_top o, map_zero]
  have h := kroneckerChain_eq_of_locRelClass_eq hfA hδ hz
  exact h.trans (by rw [kroneckerChain_single, one_mul, deRhamCochainMap_apply])

variable [Nontrivial E] [T2Space M] [CompactSpace M]

private theorem period_of_orientedChartCover
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    (hparam : ∀ p : M, ∃ ψ : OrientedBallParam m o, ψ.toFun 0 = p)
    (hchart : ChartIntegralFormula g o)
    {μ : smoothSingularHomology I M (m + 1)} (hμ : IsSmoothFundamentalClass o μ)
    (η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker) :
    kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
      integralTopForm g o (η : DifferentialForm I M (m + 1)) := by
  classical
  obtain ⟨z, hz, hloc⟩ := hμ
  choose ψ hψ using hparam
  let r := bumpRadius m
  have hr0 : 0 < r := bumpRadius_pos m
  have hr : r < 1 / ((m : ℝ) + 1) := bumpRadius_lt m
  have hr1 : r ≤ 1 := hr.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  let U : M → Set M := fun p => (ψ p).toFun '' Metric.ball 0 r
  have hUo (p : M) : IsOpen (U p) :=
    (ψ p).isOpen_image _ (fun y hy => (ψ p).closedBall_subset
      (Metric.closedBall_subset_closedBall hr1 (Metric.ball_subset_closedBall hy))) Metric.isOpen_ball
  have hcov : ⋃ p, U p = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self hr0, hψ p⟩
  let L : DifferentialForm I M (m + 1) →ₗ[ℝ] ℝ :=
    (kroneckerChain I M (m + 1)).flip z ∘ₗ deRhamCochainMap (m + 1)
  have hlocal (p : M) (α : DifferentialForm I M (m + 1))
      (hα : α ∈ formsSupportedIn I M (m + 1) (U p)) :
      L α = integralTopFormLinear g o α := by
    exact (kroneckerChain_eq_integralSimplex_of_locRelClass_eq z (ψ p) hr
      (hloc (ψ p) r hr0 hr) α hα).trans (hchart (ψ p) r hr0 hr α hα).symm
  have hle : (⨆ p, formsSupportedIn I M (m + 1) (U p)) ≤
      LinearMap.ker (L - integralTopFormLinear g o) := by
    apply iSup_le
    intro p α hα
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hlocal p α hα))
  rw [iSup_formsSupportedIn_eq_top U hUo hcov] at hle
  have hL : L = integralTopFormLinear g o := by
    ext α
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle (Submodule.mem_top : α ∈ ⊤)))
  rw [← hz, deRhamHom_mk (m + 1) (η : DifferentialForm I M (m + 1))
    (LinearMap.mem_ker.mp η.2), kroneckerPairing_apply]
  exact LinearMap.congr_fun hL (η : DifferentialForm I M (m + 1))

/-- A smooth fundamental class integrates every closed top-degree form. This holds on
arbitrary compact manifolds, including disconnected and empty ones. -/
theorem IsSmoothFundamentalClass.kroneckerPairing_deRhamHom_eq_integral
    {μ : smoothSingularHomology I M (m + 1)} (hμ : IsSmoothFundamentalClass o μ)
    (g : SmoothRiemannianMetric I M)
    (η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker) :
    kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
      integralTopForm g o (η : DifferentialForm I M (m + 1)) :=
  period_of_orientedChartCover g o (exists_orientedBallParam o)
    (fun ψ _ _ hr α hα => ψ.integralTopForm_eq_integralSimplex g hr.le α hα) hμ η

/-- The local orientation condition is equivalent to having integration as all top-degree
periods, with no connectedness or cohomology finiteness hypothesis. -/
theorem isSmoothFundamentalClass_iff_periods (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) (μ : smoothSingularHomology I M (m + 1)) :
    IsSmoothFundamentalClass o μ ↔
      ∀ η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker,
        kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
          integralTopForm g o (η : DifferentialForm I M (m + 1)) := by
  constructor
  · intro hμ
    exact hμ.kroneckerPairing_deRhamHom_eq_integral g
  · intro hμ
    exact isSmoothFundamentalClass_of_kroneckerPairing_eq_integral g o hμ
      (fun ψ _ _ hr α hα => ψ.integralTopForm_eq_integralSimplex g hr.le α hα)
      (localHomologyOneDim o)

end Local

section Uniqueness

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {m : ℕ}

/-- The local orientation condition determines at most one smooth singular homology class. -/
theorem IsSmoothFundamentalClass.eq (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) {μ ν : smoothSingularHomology I M (m + 1)}
    (hμ : IsSmoothFundamentalClass o μ) (hν : IsSmoothFundamentalClass o ν) : μ = ν := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  apply smoothSingularHomology_ext_of_deRham
  intro η
  exact (hμ.kroneckerPairing_deRhamHom_eq_integral g η).trans
    (hν.kroneckerPairing_deRhamHom_eq_integral g η).symm

/-- The locally characterized smooth fundamental class is exactly the analytic class defined
by integration, on every compact oriented manifold of positive dimension. -/
theorem isSmoothFundamentalClass_iff_eq_deRhamTopFundamentalClass
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    (μ : smoothSingularHomology I M (m + 1)) :
    IsSmoothFundamentalClass o μ ↔ μ = deRhamTopFundamentalClass g o := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  rw [isSmoothFundamentalClass_iff_periods g o μ]
  exact (eq_deRhamTopFundamentalClass_iff g o μ).symm

/-- Every compact oriented boundaryless manifold of positive dimension has a unique smooth
fundamental class in the local orientation sense. -/
theorem existsUnique_isSmoothFundamentalClass (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) : ∃! μ, IsSmoothFundamentalClass o μ := by
  refine ⟨deRhamTopFundamentalClass g o,
    (isSmoothFundamentalClass_iff_eq_deRhamTopFundamentalClass g o _).mpr rfl, ?_⟩
  intro μ hμ
  exact (isSmoothFundamentalClass_iff_eq_deRhamTopFundamentalClass g o μ).mp hμ

end Uniqueness

section FourManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

/-- On a compact oriented four-manifold, the local smooth and analytic fundamental-class
predicates are equivalent. -/
theorem isSmoothFundamentalClass_iff_isDeRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) :
    IsSmoothFundamentalClass o μ ↔ IsDeRhamFundamentalClass g o μ :=
  isSmoothFundamentalClass_iff_periods (m := 3) g o μ

end FourManifold

end IndexTheory.DeRham
