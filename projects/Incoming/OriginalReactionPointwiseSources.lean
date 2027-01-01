/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReactionPointwise
import OriginalReactionRegularitySources

/-! # Pointwise equation of the prescribed completed density on the original family -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- In reversed time the smooth representative solves the adjoint equation
in the original chart, with its scalar curvature reaction. -/
def nativeCompletedChartPDEContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) : Prop :=
  IsSolutionOn S → ∀ (α a c T K K₀ m : ℝ), a < c →
    α < a → c < T → nativeVarianceGeometry S α T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → 0 < K₀ → 0 ≤ m → (∀ t ∈ Ico a T, ∀ x, -K ≤ metricScalarAt (g t) x) →
    IsFiniteMeasure (μ a) →
    ∀ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (J : ℝ → G → (M →ᵇ ℝ) → ℝ)
      (k : ∀ t, X → Lp ℝ 2 (μ t)),
      (∀ s ∈ Ico a T, nativeHeatRowFamily (μ s) (Subtype.val : G → X)
        (K₀ / (T - s) ^ m) (T - s) (J s) (k s)) →
      (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
      ∀ z : X, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P →
      ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := II) β →
        ∀ l u : ℝ, 0 < l → l < u → u < c - a →
        ∀ V : Set Eucl, IsOpen V → closure V ⊆ O →
        let κ := scalarHeatChartInverse (I := II) β
        let F := fun r y => k (c - r) z (κ y)
        let ρ := fun p : ℝ × Eucl => densityOnEuclid (g (c - p.1)) β p.2
        let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g (c - p.1)) β i j p.2
        let R := fun p : ℝ × Eucl => metricScalarAt (g (c - p.1)) (κ p.2)
        ∃ v : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ v (Ioo l u ×ˢ V) ∧
          (∀ᵐ r ∂volume.restrict (Icc l u), (fun y => v (r, y)) =ᵐ[volume.restrict V] F r) ∧
          ∀ p ∈ Ioo l u ×ˢ V, nativeChartHeatResidual ρ A v p = ρ p * (-R p * v p)

open private reversedInterval reversed_metric_smooth reversed_chart_density_derivative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

open private native_chart_coefficients product_weak_derivative_restrict
  product_weak_derivative_congr smallerLp smallerLp_coeFn normalized_chart_equation_restrict
  inner_product_measure from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-- The reversed chart representative satisfies the pointwise equation
with minus the physical scalar curvature as its reaction coefficient. -/
theorem native_completed_chart_pde {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedChartPDEContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs
    l u hl hlu hu' V hV hVO κ F ρ A R
  obtain ⟨U, H₀, W, hu, hd, hsr, hw, _, v, hv, he, _⟩ :=
    native_completed_smooth_lift S G hS α a c T K K₀ m ha hα hc hg hk h₀ hm hK hμ P J k hrow ht z
      hν β O ho hco hs l u hl hlu hu' V hV hVO
  have hrev := reversed_metric_smooth S hS c
  have hr : Icc 0 (c - a) ⊆ (reversedInterval D c).regular := by
    intro r h
    exact hg.1 ⟨hα.trans_le (le_sub_comm.mpr h.2), (sub_le_self c h.1).trans_lt hc⟩
  let Ω := Ioo 0 (c - a) ×ˢ O
  have hop : IsOpen Ω := isOpen_Ioo.prod ho
  obtain ⟨_, hρ, hA, hne⟩ := native_chart_coefficients hrev β
  have hsub := Set.prod_mono (Ioo_subset_Icc_self.trans hr) (subset_closure.trans hs)
  have hrho : ContDiffOn ℝ ∞ ρ Ω := hρ.mono hsub
  have hvel : ContDiffOn ℝ ∞ (fun p => fderiv ℝ ρ p (1, 0)) Ω :=
    (hrho.fderiv_of_isOpen hop (by simp)).clm_apply contDiffOn_const
  have hR : ContDiffOn ℝ ∞ R Ω := by
    have hn : ∀ p ∈ Ω, ρ p ≠ 0 := fun p hp => hne p (hsub hp)
    refine (hvel.div hrho hn).congr ?_
    intro p hp
    have hh := (hrho.differentiableOn (by simp) p hp).differentiableAt (hop.mem_nhds hp)
    have h := hh.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have he : fderiv ℝ ρ p (1, 0) = R p * ρ p :=
      h.unique (reversed_chart_density_derivative S hS c p.1 (hsub hp).1 β (hsub hp).2)
    exact (eq_div_iff (hn p hp)).mpr he.symm
  have htime := Icc_subset_Icc hl.le hu'.le
  have hx := subset_closure.trans hVO
  refine ⟨v, hv, ?_, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod he,
      ae_restrict_of_ae_restrict_of_subset htime hu] with r hr₁ hr₂
    exact (EventuallyEq.symm hr₁).trans (ae_restrict_of_ae_restrict_of_subset hx hr₂)
  let σ := (timeMeasure (c - a)).prod (volume.restrict O)
  let σ₀ := (volume.restrict (Icc l u)).prod (volume.restrict V)
  let Λ := Ioo l u ×ˢ V
  have hle : σ₀ ≤ σ := Measure.prod_mono
    (Measure.restrict_mono htime le_rfl) (Measure.restrict_mono hx le_rfl)
  have hm₀ : σ₀ = (volume.prod (volume : Measure Eucl)).restrict Λ := by
    unfold σ₀ Λ
    rw [← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]
  have hres : σ₀ = σ.restrict (Icc l u ×ˢ V) := inner_product_measure htime hx
  have hΛ : Λ ⊆ Ω := Set.prod_mono (Ioo_subset_Ioo hl.le hu'.le) hx
  have hK₀ : Λ ⊆ Icc l u ×ˢ V := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have htest := normalized_chart_equation_restrict hle hres hΛ hK₀ ρ A U H₀ W hw
  refine native_reaction_pointwise Λ (isOpen_Ioo.prod hV) σ₀ hm₀ ρ A (fun p => -R p)
    (hrho.mono hΛ) (fun i j => (hA i j).mono (hΛ.trans hsub)) (hR.neg.mono hΛ)
    (smallerLp hle U) (smallerLp hle H₀) (fun i => smallerLp hle (W i)) ?_ ?_ htest v hv
    ((smallerLp_coeFn hle U).trans he)
  · intro i
    have h := product_weak_derivative_restrict hΛ hK₀ (hd i)
    rw [← hres] at h
    exact product_weak_derivative_congr h (smallerLp_coeFn hle U).symm
      (smallerLp_coeFn hle (W i)).symm
  · filter_upwards [smallerLp_coeFn hle H₀, ae_mono hle hsr, smallerLp_coeFn hle U] with p h k' hu'
    exact h.trans (k'.trans (congrArg (-R p * ·) hu'.symm))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_chart_pde))

end DifferentialGeometry.PDE.RicciFlow
end
