/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEveryChartSlice
import OriginalReactionPointwiseSources

/-! # Every interior time of the prescribed completed density on the original family -/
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

/-- Recover the prescribed physical row at every interior time and the
original upper and lower bounds throughout the open cylinder. -/
def nativeCompletedEverySliceContract {D : RealTimeInterval}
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
          (∀ r ∈ Ioo l u, ((fun y => v (r, y)) =ᵐ[volume.restrict V] F r) ∧
            ∀ y ∈ V, 0 ≤ v (r, y) ∧ v (r, y) ≤ K₀ / (T - (c - r)) ^ m) ∧
          ∀ p ∈ Ioo l u ×ˢ V, nativeChartHeatResidual ρ A v p = ρ p * (-R p * v p)

open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

/-- Physical tests yield weak continuity at the prescribed pole. Thus
the smooth solution represents its density at every interior clock. -/
theorem native_completed_every_slice {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedEverySliceContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs
    l u hl hlu hu V hV hVO κ F ρ A R
  obtain ⟨v, hv, he, hpde⟩ := native_completed_chart_pde S G hS α a c T K K₀ m ha hα hc hg
    hk h₀ hm hK hμ P J k hrow ht z hν β O ho hco hs l u hl hlu hu V hV hVO
  let ν := fun t => nativeRowMeasure (μ t) (k t z)
  have hsub (r : ℝ) (h : r ∈ Ioo l u) : c - r ∈ Ico a T :=
    ⟨le_sub_comm.mpr (h.2.trans hu).le, (sub_le_self c (hl.trans h.1).le).trans_lt hc⟩
  have hr : Ioo l u ⊆ (reversedInterval D c).regular :=
    fun r h => hg.1 ⟨hα.trans_le (hsub r h).1, (hsub r h).2⟩
  have hVc := hco.of_isClosed_subset isClosed_closure (hVO.trans subset_closure)
  have hVs := hVO.trans (subset_closure.trans hs)
  refine ⟨v, hv, ?_, hpde⟩
  refine native_every_chart_slice _ _ (reversed_metric_smooth S hS c) l u hr
    (fun r => k (c - r) z) (fun r => K₀ / (T - (c - r)) ^ m)
    (fun r h => ((hrow _ (hsub r h)).1 z).1) ?_ β V hV hVc hVs v hv.continuousOn he
  intro f hf hfc
  let ψ : C^∞⟮II, M; ℝ⟯ := ⟨f, hf⟩
  have hy : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => ψ p.2)
      (D.regular ×ˢ (univ : Set M)) := (ψ.contMDiff.comp contMDiff_snd).contMDiffOn
  have hcont := (native_weak_conjugate S hS a T ν P hν ht (fun _ => ψ)
    (tsupport f) hy hfc (fun _ => Subset.rfl)).2
  have hmap : MapsTo (fun r => c - r) (Ioo l u) (Ico a T) := fun r h => hsub r h
  refine (hcont.comp (continuous_const.sub continuous_id).continuousOn hmap).congr ?_
  intro r h
  change (∫ x, k (c - r) z x * f x ∂μ (c - r)) = ∫ x, f x ∂nativeRowMeasure _ (k (c - r) z)
  rw [nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [((hrow _ (hsub r h)).1 z).1] with x hx
  rw [ENNReal.toReal_ofReal hx.1, smul_eq_mul]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_every_slice))

end DifferentialGeometry.PDE.RicciFlow
end
