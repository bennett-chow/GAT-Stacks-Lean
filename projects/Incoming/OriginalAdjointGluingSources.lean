/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointGluing
import OriginalEveryChartSliceSources

/-! # Intrinsic adjoint equation of the prescribed completed density on the original family -/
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

/-- Intrinsic proper-slab solution representing the original completed
row at every time, with the specified physical range and mass. -/
def nativeCompletedIntrinsicContract {D : RealTimeInterval}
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
      ∃ f : ℝ → M → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
          (Ioo 0 (c - a) ×ˢ univ) ∧
        ∀ r ∈ Ioo 0 (c - a), ContMDiff II 𝓘(ℝ) ∞ (f r) ∧ f r =ᵐ[μ (c - r)] k (c - r) z ∧
          (∀ w : M → ℝ, Continuous w → w =ᵐ[μ (c - r)] k (c - r) z → w = f r) ∧
          (∫ x, f r x ∂μ (c - r)) = 1 ∧
          ∀ x, (0 ≤ f r x ∧ f r x ≤ K₀ / (T - (c - r)) ^ m) ∧
            HasDerivAt (fun s => f s x)
              (laplacian (LeviCivita (g (c - r))) (g (c - r)) (f r) x -
                metricScalarAt (g (c - r)) x * f r x) r

open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

/-- The unique intrinsic smooth lift of the prescribed row on the proper
slab satisfies the physical adjoint equation and retains mass one. -/
theorem native_completed_intrinsic {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeCompletedIntrinsicContract S G := by
  intro hS α a c T K K₀ m ha hα hc hg g μ hk h₀ hm hK hμ P J k hrow ht z hν
  have hsub (r : ℝ) (h : r ∈ Ioo 0 (c - a)) : c - r ∈ Ico a T :=
    ⟨le_sub_comm.mpr h.2.le, (sub_le_self c h.1.le).trans_lt hc⟩
  have hr : Ioo 0 (c - a) ⊆ (reversedInterval D c).regular :=
    fun r h => hg.1 ⟨hα.trans_le (hsub r h).1, (hsub r h).2⟩
  have hglue := native_adjoint_gluing _ _ (reversed_metric_smooth S hS c) (c - a) hr
    (fun r => k (c - r) z) (fun r => K₀ / (T - (c - r)) ^ m)
  have hch := native_completed_every_slice S G hS α a c T K K₀ m ha hα hc hg
    hk h₀ hm hK hμ P J k hrow ht z hν
  have hin (β : M) (V : Set Eucl) (hVc : IsCompact (closure V))
      (hVs : closure V ⊆ Chart.chartTargetEuclid (I := II) β) :=
    exists_open_between_and_isCompact_closure hVc (chartTargetEuclid_isOpen (I := II) β) hVs
  obtain ⟨f, hf, he⟩ := hglue (by
    intro β V hV hVc hVs l u hl hlu hu
    obtain ⟨O, ho, hVO, hs, hco⟩ := hin β V hVc hVs
    exact hch β O ho hco hs l u hl hlu hu V hV hVO)
  refine ⟨f, hf, ?_⟩
  intro r h
  obtain ⟨hs, hrk, huniq, hpde⟩ := he r h
  exact ⟨hs, hrk, huniq, (integral_congr_ae hrk).trans (((hrow _ (hsub r h)).1 z).2.1),
    hpde⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_intrinsic))

end DifferentialGeometry.PDE.RicciFlow
end
