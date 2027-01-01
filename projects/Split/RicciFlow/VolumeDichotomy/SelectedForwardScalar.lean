/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedScalarLimit
import RicciFlow.VolumeDichotomy.RegularForwardScalarZeros

/-! # Actual scalar worldline control on the selected strict-past limit -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


/-- Every strict-past slice of this very limit is nonempty, from its native pole measures. -/
theorem strictPast_nonempty (t : Iio h) : Nonempty (Z.limit.strictPast.Slice t) := by
  exact Z.limit.limit.nonempty_slice
    ⟨(t : ℝ),Z.limit.allTimes.ge (show (t : ℝ) ≤ h from t.2.le)⟩

/-- Actual all-chart scalar estimates produce the full forward-box control
consumed by ordinary-flow recovery, conditional on four-regularity of every point. -/
theorem forward_scalar_control
    (hIn : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : Z.limit.strictPast.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hreg : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t,y⟩ 4)
    {C : ℝ} (hchart : ∀ (φ : Z.limit.strictPast.RegularChart) (s : ℝ),
      s ∈ φ.openTimes → ∀ x : φ.Carrier,
      |deriv (fun r => metricScalarAt (φ.metric r) x) s| ≤
        C * metricScalarAt (φ.metric s) x ^ 2) :
    ForwardFlowBoxScalarControl Z.limit.strictPast ordConnected_Iio hIn hc 4 C :=
  forwardFlowBoxScalarControl_of_regular_intrinsic_limit Z.limit.strictPast hIn hc
    Z.intrinsic Z.strictPast_nonempty hreg Z.cone hchart

/-- Quantitative scalar control and zero persistence on the selected limit's
actual canonical full forward map, with no replacement spacetime or ordinary model. -/
theorem forward_scalar_variation_and_zero_iff
    (hIn : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : Z.limit.strictPast.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hreg : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t,y⟩ 4)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ (φ : Z.limit.strictPast.RegularChart) (s : ℝ),
      s ∈ φ.openTimes → ∀ x : φ.Carrier,
      |deriv (fun r => metricScalarAt (φ.metric r) x) s| ≤
        C * metricScalarAt (φ.metric s) x ^ 2)
    {a b : ℝ} (ha : a < h) (hb : b < h) (hab : a ≤ b)
    (x : SliceManifold Z.limit.strictPast a 4) :
    let hbr := fun y
      (_ : y ∈ (⊤ : TopologicalSpace.Opens (SliceManifold Z.limit.strictPast a 4))) =>
      forward_survival_of_regular_intrinsic_limit Z.limit.strictPast hc Z.intrinsic
        Z.strictPast_nonempty hreg Z.cone ha hb hab y
    let Φ := SliceManifold.flowBoxMap ordConnected_Iio hIn hc ⊤ b hbr
    let Sa := metricScalarAt (SliceManifold.metric Z.limit.strictPast a 4) x
    let Sb := metricScalarAt (SliceManifold.metric Z.limit.strictPast b 4) (Φ ⟨x,by trivial⟩)
    |Sb-Sa| ≤ C*(b-a)*Sa*Sb ∧ (Sa = 0 ↔ Sb = 0) :=
  forward_scalar_variation_and_zero_iff_of_regular_intrinsic_limit Z.limit.strictPast hIn hc
    Z.intrinsic Z.strictPast_nonempty hreg Z.cone hC hchart ha hb hab x

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
