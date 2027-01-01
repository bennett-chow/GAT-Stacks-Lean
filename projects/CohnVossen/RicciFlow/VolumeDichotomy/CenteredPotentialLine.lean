/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredChartMinimizingFrames
import RicciFlow.VolumeDichotomy.CommonNormalLocalFactor
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Curvature.Product

/-! # A common potential direction on the centered two-sided chart -/

noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Scalar
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

/-- In the actual local product the ambient scalar is the three-factor scalar. -/
theorem scalar_eq_of_flat_line_chart (g : SmoothRiemannianMetric I N)
    (G : SmoothRiemannianMetric J M) (O : TopologicalSpace.Opens ℝ) (φ : N × O → M)
    (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (q : N × O) : metricScalarAt G (φ q) = metricScalarAt g q.1 := by
  rw [← metricScalarAt_localPull G φ hφ q, hprod, metricScalarAt_productMetric,
    metricScalarAt_eq_zero_of_finrank_le_one _ (by simp : Module.finrank ℝ ℝ ≤ 1), add_zero]

end Scalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace CenteredSmoothFlowChart
variable (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M}
  {hx : ∀ n, 0 < metricScalarAt g (x n)} {a b r R : ℝ} {hab : a ≤ b}
  (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hx n)) x a b hab r R)

/-- The actual rescaled metric pulled back to the fixed chart. -/
abbrev rowMetric (n : ℕ) (s : ℝ) := localPullMetric
  (localSignScaledMetric hn _ (hx (c.seq n)) s) (c.chartMap n) (c.localDiffeo n)

/-- The centered caloric potential on the same map at the same scale. -/
abbrev rowPotential (n : ℕ) (s : ℝ) := localPullPotential
  (localSignCenteredPotential hn (metricScalarAt g (x (c.seq n))) (f (x (c.seq n))) s)
  (c.chartMap n) (c.localDiffeo n)

end CenteredSmoothFlowChart

/-- Data extracted from the centered potentials before choosing any horizontal
frame. The limiting vector is a single smooth germ on an open spacetime
cylinder. Its normalization and metric dual determine a fixed line factor. -/
structure CenteredPotentialLine
    (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M}
    {hx : ∀ n, 0 < metricScalarAt g (x n)} {h r R : ℝ} {hI : -h ≤ h}
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hx n)) x (-h) h hI r R) where
  seq : ℕ → ℕ
  strict : StrictMono seq
  a : ℝ
  a_pos : 0 < a
  le_chart : a ≤ h
  U : Set c.domain.M
  open_U : IsOpen U
  center : c.domain.basepoint ∈ U
  V : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := c.domain.M)⟯
  unit : ∀ y ∈ U, (c.flow.family.metric 0).inner y (V y) (V y) = 1
  parallel : ∀ s ∈ Ioo (-a) a, ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y,
    (LeviCivita (c.flow.family.metric s)) V y v = 0
  dual : ∀ s ∈ Ioo (-a) a, ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y,
    (c.flow.family.metric s).inner y (V y) v = (c.flow.family.metric 0).inner y (V y) v
  bounded : ∀ s ∈ Ioo (-a) a, ∀ y ∈ U,
    ∃ C : ℝ, ∀ᶠ n in atTop, |c.rowPotential hn (seq n) s y| ≤ C
  normal : ∀ s ∈ Ioo (-a) a, ∀ y ∈ U, Tendsto
    (fun n => potentialUnitNormal (c.rowMetric hn (seq n) s) (c.rowPotential hn (seq n) s) y)
    atTop (𝓝 (V y))

namespace CenteredPotentialLine
variable {hn : normalizedGradientRicciSoliton g f} {x : ℕ → M}
  {hx : ∀ n, 0 < metricScalarAt g (x n)} {h r R : ℝ} {hI : -h ≤ h}
  {c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hx n)) x (-h) h hI r R}

theorem eventually_unit (L : CenteredPotentialLine hn c) {s : ℝ} (hs : s ∈ Ioo (-L.a) L.a)
    {y : c.domain.M} (hy : y ∈ L.U) :
    let G := fun n => c.rowMetric hn (L.seq n) s
    let U := fun n => c.rowPotential hn (L.seq n) s
    ∀ᶠ n in atTop, (G n).inner y (potentialUnitNormal (G n) (U n) y)
      (potentialUnitNormal (G n) (U n) y) = 1 := by
  intro G U
  have hne : L.V y ≠ 0 := by
    intro hv
    simpa only [hv, map_zero, zero_apply, zero_ne_one] using L.unit y hy
  filter_upwards [(L.normal s hs y hy).eventually_ne hne] with n hn'
  apply potentialUnitNormal_unit
  by_contra! hz
  apply hn'
  change potentialUnitNormal (G n) (U n) y = 0
  rw [potentialUnitNormal, Real.sqrt_eq_zero_of_nonpos hz, inv_zero, zero_smul]

end CenteredPotentialLine
end RicciFlow.VolumeDichotomy
