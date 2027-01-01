/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.OffAxis.Orbits
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ClassicalDimension

/-! Off-axis split tangent cones in the setting of Section 5.2. -/

noncomputable section
open Set MeasureTheory Metric Manifold
open scoped NNReal ENNReal ContDiff Manifold MeasureTheory
universe u
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- In an actual noncollapsed Ricci limit modeled on a k-split cone, every off-axis
point admits a (k+1)-symmetric tangent. This is the stratum step in Theorem 5.12. -/
theorem exists_split_tangent_at_offAxis_limit {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hv : 0 < v) (k : ℕ) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (hvol : letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
        (riemannianBallOf (g i) (o i) 1))
    {Z : Type u} [MetricSpace Z] [CompactSpace Z] (p : SplitCone k Z)
    (hlim : letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    ∀ (a : Euc k) (r : Ioi (0 : ℝ)) (z : Z), ∃ (W : Type u) (_ : MetricSpace W)
      (_ : CompactSpace W) (w : SplitCone (k + 1) W),
      IsTangentCone (WithLp.toLp 2 (a, EuclideanCone.ray r z)) w := by
  intro a r z
  apply (notMem_singularStratum_iff_tangent_splitCone k _).mp
  intro hx
  have hh := SplitCone.succ_le_dimH_singularStratum_of_ray_mem hx
  have hd := dimH_singularStratum_limit_le hn hv k M g hg o hRic hvol p hlim
  have hbad := hh.trans hd
  exact (Nat.not_succ_le_self k) (by exact_mod_cast hbad)

end DifferentialGeometry
