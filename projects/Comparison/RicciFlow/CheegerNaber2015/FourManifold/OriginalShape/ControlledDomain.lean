/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.Intrinsic
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.ChernIntegral

/-! The original measured compact domain used on each good ball of (8.80). -/
noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Integral.Measure
  Tensor0SBundle Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- A compact sublevel in the original manifold. Its marked quotient carries the actual
induced metric, bounded outward shape and absolute Chern boundary integral. -/
def IsChernControlledDomain {M : Type} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] (Q : RoundSphereQuotient V₄ 3)
    (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (U : Set M) (D : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace Q.Q := borel Q.Q
  letI : BorelSpace Q.Q := ⟨rfl⟩
  ∃ (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (u : M → ℝ)
    (r : positiveRadius) (h : SmoothRiemannianMetric (𝓡 3) Q.Q),
    let j (z : Q.Q) := e (r,z)
    r.val ∈ Icc (23 / 16 : ℝ) (25 / 16) ∧
    IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 (1 / 64) e ∧ IsBoundaryRadius Q g p e u ∧
    (∀ z v w, h.inner z v w = g.inner (j z) (mfderiv (𝓡 3) (𝓡 4) j z v)
      (mfderiv (𝓡 3) (𝓡 4) j z w)) ∧
    (∀ y, u y = r.val → ∀ v w : TangentSpace (𝓡 4) y, g.inner y v v = 1 →
      g.inner y w w = 1 → mfderiv (𝓡 4) 𝓘(ℝ) u y w = 0 → |levelSecondForm g u y v w| ≤ 104) ∧
    U = {z | u z ≤ r.val} ∧ closure {z | u z < r.val} = U ∧ IsCompact U ∧
    riemannianBallOf g p 1 ⊆ {z | u z < r.val} ∧ U ⊆ riemannianBallOf g p 2 ∧
    frontier {z | u z < r.val} = range j ∧
    (∫⁻ z, ‖originalChernBoundaryDensity h g u j z‖ₑ ∂borelMetricVolume h) ≤ D

theorem exists_chern_controlled_domain {v : ℝ} (hv : 0 < v) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} V₄ 3)) (D : ℝ≥0∞), D ≠ ⊤ ∧
      ∃ η > (0 : ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V₄ M]
        [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
        [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
        (_hg : RiemannianMetricComplete g) (p : M) (k : ℝ), 0 < k → k ≤ η →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*k) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      annularVolumeDrop g k p 1 < η → ∃ Q ∈ models, ∃ U : Set M,
        riemannianBallOf g p 1 ⊆ U ∧ U ⊆ riemannianBallOf g p 2 ∧
        IsChernControlledDomain Q g p U D := by
  obtain ⟨models,C,D,_,hD,_,η,hη,H⟩ := exists_measured_boundary_of_fixed_window hv
  let A := ENNReal.ofReal ((2*104^3+3*104)/(4*Real.pi^2))
  refine ⟨models,A*D,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD,η,hη,?_⟩
  intro M _ _ _ _ _ _ _ g hg p k hk hkη hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hd
  obtain ⟨Q,hQ,e,u,r,hr,he,hu,hS,hm,hII,hin,hcl,hout,hcomp,hfr⟩ :=
    H k hk hkη M g hg p hRic hvol (by simpa [annularVolumeDrop] using hd)
  obtain ⟨h,hj,hint⟩ := hm.lintegral_originalChernBoundaryDensity hS hu he ⟨hr.1,hr.2.le⟩
  have hi : riemannianBallOf g p 1 ⊆ {z | u z ≤ r.val} := by
    intro y hy
    exact (show u y < r.val from hin hy).le
  exact ⟨Q,hQ,{z | u z ≤ r.val},hi,hout,e,u,r,h,⟨hr.1,hr.2.le⟩,he,hu,hj,hII,
    rfl,hcl,hcomp,hin,hout,hfr,hint⟩

end DifferentialGeometry.FourManifold
