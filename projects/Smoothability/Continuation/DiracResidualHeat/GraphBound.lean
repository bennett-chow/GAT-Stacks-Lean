import Continuation.DiracResidualL2.GraphForcing
import Continuation.DiracResidualRegularity.Regularity
import Continuation.DiracResidualBounds.Locality
import Smoothability.LinearAlgebra.SpinorEnergyComparison

/-! Uniform control of the prescribed original graph forcing from actual iterate energies. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {s : TangentSpinLift I M}

private local instance consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance graphSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

/-- Any original smooth forcing with the literal graph values has the same original L2
bound supplied by the first three actual heat-operator iterates. -/
theorem norm_smoothSpinorL2_graph_forcing_of_iterate_bound
    (ψ Φ : s.SmoothSpinorL2)
    (hgraph : ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection Φ y = s.toSpinorSection ψ y -
        (2 : ℝ) • L (s.toSpinorSection ψ) y + L (L (s.toSpinorSection ψ)) y)
    (A : ℝ)
    (hb : ∀ y, ∀ j ≤ 2,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      let w := ((L^[j]) (s.toSpinorSection ψ)) y
      (s.spinorHermitianFiber y w w).re ≤ A) :
    ‖s.spinorL2Embedding Φ‖ ≤ Real.sqrt (64 * A * (s.metricVolume Set.univ).toReal) := by
  refine (exists_smoothSpinorL2_graph_forcing_of_iterate_bound (s := s)
    (s.toSpinorSection ψ) (s.toSpinorSection ψ).contMDiff A hb).elim ?_
  intro Ψ hΨ
  have he : Φ = Ψ := by
    apply ContMDiffSection.ext
    intro y
    exact (hgraph y).trans (hΨ.1 y).symm
  exact (congrArg (fun σ => ‖s.spinorL2Embedding σ‖) he).trans_le hΨ.2

end Smoothability.SpinSpinCCompatibility
