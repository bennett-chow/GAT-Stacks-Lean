/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalHeatDensityOnEveryMetricSlice
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarProbabilityKernelAverage
import RicciFlow.VolumeDichotomy.ClosedActualTerminalMassInSolitonCoordinates
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # The earlier density of an actual terminal law at every physical age -/
noncomputable section
open Set Function Filter MeasureTheory Topology DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
  PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A probability at an arbitrary later pole slice has a nonnegative, jointly smooth
backward-age density throughout this metric chart. Its measure identity holds at
each earlier age. The local PDE input is required only away from the persistent
defect, for the actual averaged two-point kernel on the prescribed action. -/
theorem original_smooth_terminal_density_at_all_model_ages (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (bad : Set X) (closed : IsClosed bad) (tubes : HasCubicCoordinateTubeBound o bad)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (hj : IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (f : C^∞⟮𝓡 4, M.M; ℝ⟯) {J : Set ℝ} (op : IsOpen J) (positive : ∀ a ∈ J, 0 < a) :
    let S := P.originalOpenPairs none
    let s (a : J) : S.times :=
      ⟨-a,(P.originalOpenPairs_times full none).ge (neg_lt_zero.mpr (positive a a.2))⟩
    let q (a : J) : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨s a,(s a).2.2,(s a).2.1⟩
    let k (a : J) (y : M.M) := A.phiInv (q a) (j y)
    let g := M.metric
    let rate (v : ℝ → M.M → ℝ) a y := a⁻¹ * (laplacian (LeviCivita g) g (v a) y +
      g.inner y (gradientFun g (v a) y) (gradientFun g f y) - metricScalarAt g y * v a y)
    (∀ a : J, A.phiInv (q a) ⁻¹' (range (SliceManifold.toSlice
      (F := S.flow) (n := 4) (s a).2))ᶜ = bad) →
    ∀ (t : S.times) (m : ProbabilityMeasure (S.flow.Slice t)) (δ : ℝ) (_ : 0 < δ)
      (_ : ∀ a : J, δ ≤ (t : ℝ) - s a) (raw : ℝ → M.M → ℝ)
      (_ : ∀ (a : J) y, raw a y = ∫ p, S.flow.regularPartHeatKernel ⟨t,p⟩ ⟨s a,k a y⟩ ∂m.toMeasure),
    (∀ a ∈ J, ∀ y, j y ∉ bad →
      ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry raw) (a,y) ∧
      HasDerivAt (fun b => raw b y) (rate raw a y) a) →
    ∃ v : ℝ → M.M → ℝ, ∀ a : J,
      EqOn (v a) (raw a) (j ⁻¹' bad)ᶜ ∧
      (∀ y, 0 ≤ v a y ∧ ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry v) ((a : ℝ),y) ∧
        HasDerivAt (fun b => v b y) (rate v a y) a) ∧
      ∀ prior : s a < t, (m.toMeasure.bind (S.flow.kernel (s a) t prior.le)).comap (k a) =
        (riemannianVolumeMeasure (𝓡 4) M.M
          (scaleMetric (a : ℝ) (positive a a.2) g)).withDensity
              (fun y => ENNReal.ofReal (v a y)) := by
  intro S s q k g rate defect t m δ hδ margin raw values regular
  let : BorelSpace M.M := ⟨rfl⟩
  obtain ⟨C,hC,estimate⟩ := P.original_probability_kernel_average_on_every_earlier_point
    dim full terminal conc reg vanish good
  have prior (a : J) : s a < t := by
    change (s a : ℝ) < (t : ℝ)
    exact sub_pos.mp (hδ.trans_le (margin a))
  have rawBounds (a : J) (y : M.M) : 0 ≤ raw a y ∧ raw a y ≤ C / δ^2 := by
    obtain ⟨_,pos,upper,_⟩ := estimate t m ⟨s a,k a y⟩ (prior a)
    constructor
    · rw [values a y]
      exact pos
    · rw [values a y]
      exact upper.trans (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hδ)
        (pow_le_pow_left₀ hδ.le (margin a) 2))
  let scalar : C^∞⟮𝓡 4, M.M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let G := (j ⁻¹' bad)ᶜ
  let v (b : ℝ) := extendFrom G (raw b)
  have rep := metric_model_smooth_representative_of_bounded_heat o bad closed tubes M j hj
    distances op (fun a => a⁻¹) (contDiffOn_id.inv fun a ha => (positive a ha).ne')
    (fun a ha => inv_pos.mpr (positive a ha)) f scalar (-1) raw (C / δ^2) (by
      intro b hb y
      have bounds := rawBounds ⟨b,hb⟩ y
      exact (abs_of_nonneg bounds.1).trans_le bounds.2) (by simpa [scalar,rate,g] using regular)
  refine ⟨v,?_⟩
  intro a
  obtain ⟨agree,same,nonneg,smooth⟩ := rep a a.2
  refine ⟨agree,fun y => ⟨nonneg (fun x _ => (rawBounds a x).1) y,?_⟩,?_⟩
  · simpa [rate,scalar,g,v,G] using (smooth y).2
  · intro before
    let scaled := scaleMetric (a : ℝ) (positive a a.2) g
    let ν := riemannianVolumeMeasure (𝓡 4) M.M scaled
    have ac : ν ≪ riemannianVolumeMeasure (𝓡 4) M.M g := by
      dsimp [ν,scaled]
      rw [volume_scaleMetric]
      exact Measure.smul_absolutelyContinuous
    have physical := solitonModel_physical_slice_cubic_tubes A (q a) (q a).2.2 o
      (range (SliceManifold.toSlice (F := S.flow) (n := 4) (s a).2))ᶜ
      ((defect a).symm ▸ tubes)
    have actual := P.original_terminal_mass_in_scaled_soliton_model dim full terminal conc reg A M
      j hj distances (s a) t before _ physical m
    have density : (m.toMeasure.bind (S.flow.kernel (s a) t before.le)).comap (k a) =
        ν.withDensity (fun y => ENNReal.ofReal (raw a y)) := by
      simpa [S,s,q,k,ν,scaled,g,values] using actual
    exact density.trans (same ν ac).symm

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
