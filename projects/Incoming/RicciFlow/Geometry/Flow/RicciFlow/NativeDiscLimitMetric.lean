/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartLimit

/-! # A smooth metric from limits in the actual charts -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- Assemble the terminal metric from the full chart limits
using their common values on all tangent pairs. -/
def nativeDiscLimitMetricContract (g : ℝ → SmoothRiemannianMetric II M) : Prop :=
  ∀ (T : ℝ) (H : M → E → E →L[ℝ] E →L[ℝ] ℝ),
    (∀ x : M, let q := chartAt E x
      nativePositiveChart q.target (H x) ∧
      TendstoLocallyUniformlyOn (fun t => pullbackMetricCoefficients (g t) q.symm)
        (H x) (𝓝[<] T) q.target) →
    ∃ h : SmoothRiemannianMetric II M,
      (∀ (x : M) (v w : TangentSpace II x),
        Tendsto (fun t => (g t).inner x v w) (𝓝[<] T) (𝓝 (h.inner x v w))) ∧
      (∀ x : M, let q := chartAt E x
        EqOn (pullbackMetricCoefficients h q.symm) (H x) q.target) ∧
      ∀ h' : SmoothRiemannianMetric II M,
        (∀ (x : M) (v w : TangentSpace II x),
          Tendsto (fun t => (g t).inner x v w) (𝓝[<] T) (𝓝 (h'.inner x v w))) →
        ∀ (x : M) (v w : TangentSpace II x), h.inner x v w = h'.inner x v w

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private theorem terminal_frame (g : SmoothRiemannianMetric II M) (p x : M)
    (hx : x ∈ (chartAt E p).source) (a b : E) :
    let e := (trivializationAt E (TangentSpace II) p).symmL ℝ x
    g.inner x (e a) (e b) =
      pullbackMetricCoefficients g (chartAt E p).symm (chartAt E p x) a b := by
  intro e
  let c := chartAt E p
  have he : (e : E →L[ℝ] E) = mfderiv II II c.symm (c x) := by
    have h := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := II) hx
    rw [show Set.range II = univ by simp, mfderivWithin_univ] at h
    exact h
  change (g.inner x : E →L[ℝ] E →L[ℝ] ℝ) (e a) (e b) =
    (g.inner (c.symm (c x)) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv II II c.symm (c x) a) (mfderiv II II c.symm (c x) b)
  rw [← he, c.left_inv hx]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
private theorem terminal_center (g : SmoothRiemannianMetric II M) (x : M)
    (v w : TangentSpace II x) :
    g.inner x v w = pullbackMetricCoefficients g (chartAt E x).symm (chartAt E x x) v w := by
  have h := terminal_frame g x x (mem_chart_source E x) v w
  have he := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := II) (mem_chart_source E x)
  rw [mfderivWithin_range_extChartAt_symm] at he
  rw [he] at h
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
/-- At each point first take the limit in its centered chart.
Compute its coefficients in every frame by uniqueness of the
scalar limits. These coefficients supply the smooth metric. -/
theorem native_disc_limit_metric (g : ℝ → SmoothRiemannianMetric II M) :
    nativeDiscLimitMetricContract g := by
  intro T H hl
  let m : ∀ x : M, TangentSpace II x →L[ℝ] TangentSpace II x →L[ℝ] ℝ :=
    fun x => H x (chartAt E x x)
  have hm (x : M) (v w : TangentSpace II x) :
      Tendsto (fun t => (g t).inner x v w) (𝓝[<] T) (𝓝 (m x v w)) := by
    have hx := (chartAt E x).map_source (mem_chart_source E x)
    refine ((((hl x).2.tendsto_at hx).eval_const v).eval_const w).congr' ?_
    exact Eventually.of_forall fun t => (terminal_center (g t) x v w).symm
  have hsym (x : M) (v w : TangentSpace II x) : m x v w = m x w v :=
    (hl x).1.1.2.2.1 _ ((chartAt E x).map_source (mem_chart_source E x)) v w
  have hpos (x : M) (v : TangentSpace II x) (hv : v ≠ 0) : 0 < m x v v :=
    ((hl x).1.2 _ ((chartAt E x).map_source (mem_chart_source E x))).2 v hv
  have hcoeff (p : M) (a b : E) :
      ContMDiffOn II 𝓘(ℝ) ∞ (fun x =>
        let e := (trivializationAt E (TangentSpace II) p).symmL ℝ x
        m x (e a) (e b)) (chartAt E p).source := by
    let c := chartAt E p
    have hc : ContDiffOn ℝ ∞ (fun z => H p z a b) c.target :=
      fun z hz => ((hl p).1.1.2.1 z hz a b).contDiffWithinAt
    have hp := IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) p
    refine (hc.contMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas hp)
      (fun x hx => c.map_source hx)).congr ?_
    intro x hx
    let e := (trivializationAt E (TangentSpace II) p).symmL ℝ x
    apply tendsto_nhds_unique_of_eventuallyEq (hm x (e a) (e b))
      ((((hl p).2.tendsto_at (c.map_source hx)).eval_const a).eval_const b)
    exact Eventually.of_forall fun t => terminal_frame (g t) p x hx a b
  obtain ⟨h, hh⟩ := smoothMetric_of_localCoeff (I := II) m hsym hpos
    (fun p i j => hcoeff p (Module.finBasis ℝ E i) (Module.finBasis ℝ E j))
  have ht (x : M) (v w : TangentSpace II x) :
      Tendsto (fun t => (g t).inner x v w) (𝓝[<] T) (𝓝 (h.inner x v w)) := by
    rw [hh]
    exact hm x v w
  refine ⟨h, ht, ?_, fun h' hh' x v w => tendsto_nhds_unique (ht x v w) (hh' x v w)⟩
  intro p q z hz
  ext a b
  exact tendsto_nhds_unique
    (ht (q.symm z) (mfderiv II II q.symm z a) (mfderiv II II q.symm z b))
    ((((hl p).2.tendsto_at hz).eval_const a).eval_const b)

end DifferentialGeometry.PDE.RicciFlow
end
