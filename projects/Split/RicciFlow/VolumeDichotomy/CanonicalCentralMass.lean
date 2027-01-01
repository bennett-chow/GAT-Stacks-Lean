/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredOuterCutoff
import RicciFlow.VolumeDichotomy.InnerCentralMass
import RicciFlow.VolumeDichotomy.CanonicalInnerKernelLimit

/-! # One positive pole time and actual central ball mass on the original rows -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- One chart bump, one small positive pole time and one radius work on every
late outer row and every late original inner column. The centers are precisely
the original partial-comparison images used by the closed diagonal. No central
mass, cutoff barrier, heat limit or distance-buffer premise is assumed. -/
theorem exists_uniform_central_closedBall_mass
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {x : ℕ → M} {m H r₀ R₀ : ℝ} (hm : 0 < m)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hH : 0 < H) (hHm : H ≤ m)
    (c : CenteredSmoothFlowChart
      (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x (-H) H (by linarith) r₀ R₀)
    (V : ∀ n, ClosedPoleSlabTail W.source
      (2 * scalarSourceDepth n (metricScalarAt g (x (c.seq n))) + 1) 1 zero_le_one) :
    ∃ h : ℝ, ∃ _hh : 0 < h, ∃ hhT : h < H/2, ∃ R : ℝ, 0 < R ∧
      let : CompactSpace N := ⟨W.source.closed⟩
      let q := fun n => metricScalarAt g (x (c.seq n))
      let hq := fun n => hm.trans_le (hfloor (c.seq n))
      let hs : ∀ n, h ≤ q n / 2 := fun n => hhT.le.trans (by
        dsimp only [q]
        linarith [hHm,hfloor (c.seq n)])
      ∀ᶠ n in atTop, ∀ᶠ i in atTop,
        let d := 2 * scalarSourceDepth n (q n) + 1
        let p := W.scalarComparisonMap d (V n) (i-(W.tail d).offset) (x (c.seq n))
        1/2 ≤ (timeKernel (sliceVolume ((V n).scalarRecanonicalMetric i (hq n)))
          ((V n).scalarDiagonalKernel i (hq n) (hs n))
          0 h p).real (riemannianClosedBallOf ((V n).scalarRecanonicalMetric i (hq n) 0) p R) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  obtain ⟨ρ,r,hr,hrρ,hcompact,χ,hsupp,C,L,hC,hL,houter⟩ :=
    CenteredSmoothFlowChart.exists_uniform_central_cutoff hH c
  obtain ⟨h,hh,hhT,hsmall⟩ := exists_small_central_pole_time (half_pos hH)
    (show 0 ≤ C+1 by linarith)
  let R := Real.sqrt (2 * L) * r
  have hR : 0 < R := mul_pos (Real.sqrt_pos.mpr (by positivity)) hr
  refine ⟨h,hh,hhT,R,hR,?_⟩
  dsimp only
  let q := fun n => metricScalarAt g (x (c.seq n))
  let hq := fun n => hm.trans_le (hfloor (c.seq n))
  filter_upwards [houter] with n houter_n
  let qn := q n
  have hqn : 0 < qn := hq n
  have hTq : H/2 ≤ qn/2 := by
    dsimp only [qn,q]
    linarith [hHm,hfloor (c.seq n)]
  have hhq : h ≤ qn/2 := hhT.le.trans hTq
  let d := 2 * scalarSourceDepth n qn + 1
  let cmp := W.scalarKernelComparison n hqn hTq (V n)
  let D := RealTimeInterval.infiniteOpen qn 0 hqn
  have hsol := scalarBlowupMetric_isSolutionOn hn hqn D (fun _ ht => ht)
  have hreg : Icc 0 (H/2) ⊆ D.regular := by
    intro t ht
    change t < qn
    exact ht.2.trans_lt (hTq.trans_lt (half_lt_self hqn))
  have hg := hsol.smoothMetric.metricCLMSection_contMDiffOn hreg
  have hK (j : ℕ) := (V n).scalarDiagonalKernel_spec ((W.tail d).offset+j) hqn hhq
    0 ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],hh.le⟩
    h ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],le_rfl⟩ hh.le
  have hj := InnerKernelComparison.eventually_central_closedBall_mass
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + 1) ≤ 0) hh hhT.le
    (localSignScaledMetric hn qn hqn)
    (fun j => (V n).scalarRecanonicalMetric ((W.tail d).offset+j) hqn)
    (W.scalarComparisonMap d (V n)) cmp hg (c.chartMap n) (c.localDiffeo n) (c.injective n)
    c.domain.metric c.domain.basepoint χ hr hrρ hcompact hsupp hC hL houter_n.1
    (fun y hy v => houter_n.2 0 ⟨le_rfl,(half_pos hH).le⟩ y hy v)
    (fun j => (V n).scalarDiagonalKernel ((W.tail d).offset+j) hqn hhq) hK hsmall
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hj
  filter_upwards [eventually_ge_atTop ((W.tail d).offset+j₀)] with i hi
  have hidx : (W.tail d).offset + (i-(W.tail d).offset) = i := by omega
  have hb := hj₀ (i-(W.tail d).offset) (by omega)
  rw [hidx,c.center_eq n] at hb
  exact hb

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
