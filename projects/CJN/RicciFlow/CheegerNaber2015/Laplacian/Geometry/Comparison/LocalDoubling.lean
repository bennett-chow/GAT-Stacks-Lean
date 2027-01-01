/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.BishopGromov
import DifferentialGeometry.Geometry.Comparison.Volume.LocalDoubling

/-! Relative doubling for actual metric balls under a local Ricci lower bound.
Source: Chow, Lectures on Differential Geometry, GSM245, chow-lecture11.tex,
label `Bishop-Gromov relative volume comparison theo`, equation
`eq: r1r2 to be equality Bishop`; CN15 published Claim 1, (3.50)--(3.51).
The local form uses the pinned library's polar-coordinate proof. -/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The relative volume of two concentric balls of ratio at most two is bounded
by the model doubling constant. The Ricci assumption is local to the larger ball. -/
theorem riemannianBallOf_volume_doubling
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a r R : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r ≤ R) (hRr : R ≤ 2 * r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R) (-a / R ^ 2)) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      ENNReal.ofReal (doublingConstant (Module.finrank ℝ E) a) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hd := localDoubling g hEnorm p hn ha (hr.trans_le hrR) hRic
  exact hd.trans (mul_le_mul' le_rfl (measure_mono
    (riemannianBallOf_mono g p (show R / 2 ≤ r by linarith))))
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
