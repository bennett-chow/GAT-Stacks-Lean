/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Local actual gradient bounds control differences on compact Riemannian balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A gradient bound on a buffered ball controls differences on the actual
closed inner ball, with the ambient Riemannian distance. The inner radius may be zero. -/
theorem enorm_sub_le_edist_mul_of_ball_gradient_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 3 * r < ρ)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o ρ))
    {K : ℝ≥0} (hK : ∀ x ∈ riemannianBallOf g o ρ,
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ K)
    {x y : M} (hx : x ∈ riemannianClosedBallOf g o r)
    (hy : y ∈ riemannianClosedBallOf g o r) :
    ‖f y - f x‖ₑ ≤ riemannianEDistOf g x y * (K : ℝ≥0∞) := by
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
  let s : ℝ := (3 * r + ρ) / 6
  have hrs : r < s := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans_lt hrs
  have hsρ : 3 * s < ρ := by dsimp [s]; linarith
  have hx' : riemannianEDist I o x < ENNReal.ofReal s :=
    hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff hs |>.mpr hrs)
  have hy' : riemannianEDist I o y < ENNReal.ofReal s :=
    hy.trans_lt (ENNReal.ofReal_lt_ofReal_iff hs |>.mpr hrs)
  have hpath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      minJoin g hEnorm x y t ∈ riemannianBallOf g o ρ :=
    (minJoin_mem_ball_three_mul g hEnorm o hs hx' hy' ht).trans
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr hsρ)
  have hopen : IsOpen (riemannianBallOf g o ρ) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hvar := enorm_sub_le_lintegral_gradient_minJoin g hEnorm x y
    (fun t ht => hf.contMDiffAt (hopen.mem_nhds (hpath ht)))
  apply hvar.trans
  apply mul_le_mul' le_rfl
  calc
    (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
      (g.inner (minJoin g hEnorm x y t) (gradFun g f (minJoin g hEnorm x y t))
        (gradFun g f (minJoin g hEnorm x y t))))) ≤
        ∫⁻ _t in Icc (0 : ℝ) 1, (K : ℝ≥0∞) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact (ENNReal.ofReal_le_ofReal (hK _ (hpath ht))).trans_eq ENNReal.ofReal_coe_nnreal
    _ = (K : ℝ≥0∞) := by simp
end DifferentialGeometry
