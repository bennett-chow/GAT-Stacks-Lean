/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.DistanceDistortion
import RicciFlow.MeasureTheory.Integral.LocalTransportAE
import RicciFlow.Geometry.Measure.LocalFlowVolume
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability

/-! The segment inequality and actual local volume conservation bound
the averaged metric distortion of a compact local gradient flow. All domain
buffers, the local Ricci bound and the actual Hessian mass remain explicit. -/

noncomputable section
namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Manifold Set Filter _root_.MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The average actual metric distortion of a compact local gradient flow
is controlled by elapsed time and the actual Hessian mass. The segment
inequality and local volume conservation supply the geometric averaging;
no metric-distortion or product-approximation assumption is used. -/
theorem lintegral_pair_dist_compactFlow_sub_le_hessian
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r R D L T : ℝ}
    (hq : 0 ≤ q) (hR : 0 < R) (hL : 0 ≤ L) (hT : 0 < T)
    (hforward : L * T ≤ R - r) (hbackward : L * T ≤ D - R)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    (hdiv : ∀ x ∈ riemannianBallOf g o D, divergenceG g X x = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o (3 * R)))
    (hgrad : ∀ x ∈ riemannianBallOf g o (3 * R), X x = gradFun g f x)
    {a b : ℝ} (hab : a ≤ b) (ha : |a| < T) (hb : |b| < T) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    let Φ := fun t z => curveAt (fun w => X w) hc z t
    let μ := riemannianVolumeMeasure I M g
    (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
      ‖dist (Φ b xy.1) (Φ b xy.2) - dist (Φ a xy.1) (Φ a xy.2)‖ₑ ∂μ.prod μ) ≤
      ENNReal.ofReal (b - a) *
        (ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) *
        ENNReal.ofReal (2 * R) *
        (μ (riemannianBallOf g o R) + μ (riemannianBallOf g o R)) *
        ∫⁻ z in riemannianBallOf g o (3 * R),
          ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))) ∂μ) := by
  classical
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun t z => curveAt (fun w => X w) hc z t
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o r
  let B := riemannianBallOf g o R
  let U := riemannianBallOf g o (3 * R)
  let Hf := fun z => ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)))
  let G := U.indicator Hf
  let C := fun xy : M × M => riemannianEDist I xy.1 xy.2 *
    ∫⁻ s in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 s)
  let Ψ := fun t (xy : M × M) => (Φ t xy.1, Φ t xy.2)
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hedist (z w : M) : riemannianEDistOf g z w = riemannianEDist I z w :=
    riemannianEDistOf_eq_riemannianEDist g hEnorm z w
  have hG : Measurable G := by
    have hcont : ContinuousOn Hf U := by
      intro z hz
      exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.comp
        (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf hz)).continuousWithinAt
    exact hcont.measurable_piecewise continuous_const.continuousOn hU.measurableSet
  have hC : AEMeasurable C (μ.prod μ) :=
    aemeasurable_lintegral_minJoin_Icc g hEnorm G hG 0 1
  have htime (t : ℝ) (ht : t ∈ Icc a b) : |t| < T :=
    abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le ht.1, ht.2.trans_lt (abs_lt.mp hb).2⟩
  have hAB (t : ℝ) (ht : t ∈ Icc a b) : MapsTo (Φ t) A B := by
    intro x hx
    exact curveAt_mem_riemannianBallOf g X hc hL hbound hx
      ((mul_le_mul_of_nonneg_left (htime t ht).le hL).trans hforward)
  have hBU : ∀ x ∈ B, ∀ y ∈ B, MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U := by
    intro x hx y hy s hs
    have hx' : riemannianEDist I o x < ENNReal.ofReal R := by rwa [← hedist]
    have hy' : riemannianEDist I o y < ENNReal.ofReal R := by rwa [← hedist]
    have hm := minJoin_mem_ball_three_mul g hEnorm o hR hx' hy' hs
    change riemannianEDistOf g o _ < ENNReal.ofReal (3 * R)
    rwa [hedist]
  have hp (xy : M × M) (hxy : xy ∈ A ×ˢ A) :
      ‖dist (Φ b xy.1) (Φ b xy.2) - dist (Φ a xy.1) (Φ a xy.2)‖ₑ ≤
        ∫⁻ t in Icc a b, C (Ψ t xy) := by
    have hh := enorm_dist_compactFlow_sub_le_hessian_segments g hEnorm X hX hL hbound hU hf
      hgrad xy.1 xy.2 hab (fun t ht => hBU _ (hAB t ht hxy.1) _ (hAB t ht hxy.2))
    apply hh.trans_eq
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    change riemannianEDist I (Φ t xy.1) (Φ t xy.2) *
      (∫⁻ s in Icc (0 : ℝ) 1, Hf (minJoin g hEnorm (Φ t xy.1) (Φ t xy.2) s)) =
      riemannianEDist I (Φ t xy.1) (Φ t xy.2) *
      (∫⁻ s in Icc (0 : ℝ) 1, G (minJoin g hEnorm (Φ t xy.1) (Φ t xy.2) s))
    congr 1
    apply setLIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact (indicator_of_mem (hBU _ (hAB t ht hxy.1) _ (hAB t ht hxy.2) hs) Hf).symm
  have hflow : Measurable (fun tx : ℝ × M => Φ tx.1 tx.2) :=
    (contMDiff_curveAt (fun y => X y) X.contMDiff hc).continuous.measurable
  have hΨ : Measurable (fun tx : ℝ × (M × M) => Ψ tx.1 tx.2) :=
    (hflow.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hflow.comp (measurable_fst.prodMk measurable_snd.snd))
  have hocc := RicciFlow.MeasureTheory.setLIntegral_occupation_le_of_map_restrict_eq_ae
    (μ := μ.prod μ) hΨ
    (A := A ×ˢ A) (B := B ×ˢ B)
    (fun t _ =>
      (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t).toHomeomorph.measurableEmbedding.prodMap
      (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t).toHomeomorph.measurableEmbedding)
    (fun t ht => RicciFlow.MeasureTheory.map_prod_restrict_prod_eq
      (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t).toHomeomorph.measurableEmbedding
      (map_compactFlow_restrict_ball_of_divergence_eq_zero_on_ball
        g X hX o hL hT hbackward hbound hdiv (htime t ht)))
    (fun t ht xy hxy => ⟨hAB t ht hxy.1, hAB t ht hxy.2⟩) hC.restrict
  have hBsub : B ⊆ {z | riemannianEDist I o z < ENNReal.ofReal R} := by
    intro z hz
    change riemannianEDist I o z < ENNReal.ofReal R
    rw [← hedist]
    exact hz
  have hUeq : {z | riemannianEDist I o z < ENNReal.ofReal (3 * R)} = U := by
    ext z
    change riemannianEDist I o z < ENNReal.ofReal (3 * R) ↔
      riemannianEDistOf g o z < ENNReal.ofReal (3 * R)
    rw [hedist]
  have hRic' : ricciBoundedBelowOn g
      {z | riemannianEDist I o z < ENNReal.ofReal (3 * R)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by rwa [hUeq]
  have hseg := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hR
    hB.measurableSet hB.measurableSet hBsub hBsub hRic' G hG
  rw [hUeq] at hseg
  have hGeq : (∫⁻ z in U, G z ∂μ) = ∫⁻ z in U, Hf z ∂μ :=
    setLIntegral_congr_fun hU.measurableSet (fun z hz => indicator_of_mem hz Hf)
  rw [hGeq] at hseg
  exact (setLIntegral_mono' (hA.measurableSet.prod hA.measurableSet) hp).trans
    (hocc.trans (mul_le_mul' le_rfl hseg))
end RicciFlow.Geometry
