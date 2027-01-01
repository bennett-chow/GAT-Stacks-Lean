/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.AveragedDistanceDistortion
import RicciFlow.Geometry.Flow.PythagoreanDistortion

/-! A time-uniform averaged Pythagorean estimate for the actual local
gradient flow. The mixed flow transports only one endpoint; local volume
preservation and the segment inequality control its occupation cost. -/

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
/-- The integral of the full-time supremum of mixed Pythagorean errors
is controlled by actual Hessian mass and a coordinate-motion majorant.
The estimate uses local volume conservation on the moving endpoint. -/
theorem lintegral_pair_iSup_pythagorean_defect_le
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
    {a b : ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (ha : |a| < T) (hb : |b| < T)
    {J : M → ℝ≥0∞} (hJ : Measurable J)
    (hJcoord :
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      ∀ x ∈ riemannianBallOf g o r, ∀ t ∈ Icc a b,
        ‖f (curveAt (fun y => X y) hc x t) - f x - t‖ₑ ≤ J x) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    let Φ := fun t z => curveAt (fun w => X w) hc z t
    let μ := riemannianVolumeMeasure I M g
    (∫⁻ xy in (riemannianBallOf g o r) ×ˢ (riemannianBallOf g o r),
      ⨆ t : Icc a b,
        ‖dist (Φ t.val xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
          t.val * (f xy.1 - f xy.2) - t.val ^ 2 / 2‖ₑ ∂μ.prod μ) ≤
      ENNReal.ofReal (b - a) *
        (ENNReal.ofReal (2 * R) * (ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) *
        ENNReal.ofReal (2 * R) *
        (μ (riemannianBallOf g o R) + μ (riemannianBallOf g o R)) *
        ∫⁻ z in riemannianBallOf g o (3 * R),
          ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))) ∂μ) +
          μ (riemannianBallOf g o r) * ∫⁻ x in riemannianBallOf g o r, J x ∂μ) := by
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
  let Ψ := fun t (xy : M × M) => (Φ t xy.1, xy.2)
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
  have hArR : r ≤ R := by nlinarith
  have hAtoB : A ⊆ B := riemannianBallOf_mono g o hArR
  have hp (xy : M × M) (hxy : xy ∈ A ×ˢ A) :
      (⨆ t : Icc a b,
        ‖dist (Φ t.val xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
          t.val * (f xy.1 - f xy.2) - t.val ^ 2 / 2‖ₑ) ≤
        ENNReal.ofReal (2 * R) * (∫⁻ t in Icc a b, C (Ψ t xy)) +
          ENNReal.ofReal (b - a) * J xy.1 := by
    have hpath (t : ℝ) (ht : t ∈ Icc a b) :
        MapsTo (minJoin g hEnorm (Φ t xy.1) xy.2) (Icc (0 : ℝ) 1) U :=
      hBU _ (hAB t ht hxy.1) _ (hAtoB hxy.2)
    have hh := enorm_gradientFlow_pythagorean_defect_le g hEnorm X hX hL hbound hU hf hgrad
      xy.1 xy.2 ha0 hb0 hpath
    apply iSup_le
    intro t
    apply (hh t.val t.property).trans
    calc
      _ ≤ ∫⁻ s in Icc a b, ENNReal.ofReal (2 * R) * C (Ψ s xy) + J xy.1 := by
        apply setLIntegral_mono' measurableSet_Icc
        intro s hs
        apply add_le_add _ (hJcoord xy.1 hxy.1 s hs)
        have hz : riemannianEDist I o (Φ s xy.1) ≤ ENNReal.ofReal R := by
          rw [← hedist]
          exact (hAB s hs hxy.1).le
        have hy : riemannianEDist I o xy.2 ≤ ENNReal.ofReal R := by
          rw [← hedist]
          exact (hAtoB hxy.2).le
        have hd : riemannianEDist I (Φ s xy.1) xy.2 ≤ ENNReal.ofReal (2 * R) := calc
          _ ≤ riemannianEDist I (Φ s xy.1) o + riemannianEDist I o xy.2 :=
            riemannianEDist_triangle
          _ ≤ ENNReal.ofReal R + ENNReal.ofReal R :=
            add_le_add (by simpa only [riemannianEDist_comm] using hz) hy
          _ = _ := by rw [← ENNReal.ofReal_add hR.le hR.le]; congr 1; ring
        have heq : (∫⁻ v in Icc (0 : ℝ) 1,
            Hf (minJoin g hEnorm (Φ s xy.1) xy.2 v)) =
            ∫⁻ v in Icc (0 : ℝ) 1, G (minJoin g hEnorm (Φ s xy.1) xy.2 v) :=
          setLIntegral_congr_fun measurableSet_Icc (fun v hv =>
            (indicator_of_mem (hpath s hs hv) Hf).symm)
        change (riemannianEDist I (Φ s xy.1) xy.2) ^ 2 *
          (∫⁻ v in Icc (0 : ℝ) 1, Hf (minJoin g hEnorm (Φ s xy.1) xy.2 v)) ≤
          ENNReal.ofReal (2 * R) * (riemannianEDist I (Φ s xy.1) xy.2 *
            ∫⁻ v in Icc (0 : ℝ) 1, G (minJoin g hEnorm (Φ s xy.1) xy.2 v))
        rw [heq, pow_two, mul_assoc]
        exact mul_le_mul' hd le_rfl
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Icc]
        rw [mul_comm (J xy.1)]
  have hflow : Measurable (fun tx : ℝ × M => Φ tx.1 tx.2) :=
    (contMDiff_curveAt (fun y => X y) X.contMDiff hc).continuous.measurable
  have hΨ : Measurable (fun tx : ℝ × (M × M) => Ψ tx.1 tx.2) :=
    (hflow.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have hocc := RicciFlow.MeasureTheory.setLIntegral_occupation_le_of_map_restrict_eq_ae
    (μ := μ.prod μ) hΨ
    (A := A ×ˢ A) (B := B ×ˢ B)
    (fun t _ =>
      (curveAtDiffeomorph (fun y => X y) X.contMDiff hc t).toHomeomorph.measurableEmbedding.prodMap
        MeasurableEmbedding.id)
    (fun t ht => by
      have hm := map_compactFlow_restrict_ball_of_divergence_eq_zero_on_ball
        g X hX o hL hT hbackward hbound hdiv (htime t ht)
      change (Measure.map (Prod.map (Φ t) id) (μ.prod μ)).restrict (B ×ˢ B) =
        (μ.prod μ).restrict (B ×ˢ B)
      have hΦt : Measurable (Φ t) :=
        (contMDiff_curveAt (fun y => X y) X.contMDiff hc).continuous.measurable.comp
          (measurable_const.prodMk measurable_id)
      change (Measure.map (Φ t) μ).restrict B = μ.restrict B at hm
      rw [← Measure.map_prod_map μ μ hΦt measurable_id, Measure.map_id,
        ← Measure.prod_restrict, hm, Measure.prod_restrict])
    (fun t ht xy hxy => ⟨hAB t ht hxy.1, hAtoB hxy.2⟩) hC.restrict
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
  have hJprod : (∫⁻ xy in A ×ˢ A, J xy.1 ∂μ.prod μ) = μ A * ∫⁻ x in A, J x ∂μ := by
    have hJfst : Measurable (fun xy : M × M => J xy.1) := hJ.comp measurable_fst
    rw [setLIntegral_prod _ hJfst.aemeasurable]
    simp_rw [setLIntegral_const]
    simp_rw [mul_comm (J _) (μ A)]
    rw [lintegral_const_mul _ hJ]
  calc
    _ ≤ ∫⁻ xy in A ×ˢ A,
        ENNReal.ofReal (2 * R) * (∫⁻ t in Icc a b, C (Ψ t xy)) +
          ENNReal.ofReal (b - a) * J xy.1 ∂μ.prod μ :=
      setLIntegral_mono' (hA.measurableSet.prod hA.measurableSet) hp
    _ = ENNReal.ofReal (2 * R) *
        (∫⁻ xy in A ×ˢ A, ∫⁻ t in Icc a b, C (Ψ t xy) ∂volume ∂μ.prod μ) +
        ENNReal.ofReal (b - a) * (μ A * ∫⁻ x in A, J x ∂μ) := by
      have hJmul : Measurable (fun xy : M × M => ENNReal.ofReal (b - a) * J xy.1) :=
        measurable_const.mul (hJ.comp measurable_fst)
      rw [lintegral_add_right _ hJmul,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hJprod]
    _ ≤ ENNReal.ofReal (2 * R) * (ENNReal.ofReal (b - a) *
        (ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) *
        ENNReal.ofReal (2 * R) * (μ B + μ B) * ∫⁻ z in U, Hf z ∂μ)) +
        ENNReal.ofReal (b - a) * (μ A * ∫⁻ x in A, J x ∂μ) :=
      add_le_add (mul_le_mul' le_rfl (hocc.trans (mul_le_mul' le_rfl hseg))) le_rfl
    _ = _ := by ring
end RicciFlow.Geometry
