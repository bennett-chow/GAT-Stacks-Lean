/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.QuadraticAverage
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.SquareRootMajorant
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedHessian

/-! Radial contractions on the native complete metric, with sharp mass control and
quadratic distance error expressed through ordinary integral second moments. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The squared cosine-law error of a candidate contraction, with a test point y
and original endpoint x. This is homogeneous of degree two in the distance. -/
def quadraticContractionError {X : Type*} (d : X → X → ℝ) (o : X) (a : ℝ) (P : X → X)
    (y x : X) : ℝ :=
  d y (P x)^2 - (a*d y x ^ 2 + (a^2-a)*d o x ^ 2 + (1-a)*d o y ^ 2)

/-- One common family of actual radial geodesics realizes its radius exactly,
distorts mass by the sharp small-scale factor, and has the averaged quadratic
distance estimate from native second moments of a smooth approximation. -/
theorem exists_original_radial_contraction (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let d := fun p z => (riemannianEDistOf g p z).toReal
    let B := riemannianBallOf g o
    let μ := riemannianVolumeMeasure I M g
    let m := Module.finrank ℝ E - 1
    let K := fun a R : ℝ => a⁻¹ ^ Module.finrank ℝ E * Real.exp (q * (m : ℝ) * R)
    ∃ P : ℝ → M → M, (∀ a ∈ Icc (0 : ℝ) 1, ∀ x, d o (P a x) = a*d o x) ∧
      (∀ a, AEMeasurable (P a) μ) ∧
      (∀ a ∈ Ioc (0 : ℝ) 1, ∀ R (e : M → ℝ≥0∞), Measurable e →
        (∫⁻ x in B R, e (P a x) ∂μ) ≤ ENNReal.ofReal (K a R) * ∫⁻ z in B (a*R), e z ∂μ) ∧
      ∀ a ∈ Ioc (0 : ℝ) 1, ∀ R > 0, ∀ (f : M → ℝ),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (B (6*R)) →
        let T := fun z => normSq0S g z 2 (hessTensorAt g f z - (2 : ℝ) • metricTensor0S g z)
        let W := fun z => gradFun g f z - gradFun g (fun p => d o p ^ 2) z
        let G := fun z => g.inner z (W z) (W z)
        let V := fun z => (f z - d o z ^ 2) ^ 2
        IntegrableOn T (B (3*R)) μ → IntegrableOn G (B (6*R)) μ → IntegrableOn V (B (6*R)) μ →
        ∀ η ≥ 0, (∫ z in B (3*R), T z ∂μ) ≤ η^2 * μ.real (B (3*R)) →
          (∫ z in B (6*R), G z ∂μ) ≤ (η*R)^2 * μ.real (B (6*R)) →
          (∫ z in B (6*R), V z ∂μ) ≤ (η*R^2)^2 * μ.real (B (6*R)) →
          (∫⁻ p in B R ×ˢ B R, ‖quadraticContractionError d o a (P a) p.1 p.2‖ₑ ∂μ.prod μ) ≤
            ENNReal.ofReal (a⁻¹ * K a R * (8 * 2 ^ m * Real.exp (q * (m : ℝ) * (2*R)) + 4) *
              η * R^2 * μ.real (B R) * μ.real (B (6*R))) := by
  intro d B μ m K
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z u v; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  have he : IsMetricNorm g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hd (x z : M) : d x z = dist x z := by
    change (riemannianEDistOf g x z).toReal = _
    rw [riemannianEDistOf_eq_riemannianEDist g he, ← IsRiemannianManifold.out (I := I),
      edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hB (r : ℝ) : B r = Metric.ball o r := by
    ext z
    change riemannianEDistOf g o z < ENNReal.ofReal r ↔ dist z o < r
    rw [riemannianEDistOf_eq_riemannianEDist g he, ← IsRiemannianManifold.out (I := I),
      edist_comm, edist_lt_ofReal]
  let P := fun (a : ℝ) (x : M) => minJoin g he o x a
  refine ⟨P, fun a ha x => by simpa only [hd] using dist_center_minJoin_eq g he o x ha, ?_, ?_, ?_⟩
  · obtain ⟨Φ, hΦ, heq⟩ := exists_measurable_radial_minJoin g he o
    intro a
    exact (hΦ.comp (measurable_id.prodMk (measurable_const (a := a)))).aemeasurable.congr
      (heq.mono fun _ hx => hx a)
  · intro a ha R e he'
    exact lintegral_minJoin_fraction_le g he hn o hq ha.1 ha.2 (ricciBoundedBelowOn_of_global hRic)
      e he'
  intro a ha R hR f hf T W G V hTi hGi hVi η hη hT hG hV
  have hvol {r : ℝ} (hr : 0 < r) : 0 < μ.real (B r) := riemannianBall_volume_real_pos g hg o hr
  have hT0 z : 0 ≤ T z := normSq0S_nonneg g z 2 _
  have hG0 z : 0 ≤ G z := metric_inner_self_nonneg g z _
  obtain ⟨h, hh, hH, hmass⟩ := exists_measurable_sqrt_majorant_of_mean_le μ
    (hvol (by positivity : 0 < 3*R)) hTi hT0 hη hT
  obtain ⟨w, hw, hW, wmass⟩ := exists_measurable_sqrt_majorant_of_mean_le μ
    (hvol (by positivity : 0 < 6*R)) hGi hG0 (mul_nonneg hη hR.le) hG
  obtain ⟨v, hv, hV', vmass⟩ := exists_measurable_sqrt_majorant_of_mean_le μ
    (hvol (by positivity : 0 < 6*R)) hVi (fun z => sq_nonneg _) (mul_nonneg hη (sq_nonneg _)) hV
  have h36 : B (3*R) ⊆ B (6*R) := riemannianBallOf_mono g o (by linarith)
  have h16 : B R ⊆ B (6*R) := riemannianBallOf_mono g o (by linarith)
  have hVle (z : M) : ‖f z - d o z^2‖ₑ ≤ v z := by
    simpa only [V, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs, ofReal_norm] using hV' z
  have HA := lintegral_quadratic_contraction_error_le g he hn o hq hR ha.1 ha.2
    (ricciBoundedBelowOn_of_global hRic) f (by simpa only [← hB] using hf.mono h36)
    h w v hh hw hv (fun z _ => hH z)
    (fun z _ => by simpa only [G,W,hd] using hW z)
    (fun z _ => by simpa only [hd] using hVle z)
  simp only [← hB] at HA
  let C := (2 : ℝ)^m * Real.exp (q * (m : ℝ) * (2*R))
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ K a R := mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.1.le) _) (Real.exp_pos _).le
  have hmeas (r : ℝ) (hr : 0 < r) : μ (B r) = ENNReal.ofReal (μ.real (B r)) :=
    (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp (hvol hr)).2.ne).symm
  have hvol_le : μ.real (B (3*R)) ≤ μ.real (B (6*R)) :=
    ENNReal.toReal_mono (ENNReal.toReal_pos_iff.mp (hvol (by positivity : 0 < 6*R))).2.ne
      (measure_mono h36)
  have hM := hmass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvol_le hη))
  have wM := (lintegral_mono_set (f := w) h16).trans wmass
  have vM := (lintegral_mono_set (f := v) h16).trans vmass
  have hcomb := add_le_add (add_le_add
    (mul_le_mul' (le_rfl : ENNReal.ofReal C * ENNReal.ofReal (2*R)^2 * (μ (B R)+μ (B R)) ≤ _) hM)
    (mul_le_mul' (le_rfl : μ (B R) * ENNReal.ofReal (2*R) ≤ _) wM))
    (mul_le_mul' (le_rfl : μ (B R)+μ (B R) ≤ _) vM)
  have heqDist : d = dist := funext fun x => funext (hd x)
  unfold quadraticContractionError
  rw [heqDist]
  apply HA.trans
  change ENNReal.ofReal a⁻¹ * ENNReal.ofReal (K a R) * (_ + _ + _) ≤ _
  have hcomb' := mul_le_mul' (le_rfl : ENNReal.ofReal a⁻¹ * ENNReal.ofReal (K a R) ≤ _) hcomb
  calc
    _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal (K a R) *
        (ENNReal.ofReal C * ENNReal.ofReal (2*R)^2 * (μ (B R)+μ (B R)) *
          ENNReal.ofReal (η * μ.real (B (6*R))) +
          (μ (B R) * ENNReal.ofReal (2*R)) * ENNReal.ofReal (η*R*μ.real (B (6*R))) +
          (μ (B R)+μ (B R)) * ENNReal.ofReal (η*R^2*μ.real (B (6*R)))) := by
      simpa only [C, m, μ, mul_assoc] using hcomb'
    _ = _ := by
      rw [hmeas R hR]
      have h1 := (hvol hR).le
      have h6 := (hvol (by positivity : 0 < 6*R)).le
      have hai : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.1.le
      rw [← ENNReal.ofReal_mul hai]
      have hak : 0 ≤ a⁻¹ * K a R := mul_nonneg hai hK
      simp (disch := positivity) only [← ENNReal.ofReal_pow, ← ENNReal.ofReal_add,
        ← ENNReal.ofReal_mul]
      congr 1
      dsimp only [K, C, m]
      ring

end DifferentialGeometry
