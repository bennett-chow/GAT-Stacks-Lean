import RicciFlow.CheegerNaber2015.SectionNorm.RicciCutoff
import RicciFlow.CheegerNaber2015.SectionNorm.Normalized
import RicciFlow.CheegerNaber2015.VolumeScales.Geometry
import RicciFlow.CheegerNaber2015.Splitting.SingularScale

/-! A dimension- and curvature-controlled corrected mass estimate on actual balls. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter CovariantDerivative
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bishop–Gromov bounds the ratio of actual positive ball volumes appearing
when the inner total variation and the outer forcing are both normalized. -/
theorem ball_volume_real_ratio_le_hyperbolic [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 < a) (hab : a ≤ b)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let μ := riemannianVolumeMeasure I M g
    μ.real (riemannianBallOf g o b) / μ.real (riemannianBallOf g o a) ≤
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a := by
  intro μ
  have hA := riemannianBall_volume_real_pos g hg o ha
  have hAne : μ (riemannianBallOf g o a) ≠ ⊤ := fun h => by
    change 0 < (μ (riemannianBallOf g o a)).toReal at hA
    simp [h] at hA
  have hB := riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq ha hab
    (ricciBoundedBelowOn_of_global hRic)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAne) hB
  have hv := (div_pos
    (hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1) hq (ha.trans_le hab))
    (hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1) hq ha)).le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hv] at h
  exact (div_le_iff₀ hA).mpr h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- Under `Ric ≥ −(n−1)κ`, the corrected form of (3.10) on the two actual
balls has constants depending only on `n`, `κ` and `s`. Here the smooth section
is defined on the complete ambient manifold, and `n ≥ 2`. -/
theorem exists_jordan_bundle_norm_mass_bound_on_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {s κ : ℝ} (hs : 0 < s) (hs2 : s < 2)
    (hκ : 0 ≤ κ) (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)))
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (W : Cₛ^∞⟮I; F, V⟯) :
    let μ := riemannianVolumeMeasure I M g
    let a := 2 - s
    let b := 2 - s / 2
    let A := riemannianBallOf g o a
    let B := riemannianBallOf g o b
    let q := Real.sqrt κ
    let n := Module.finrank ℝ E
    ∃ P N : Measure M, P.Regular ∧ N.Regular ∧ P ⟂ₘ N ∧
      (∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, ‖W x‖ * ΔG g φ x ∂μ) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N) ∧
      (P + N).real A / μ.real A ≤
        (hyperbolicRadialVolume q (n - 1) b / hyperbolicRadialVolume q (n - 1) a) *
          (sectionNormCutoffBound n q a b * (⨅ c : ℝ, (∫ x in B, |‖W x‖ - c| ∂μ) / μ.real B) +
            2 * ((∫ x in B, sectionNormNegativeForcing g cov W x ∂μ) / μ.real B)) := by
  intro μ a b A B q n
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have ha : 0 < a := sub_pos.mpr hs2
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : b ≤ 2 := by dsimp [b]; linarith
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hr : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    simpa only [q, Real.sq_sqrt hκ] using hRic
  obtain ⟨hD, η, hc, hηB, h01, hηA, hΔ⟩ :=
    exists_section_norm_ricci_cutoff g hg hn o ha.le hab hb hq hr
  obtain ⟨P, N, hP, hN, _, _, hPN, _, _, _, hpair⟩ :=
    exists_jordan_bundle_norm_laplacian g cov hcov W
  let : P.Regular := hP
  let : N.Regular := hN
  have hApos := riemannianBall_volume_real_pos g hg o ha
  have hBpos := riemannianBall_volume_real_pos g hg o (ha.trans hab)
  refine ⟨P, N, hP, hN, hPN, hpair, ?_⟩
  apply (normalized_jordan_bundle_norm_variation_le g cov hcov W hPN hpair η
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
    (hg.isCompact_closure_ball o b) hc hηB hηA (fun x => (h01 x).1) (fun x => (h01 x).2)
    hD (fun x _ => hΔ x) hApos hBpos).trans
  apply mul_le_mul_of_nonneg_right (ball_volume_real_ratio_le_hyperbolic g hg o hq ha hab.le hr)
  apply add_nonneg
  · exact mul_nonneg hD.le (le_ciInf fun c => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      hBpos.le)
  · exact mul_nonneg (by norm_num) (div_nonneg (integral_nonneg fun _ => le_max_left _ _) hBpos.le)

end DifferentialGeometry
