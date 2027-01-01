import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.RegularSublevel
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula

/-! A local second Green identity on a regular sublevel with compactly supported tests. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Morse
open Geometry.Operator Integral.Measure Integral.DivergenceTheorem

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (LevelSetSpace f a) :=
  borel (LevelSetSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (LevelSetSpace f a) := ⟨rfl⟩

/-- Integration against the induced Riemannian volume on a regular level hypersurface. -/
def regularLevelIntegral (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (v : M → ℝ) : ℝ :=
  letI := manifoldLevelSetChartedSpace I f a hf hreg
  letI := manifoldLevelSetIsManifold I f a hf hreg
  letI : SigmaCompactSpace (LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  ∫ y : LevelSetSpace f a, v y.1 ∂(riemannianVolumeMeasure 𝓘(ℝ, MorseModel m)
    (LevelSetSpace f a) (levelSetMetric I g f a hf hreg))

theorem regularLevelIntegral_congr (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    {u v : M → ℝ} (huv : ∀ x, f x = a → u x = v x) :
    regularLevelIntegral I g f a hf hreg u = regularLevelIntegral I g f a hf hreg v := by
  apply integral_congr_ae
  exact Eventually.of_forall fun y : LevelSetSpace f a => huv y.1 y.2

theorem regularLevelIntegral_neg (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (v : M → ℝ) :
    regularLevelIntegral I g f a hf hreg (-v) = -regularLevelIntegral I g f a hf hreg v := by
  exact integral_neg _

/-- Green's second identity on a possibly noncompact smooth sublevel. If the
second test vanishes on the regular level, only its normal derivative remains. -/
theorem sublevel_green_of_vanishing_on_level (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (φ h : C^∞⟮I, M; ℝ⟯) (hcφ : HasCompactSupport (φ : M → ℝ))
    (hch : HasCompactSupport (h : M → ℝ)) (hz : ∀ x, f x = a → h x = 0) :
    (∫ x in {x | f x ≤ a}, h x * ΔG g φ x ∂riemannianVolumeMeasure I M g) -
      (∫ x in {x | f x ≤ a}, φ x * ΔG g h x ∂riemannianVolumeMeasure I M g) =
    -regularLevelIntegral I g f a hf hreg (fun x => φ x *
      (Real.sqrt (normGradSqFun g f x))⁻¹ * mvfderiv I f x (gradG g h x)) := by
  let μ := riemannianVolumeMeasure I M g
  let S := {x | f x ≤ a}
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hclosed : IsClosed S := isClosed_le hf.continuous continuous_const
  have hmul (u v : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (u : M → ℝ)) :
      IntegrableOn (fun x => u x * ΔG g v x) S μ :=
    ((u.contMDiff.continuous.mul (Δ_g_contMDiff g v).continuous).integrable_of_hasCompactSupport
      hc.mul_right).integrableOn
  have hact (u v : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (v : M → ℝ)) :
      IntegrableOn (tangentSectionAction (gradG g v) (u : M → ℝ)) S μ :=
    ((tangentSectionAction_contMDiff (gradG g v) u.contMDiff).continuous
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_tangentSectionAction (hasCompactSupport_grad_g g v hc) u)).integrableOn
  have hab (x : M) :
      tangentSectionAction (gradG g φ) (h : M → ℝ) x =
        tangentSectionAction (gradG g h) (φ : M → ℝ) x := by
    rw [tangentSectionAction_eq_inner_grad_g g h, tangentSectionAction_eq_inner_grad_g g φ]
    exact g.symm x _ _
  have form (u v : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (u : M → ℝ))
      (hcv : HasCompactSupport (v : M → ℝ)) :
      (∫ x in S, u x * ΔG g v x ∂μ) +
        (∫ x in S, tangentSectionAction (gradG g v) (u : M → ℝ) x ∂μ) =
      regularLevelIntegral I g f a hf hreg (fun x => u x *
        (Real.sqrt (normGradSqFun g f x))⁻¹ * mvfderiv I f x (gradG g v x)) := by
    rw [← integral_add (hmul u v hc) (hact u v hcv)]
    exact integral_sublevel_mul_divergence_add_tangentSectionAction_eq_levelSet_flux
      I g f a hf hreg (gradG g v) u u.contMDiff
      (hc.comp_isClosedEmbedding hclosed.isClosedEmbedding_subtypeVal)
  have hfirst := form h φ hch hcφ
  have hsecond := form φ h hcφ hch
  have hzero : regularLevelIntegral I g f a hf hreg (fun x => h x *
      (Real.sqrt (normGradSqFun g f x))⁻¹ * mvfderiv I f x (gradG g φ x)) = 0 := by
    unfold regularLevelIntegral
    simp only [show ∀ y : LevelSetSpace f a, h y.1 = 0 from fun y => hz y.1 y.2,
      zero_mul, integral_zero]
  rw [hzero] at hfirst
  simp_rw [hab] at hfirst
  linarith only [hfirst, hsecond]
end DifferentialGeometry.Topology.Morse
