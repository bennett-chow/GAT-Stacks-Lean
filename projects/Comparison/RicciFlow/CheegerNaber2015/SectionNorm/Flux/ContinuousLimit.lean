import RicciFlow.CheegerNaber2015.SectionNorm.Flux.SurfaceMeasure
import RicciFlow.CheegerNaber2015.SectionNorm.Flux.ContinuousTests
import RicciFlow.CheegerNaber2015.SectionNorm.Flux.Limit

/-! The norm-Laplacian flux limit on all compactly supported continuous tests. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Gradient length is continuous on positive levels even when the norm is
nonsmooth elsewhere. Regularity of the level is unnecessary for this fact. -/
theorem continuous_normGrad_on_positive_level (g : SmoothRiemannianMetric I M) {q : M → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2))
    {r : ℝ} (hr : 0 < r) :
    Continuous (fun y : LevelSetSpace (fun z => -(q z ^ 2)) (-(r ^ 2)) =>
      Real.sqrt (normGradSqFun g q y.1)) := by
  let S := {x : M | -(q x ^ 2) = -(r ^ 2)}
  let U := {x : M | 0 < q x}
  have hqc : Continuous q := by simpa only [Real.sqrt_sq (hq0 _)] using he.continuous.sqrt
  have hU : IsOpen U := isOpen_lt continuous_const hqc
  have hSU : S ⊆ U := fun x hx => by
    change -(q x ^ 2) = -(r ^ 2) at hx
    change 0 < q x
    nlinarith only [hx, hq0 x, hr]
  have hS : IsClosed S := isClosed_eq he.neg.continuous continuous_const
  obtain ⟨F, hF, hFq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hS hU hSU
    (fun x hx => (contMDiffAt_of_nonneg_sq hq0 he (x := x) hx).contMDiffWithinAt)
  apply ((normGradSqFun_continuous g hF).sqrt.comp continuous_subtype_val).congr
  intro y
  have hm := (hFq y.1 y.2).mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  simp only [Function.comp_apply, normGradSqFun_def, gradFun_def, hm]
  rfl

/-- The regular hypersurface integrals converge on every continuous compactly
supported test to the represented Laplacian restricted to the zero set. -/
theorem tendsto_regularLevel_flux_on_zero_set_continuous
    (g : SmoothRiemannianMetric I M) {q b : M → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2))
    (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    {r : ℕ → ℝ} (hr : Antitone r) (hr0 : Tendsto r atTop (𝓝 0)) (hrpos : ∀ n, 0 < r n)
    (hreg : ∀ n x, -(q x ^ 2) = -((r n) ^ 2) → ¬ IsCriticalPointAt I (fun y => -(q y ^ 2)) x)
    {φ : M → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => regularLevelIntegral I g (fun y => -(q y ^ 2)) (-((r n) ^ 2))
      he.neg (hreg n) (fun x => φ x * Real.sqrt (normGradSqFun g q x))) atTop
      (𝓝 ((∫ x in {x | q x = 0}, φ x ∂ν) -
        ∫ x in {x | q x = 0}, b x * φ x ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let Z := {x | q x = 0}
  let f := fun y => -(q y ^ 2)
  let a := fun j => -((r j) ^ 2)
  let w := fun x => Real.sqrt (normGradSqFun g q x)
  let θ := fun j => regularLevelWeightedMeasure I g f (a j) he.neg (hreg j) w
  let P := ν.restrict Z
  let N := (μ.withDensity (fun x => ENNReal.ofReal (b x))).restrict Z
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsLocallyFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (b x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hb
  let : ∀ j, IsFiniteMeasureOnCompacts (θ j) := fun j =>
    regularLevelWeightedMeasure_finiteOnCompacts I g f (a j) he.neg (hreg j)
      (continuous_normGrad_on_positive_level g hq0 he (hrpos j))
  have hZ : MeasurableSet Z := by
    have hqc : Continuous q := by simpa only [Real.sqrt_sq (hq0 _)] using he.continuous.sqrt
    exact (isClosed_eq hqc continuous_const).measurableSet
  have hN (φ : M → ℝ) : (∫ x, φ x ∂N) = ∫ x in Z, b x * φ x ∂μ := by
    change (∫ x in Z, φ x ∂μ.withDensity (fun x => ENNReal.ofReal (b x))) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun x => ENNReal.ofReal (b x)) (ENNReal.measurable_ofReal.comp hb.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ hZ]
    simp only [ENNReal.toReal_ofReal (hb0 _), smul_eq_mul]
  have hθ {u : M → ℝ} (hu : Continuous u) (j : ℕ) :
      (∫ x, u x ∂θ j) = regularLevelIntegral I g f (a j) he.neg (hreg j) (fun x => u x * w x) :=
    integral_regularLevelWeightedMeasure I g f (a j) he.neg (hreg j)
      (continuous_normGrad_on_positive_level g hq0 he (hrpos j))
      (fun x _ => Real.sqrt_nonneg _) hu
  have hs (u : C^∞⟮I, M; ℝ⟯) (huc : HasCompactSupport (u : M → ℝ)) :
      Tendsto (fun j => ∫ x, u x ∂θ j) atTop (𝓝 ((∫ x, u x ∂P) - ∫ x, u x ∂N)) := by
    rw [hN]
    simp_rw [hθ u.contMDiff.continuous]
    exact tendsto_regularLevel_flux_on_zero_set g hq0 he hb hν hr hr0 hrpos hreg u huc
  have ht := tendsto_integral_continuous_of_smooth_tests θ P N hs hφ hc
  rw [hN] at ht
  exact ht.congr (hθ hφ)

end DifferentialGeometry
