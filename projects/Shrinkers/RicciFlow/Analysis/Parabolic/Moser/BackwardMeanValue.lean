/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.StandardScaleMeanValue
import RicciFlow.Geometry.Metric.Family.AffineTimeChange
import RicciFlow.Analysis.Parabolic.Moser.ReferenceMovingMoment
import RicciFlow.Analysis.Parabolic.Moser.StandardScaleCoefficients
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization
import RicciFlow.Analysis.Parabolic.Moser.RegularizationBounds
import RicciFlow.Analysis.Parabolic.Subsolution.Damping
import RicciFlow.Analysis.Parabolic.Moser.CompactL1Absorption
import RicciFlow.Analysis.Parabolic.Moser.AbsorptionCylinderCosts
import RicciFlow.Analysis.Parabolic.Moser.NormalizedNestedIteration
import RicciFlow.Analysis.Parabolic.Moser.NormalizedCylinderGain
import RicciFlow.Analysis.Parabolic.Moser.CompactCylinderMoments
import RicciFlow.Analysis.Parabolic.Moser.DyadicCylinderCosts
import RicciFlow.Geometry.Metric.Distance.CompactBallCutoff
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
import RicciFlow.Analysis.Parabolic.Moser.InnerCylinderMoment
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerReferenceEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerLocalEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Backward mean value by exact time reflection -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Moser
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The actual backward subsolution satisfies the same standard-scale
mean-value bound on the original future cylinder. Exact time reflection
transforms the metric, derivative and volume-rate sign, and the moving-volume
integral is returned to its original time orientation. -/
theorem standard_scale_backward_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) (o : M) {r a Λ θ Q S H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hg : LocallySmoothOn g (Icc a (a + 4 * r ^ 2)))
    (hK : IsCompact (riemannianClosedBallOf q o (2 * r)))
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x) ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a (a + 4 * r ^ 2) ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a (a + 4 * r ^ 2) ×ˢ univ))
    (hd : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x, HasDerivAt (fun s => u s x) (du t x) t)
    (hu0 : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x, 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, q.inner x v v ≤ Λ * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ v : TangentSpace I x, (g t).inner x v v ≤ Λ * q.inner x v v)
    (hback : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      -du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo a (a + 4 * r ^ 2), ∀ x ∈ riemannianBallOf q o (2 * r),
      -θ ≤ (1 / 2) * traceTimeDerivMetric I g t x) :
    let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
      (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
    let B := max 1 ((9 / 2 : ℝ) * S)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    u a o ≤ (Real.exp (4 * (Q + θ) * H₀) * D ^ 2 * F ^ 2 *
      Real.sqrt (Λ ^ Module.finrank ℝ E)) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) *
        (∫ t in a..(a + 4 * r ^ 2), ∫ x in riemannianBallOf q o (2 * r), u t x
          ∂riemannianVolumeMeasure I M (g t)) := by
  dsimp only
  let g' := fun t => g (-t)
  let v := fun t x => u (-t) x
  let dv := fun t x => -du (-t) x
  let Φ : ℝ × M → ℝ × M := fun z => (-z.1, z.2)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Φ :=
    contMDiff_fst.neg.prodMk contMDiff_snd
  have hcc {t : ℝ} (ht : t ∈ Icc (-a - 4 * r ^ 2) (-a)) :
      -t ∈ Icc a (a + 4 * r ^ 2) := by constructor <;> linarith [ht.1, ht.2]
  have hoo {t : ℝ} (ht : t ∈ Ioo (-a - 4 * r ^ 2) (-a)) :
      -t ∈ Ioo a (a + 4 * r ^ 2) := by constructor <;> linarith [ht.1, ht.2]
  have hg' : LocallySmoothOn g' (Icc (-a - 4 * r ^ 2) (-a)) := by
    have h := (hg.comp_affine (-1) 0).mono (show Icc (-a - 4 * r ^ 2) (-a) ⊆
      {t | (-1 : ℝ) * t + 0 ∈ Icc a (a + 4 * r ^ 2)} from fun t ht => by
        simpa only [neg_one_mul, add_zero, mem_ofPred_eq] using hcc ht)
    simpa only [g', neg_one_mul, add_zero] using h
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Icc (-a - 4 * r ^ 2) (-a) ×ˢ univ) :=
    hu.comp hΦ.contMDiffOn (fun z hz => ⟨hcc hz.1, hz.2⟩)
  have hdv : ContinuousOn (Function.uncurry dv) (Ioo (-a - 4 * r ^ 2) (-a) ×ˢ univ) :=
    hdu.neg.comp hΦ.continuous.continuousOn (fun z hz => ⟨hoo hz.1, hz.2⟩)
  have hdv' (t : ℝ) (ht : t ∈ Ioo (-a - 4 * r ^ 2) (-a)) (x : M) :
      HasDerivAt (fun s => v s x) (dv t x) t := by
    simpa only [v, dv, mul_neg_one, Function.comp_def] using
      (hd (-t) (hoo ht) x).comp t (hasDerivAt_neg t)
  have hvol' (t : ℝ) (ht : t ∈ Ioo (-a - 4 * r ^ 2) (-a)) (x : M)
      (hx : x ∈ riemannianBallOf q o (2 * r)) :
      (1 / 2) * traceTimeDerivMetric I g' t x ≤ θ := by
    have he := traceTimeDerivMetric_reflect g 0 t x
    simp only [zero_sub] at he
    change (1 / 2) * traceTimeDerivMetric I (fun s => g (-s)) t x ≤ θ
    rw [he]
    linarith [hvol (-t) (hoo ht) x hx]
  have hp := standard_scale_nonnegative_mean_value q g' n hn o hr hscale hΛ hθ hQ hS hg' hK hsob
    v dv hv hdv hdv' (fun t ht x => hu0 (-t) (hcc ht) x)
    (fun t ht x hx => hlower (-t) (hcc ht) x hx)
    (fun t ht x hx => hupper (-t) (hcc ht) x hx)
    (fun t ht x hx => hback (-t) (hoo ht) x hx) hvol'
  dsimp only [v, g'] at hp
  have he := intervalIntegral.integral_comp_neg
    (f := fun t => ∫ x in riemannianBallOf q o (2 * r), u t x
      ∂riemannianVolumeMeasure I M (g t)) (a := -a - 4 * r ^ 2) (b := -a)
  rw [he] at hp
  simpa only [neg_neg, neg_sub, sub_neg_eq_add, add_comm] using hp

end RicciFlow.Analysis.Parabolic
