/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.DampedBallL1MeanValue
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

/-! # Actual damped-power energy in the fixed reference geometry -/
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

/-- A nonnegative actual subsolution, including its zeros, obeys a closed-
cylinder L1 mean-value estimate. Positive regularization is removed by a
one-sided limit and exponential damping costs only exp((Q+theta)(b-a)).
The geometric smooth-test Sobolev input and exact scale parameters are explicit. -/
theorem nonnegative_ball_l1_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) {a b c C L θ Q S κ N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hac : a < c) (hcb : c < b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let γ := parabolicMoserGain n
    let A := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let H := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    ∀ t ∈ Icc c b, ∀ x ∈ riemannianClosedBallOf q o r,
      u t x ≤ Real.exp ((Q + θ) * (b - a)) * D ^ 2 * H ^ 2 *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2
        ∂volume.prod (riemannianVolumeMeasure I M q)) / N) := by
  dsimp only
  let : NeZero n := ⟨by omega⟩
  let γ := parabolicMoserGain n
  let K₀ := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
    (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
    Real.sqrt (L ^ Module.finrank ℝ E)
  let A := max 1 (T * K₀)
  let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
  let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
    (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
  let H' := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
  let C₀ := D ^ 2 * H' ^ 2
  let K := Icc a b ×ˢ riemannianClosedBallOf q o R
  let μ : Measure (ℝ × M) := volume.prod (riemannianVolumeMeasure I M q)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcompact : IsCompact K := isCompact_Icc.prod hK
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have huK : ContinuousOn (Function.uncurry u) K :=
    hu.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))
  have hJ : 0 ≤ (∫ z in K, u z.1 z.2 ∂μ) / N :=
    div_nonneg (setIntegral_nonneg hcompact.measurableSet (fun z hz => hpos z.1 hz.1 z.2)) hN.le
  have he : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Real.exp (-(Q + θ) * (z.1 - a))) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const))
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  intro t ht x hx
  have hbound : u t x ≤ Real.exp ((Q + θ) * (b - a)) * C₀ *
      ((∫ z in K, u z.1 z.2 ∂μ) / N) := by
    apply remove_regularized_exponential_bound (V := μ.real K / N) ht.2 (add_nonneg hQ hθ) hC₀ hJ
    intro ε hε
    let v := fun s y => Real.exp (-(Q + θ) * (s - a)) * (ε + u s y)
    let dv := fun s y => Real.exp (-(Q + θ) * (s - a)) *
      (du s y - (Q + θ) * (ε + u s y))
    have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry v) (Icc a b ×ˢ univ) :=
      he.contMDiffOn.mul (contMDiffOn_const.add hu)
    have hdv : ContinuousOn (Function.uncurry dv) (Ioo a b ×ˢ univ) :=
      he.continuous.continuousOn.mul (hdu.sub (continuousOn_const.mul
        (continuousOn_const.add (hu.continuousOn.mono
          (prod_mono Ioo_subset_Icc_self Subset.rfl)))))
    have hdv' (s : ℝ) (hs : s ∈ Ioo a b) (y : M) :
        HasDerivAt (fun z => v z y) (dv s y) s := by
      have he' := (((hasDerivAt_id s).sub_const a).const_mul (-(Q + θ))).exp
      simp only [id_eq, mul_one] at he'
      have hh := he'.mul ((hd s hs y).const_add ε)
      dsimp only [v, dv]
      convert hh using 1
      ring_nf
    have hvpos (s : ℝ) (hs : s ∈ Icc a b) (y : M) : 0 < v s y :=
      mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hε (hpos s hs y))
    have hvheat (s : ℝ) (hst : s ∈ Ioo a b) (y : M)
        (hy : y ∈ riemannianClosedBallOf q o R) :
        dv s y ≤ laplacian (LeviCivita (g s)) (g s) (v s) y - θ * v s y :=
      (positive_regularization_damped_subsolution (g s) u (hs s ⟨hst.1.le, hst.2.le⟩)
        (hd s hst y) (hpos s ⟨hst.1.le, hst.2.le⟩ y) hQ hε (hheat s hst y hy)).2.2
    have hp := damped_ball_l1_mean_value q g n hn hN hT hac hcb hg hC hL hθ hS hκ hU hsob
      o hr hrR hK hKU v dv hv hdv hdv' hvpos hlower hupper hvheat hvol t ht x hx
    have hi := compact_damped_regularization_integral_le (μ := μ) hcompact huK
      continuous_fst.continuousOn (add_nonneg hQ hθ) hε.le
      (fun z hz => hpos z.1 hz.1 z.2) (fun _ hz => hz.1.1)
    have hmass := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi.2 hN.le) hC₀
    have h := hp.trans hmass
    simpa only [v, Function.uncurry, add_div, mul_div_assoc] using h
  simpa only [C₀, D, A, B, K₀, H', γ, K, μ, mul_assoc] using hbound

end RicciFlow.Analysis.Parabolic
