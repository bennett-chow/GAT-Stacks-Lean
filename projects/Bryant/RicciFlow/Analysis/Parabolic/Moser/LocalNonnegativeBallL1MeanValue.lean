/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.NonnegativeBallL1MeanValue
import RicciFlow.Analysis.Parabolic.Moser.CutoffLocalization
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Mean-value bounds with only local spatial regularity -/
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

/-- The actual cylinder L1 mean-value estimate with regularity, positivity and
time derivatives assumed only on the original local spatial domain. -/
theorem local_nonnegative_ball_l1_mean_value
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
      (Function.uncurry u) (Icc a b ×ˢ U))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ U))
    (hd : ∀ t ∈ Ioo a b, ∀ x ∈ U, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x ∈ U, 0 ≤ u t x)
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
  obtain ⟨v, dv, hv, hdv, hvd, hv0, hgerm, hdeq⟩ :=
    exists_nonnegative_local_cylinder_extension hK hU hKU u du hu hdu hd hpos
  have hveq (t : ℝ) (x : M) (hx : x ∈ riemannianClosedBallOf q o R) :
      v t x = u t x := (hgerm t x hx).eq_of_nhds
  have hslice (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u t) U :=
    hu.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x hx => ⟨ht, hx⟩)
  have hvslice (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t) :=
    hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have heqLap (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o R) :
      laplacian (LeviCivita (g t)) (g t) (v t) x =
        laplacian (LeviCivita (g t)) (g t) (u t) x :=
    laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t) (hvslice t ht).contMDiffAt
      ((hslice t ht).contMDiffAt (hU.mem_nhds (hKU hx))) (hgerm t x hx)
  have hvheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      dv t x ≤ laplacian (LeviCivita (g t)) (g t) (v t) x + Q * v t x := by
    intro t ht x hx
    rw [hdeq t x hx, heqLap t ⟨ht.1.le, ht.2.le⟩ x hx, hveq t x hx]
    exact hheat t ht x hx
  have hh := nonnegative_ball_l1_mean_value q g n hn hN hT hac hcb hg hC hL hθ hQ
    hS hκ hU hsob o hr hrR hK hKU v dv hv hdv hvd hv0 hlower hupper hvheat hvol
  have hint : (∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, v z.1 z.2
      ∂volume.prod (riemannianVolumeMeasure I M q)) =
      ∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2
        ∂volume.prod (riemannianVolumeMeasure I M q) :=
    setIntegral_congr_fun (isCompact_Icc.prod hK).measurableSet
      (fun z hz => hveq z.1 z.2 hz.2)
  dsimp only at hh ⊢
  rw [hint] at hh
  intro t ht x hx
  have hxR : x ∈ riemannianClosedBallOf q o R :=
    hx.trans (ENNReal.ofReal_le_ofReal hrR.le)
  simpa only [hveq t x hxR] using hh t ht x hx

end RicciFlow.Analysis.Parabolic
