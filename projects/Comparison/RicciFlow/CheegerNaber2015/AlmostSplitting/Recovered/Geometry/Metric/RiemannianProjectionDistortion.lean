/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.UniformPythagoreanComparison
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianLevelProjection
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PythagoreanProductDistance

/-! Distance control for an actual scalar-coordinate and zero-level map. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem oriented_level_calibration
    {X : Type*} [PseudoMetricSpace X] (f b : X → ℝ) (x p : X)
    (hp : f p = 0) {ν : ℝ} (hshort : dist p x ≤ |f x| + 2 * ν)
    (hxclose : |f x - b x| ≤ ν) (hpclose : |f p - b p| ≤ ν) :
    (0 ≤ f x → dist p x - (b x - b p) ≤ 4 * ν) ∧
      (f x ≤ 0 → dist x p - (b p - b x) ≤ 4 * ν) := by
  rw [hp, zero_sub, abs_neg] at hpclose
  have hbx₁ := (abs_le.mp hxclose).1
  have hbx₂ := (abs_le.mp hxclose).2
  have hbp₁ := (abs_le.mp hpclose).1
  have hbp₂ := (abs_le.mp hpclose).2
  constructor
  · intro hfx
    rw [abs_of_nonneg hfx] at hshort
    linarith
  · intro hfx
    rw [abs_of_nonpos hfx, dist_comm p x] at hshort
    linarith

/-- Two actual distance approximations and small normalized Hessian energy
produce a zero-level projection whose scalar-coordinate map has controlled
Euclidean product-distance error. The output uses the actual Riemannian
distance in both factors; no image-density or continuity assertion is made. -/
theorem exists_riemannian_level_projection_with_hessian_distance_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o qMinus qPlus : M)
    {q R ρ ε ν ζ : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hζ : 0 ≤ ζ) (hνR : 3 * ν ≤ R)
    (hfarMinus : 3 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 3 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {U K₀ : Set M} (hU : IsOpen U) (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hballK : riemannianBallOf g o (9 * (4 * R)) ⊆ K₀)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * R)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hgrad : ∀ y ∈ riemannianBallOf g o (3 * (4 * R)),
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε)
    (hcloseMinus : ∀ y ∈ riemannianBallOf g o (4 * R),
      |f y - ((riemannianEDistOf g qMinus y).toReal -
        (riemannianEDistOf g qMinus o).toReal)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianBallOf g o (4 * R),
      |-f y - ((riemannianEDistOf g qPlus y).toReal -
        (riemannianEDistOf g qPlus o).toReal)| ≤ ν)
    (henergy : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (9 * (4 * R))]) ≤ ζ ^ 2)
    {η : ℝ≥0}
    (hsmall :
      let r := 4 * R
      let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
      let J := (V (9 * r) / V r) * (V (2 * r) / V ρ)
      let K := fun s : ℝ => (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * s)) * (2 * s)
      2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < η) :
    let d := fun x y : M => (riemannianEDistOf g x y).toReal
    let r := 4 * R
    let D := 6 * ν + 4 * ρ
    let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
      4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
      16 * r * (2 + ε) * ρ
    ∃ proj : riemannianClosedBallOf g o R →
        {y : M // y ∈ riemannianClosedBallOf g o (3 * R) ∧ f y = 0},
      (∀ x : riemannianClosedBallOf g o R, d x (proj x) ≤ |f x| + 2 * ν) ∧
      (∀ x : riemannianClosedBallOf g o R, f x = 0 → (proj x : M) = (x : M)) ∧
      (∀ x y : riemannianClosedBallOf g o R,
        |d x y - Real.sqrt ((f x - f y) ^ 2 + d (proj x) (proj y) ^ 2)| ≤
          Real.sqrt (2 * Q)) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun x y => riemannianEDistOf_ne_top g x y)
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := rfl
  have hball (x y : M) (s : ℝ) : y ∈ riemannianBallOf g x s ↔ dist x y < s := by
    change edist x y < ENNReal.ofReal s ↔ _
    rw [edist_lt_ofReal]
  have hclosed (x y : M) {s : ℝ} (hs : 0 ≤ s) :
      y ∈ riemannianClosedBallOf g x s ↔ dist x y ≤ s := by
    change edist x y ≤ ENNReal.ofReal s ↔ _
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hs]
  have hinner : riemannianClosedBallOf g o (3 * R) ⊆ riemannianBallOf g o (4 * R) := by
    intro y hy
    exact hy.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith))
  have houter : riemannianBallOf g o (4 * R) ⊆ riemannianBallOf g o (9 * (4 * R)) :=
    riemannianBallOf_mono g o (by linarith)
  have hflevel := hf.continuousOn.mono (hinner.trans (houter.trans (hballK.trans hKU)))
  obtain ⟨proj, hdisp, hfix⟩ :=
    exists_riemannian_level_projection_of_two_distance_approximations
      g hg o qMinus qPlus hR hν hνR hfarMinus hfarPlus hflevel
      (fun y hy => hcloseMinus y (hinner hy)) (fun y hy => hclosePlus y (hinner hy))
  let r := 4 * R
  let D := 6 * ν + 4 * ρ
  let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
    4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
    16 * r * (2 + ε) * ρ
  let b := fun y => dist qMinus y - dist qMinus o
  have hr : 0 < r := by dsimp [r]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hb : LipschitzOnWith 1 b {y : M | riemannianEDist I o y < ENNReal.ofReal r} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    change |b x - b y| ≤ (1 : ℝ) * dist x y
    dsimp only [b]
    rw [sub_sub_sub_cancel_right, one_mul]
    simpa only [dist_comm] using abs_dist_sub_le x y qMinus
  have hclose (y : M) (hy : y ∈ riemannianBallOf g o r) : |f y - b y| ≤ ν := by
    simpa only [hd] using hcloseMinus y hy
  have hsub (a : M) (ha : a ∈ riemannianClosedBallOf g o (3 * R)) :
      Metric.ball a ρ ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r} := by
    intro y hy
    apply (hball o y r).mpr
    have ha' := (hclosed o a (by positivity)).mp ha
    have hy' : dist a y < ρ := by simpa only [Metric.mem_ball, dist_comm] using hy
    have ht := dist_triangle o a y
    dsimp only [r]
    linarith
  let P := fun a z => dist a z ^ 2 - (f z - f a) ^ 2
  have hcomparison (a p z : M)
      (ha : a ∈ riemannianClosedBallOf g o (3 * R))
      (hp : p ∈ riemannianClosedBallOf g o (3 * R))
      (hz : z ∈ riemannianClosedBallOf g o (3 * R))
      (hcal : dist p z - (b z - b p) ≤ 4 * ν) : |P a z - P a p| ≤ Q := by
    have hh := enorm_pythagorean_discrepancy_le_of_normalized_hessian_energy
      g hEnorm hn o hq hr hρ (by dsimp [r]; linarith) a p z
      (hsub a ha) (hsub p hp) (hsub z hz) hRic hU hK hKU hballK hf
      hε hν (by positivity : 0 ≤ 4 * ν) hζ hgrad hb hclose hcal henergy hsmall
    have hcast : ENNReal.ofReal Q =
        2 * (ENNReal.ofReal (Real.sqrt (1 + ε)) * max 1 (ENNReal.ofReal (2 * r)) *
          ENNReal.ofReal (η : ℝ) + ENNReal.ofReal (4 * r) *
            ENNReal.ofReal (Real.sqrt (4 * r * (4 * ν + 4 * ρ + 2 * ν) +
              4 * r ^ 2 * ε * (1 + ε)))) +
          ENNReal.ofReal (16 * r * (2 + ε) * ρ) := by
      have hD' : D = 4 * ν + 4 * ρ + 2 * ν := by dsimp [D]; ring
      dsimp only [Q]
      rw [hD']
      simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
        ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    dsimp only at hh
    rw [Real.enorm_eq_ofReal_abs, ← hcast] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hQ).mp hh
  have hvertical (a x p : M)
      (ha : a ∈ riemannianClosedBallOf g o (3 * R))
      (hx : x ∈ riemannianClosedBallOf g o (3 * R))
      (hp : p ∈ riemannianClosedBallOf g o (3 * R))
      (hzero : f p = 0) (hshort : dist x p ≤ |f x| + 2 * ν) :
      |P a x - P a p| ≤ Q := by
    have hcal := oriented_level_calibration f b x p hzero
      (by simpa only [dist_comm] using hshort) (hclose x (hinner hx)) (hclose p (hinner hp))
    rcases le_total 0 (f x) with hpos | hneg
    · exact hcomparison a p x ha hp hx (hcal.1 hpos)
    · simpa only [abs_sub_comm] using hcomparison a x p ha hx hp (hcal.2 hneg)
  refine ⟨proj, hdisp, hfix, ?_⟩
  intro x y
  have hx : (x : M) ∈ riemannianClosedBallOf g o (3 * R) :=
    riemannianClosedBallOf_mono g o (by linarith) x.property
  have hy : (y : M) ∈ riemannianClosedBallOf g o (3 * R) :=
    riemannianClosedBallOf_mono g o (by linarith) y.property
  have h₁ := hvertical x y (proj y) hx hy (proj y).property.1 (proj y).property.2 (hdisp y)
  have h₂ := hvertical (proj y) x (proj x) (proj y).property.1 hx
    (proj x).property.1 (proj x).property.2 (hdisp x)
  have hh := Metric.abs_dist_sub_prod_dist_le_of_pythagorean_errors f x y (proj x) (proj y)
    (proj x).property.2 (proj y).property.2 h₁ h₂
  let px := WithLp.toLp 2 (f x, (⟨(proj x : M), (proj x).property.2⟩ : {z : M // f z = 0}))
  let py := WithLp.toLp 2 (f y, (⟨(proj y : M), (proj y).property.2⟩ : {z : M // f z = 0}))
  have hprod : dist px py = Real.sqrt ((f x - f y) ^ 2 + dist (proj x : M) (proj y : M) ^ 2) := by
    have hs := WithLp.prod_dist_sq_eq_of_L2 px py
    change dist px py ^ 2 = dist (f x) (f y) ^ 2 + dist (proj x : M) (proj y : M) ^ 2 at hs
    rw [Real.dist_eq, sq_abs] at hs
    rw [← hs, Real.sqrt_sq dist_nonneg]
  change |dist (x : M) (y : M) -
    Real.sqrt ((f x - f y) ^ 2 + dist (proj x : M) (proj y : M) ^ 2)| ≤ Real.sqrt (2 * Q)
  change |dist (x : M) (y : M) - dist px py| ≤ Real.sqrt (Q + Q) at hh
  simpa only [hprod, two_mul] using hh
end DifferentialGeometry
