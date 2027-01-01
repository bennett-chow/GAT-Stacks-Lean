/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCalibration
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Convergence of the entire translated spatial metric from finite-order central data -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [T2Space N]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hsol : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hsol
local notation "G" => canonicalMetricFamily g f 0 hc hsol

/-- For every finite axial interval, the pullbacks converge in quadratic form
to the product of the central limiting link and the unit line. Only C⁰ convergence
of the induced central metrics, asymptotically unit speed, and a uniform two-sided
Ricci bound on a buffered family of central worldlines are used. -/
theorem translated_quadratic_comparison_calibrated {α : ℝ} (hα : 0 < α)
    (h : SmoothRiemannianMetric J N)
    (i : ℕ → N → M) (hi : ∀ n, ContMDiff J I ∞ (i n)) (c : ℕ → ℝ)
    (hlevel : ∀ n z, f (i n z) = c n) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hzero : Tendsto d atTop (𝓝 0)) {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hRic : ∀ᶠ n in atTop, ∀ z, ∀ q ∈ Icc (-(T / (d n) ^ 2)) (T / (d n) ^ 2),
      ∀ V : TangentSpace I (i n z), |ricciTensor (G q) (i n z) V V| ≤
        (K * (d n) ^ 2) * (G q).inner (i n z) V V)
    (hlink : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z, ∀ v : TangentSpace J z,
      let W := mfderiv J I (i n) z v
      h.inner z v v ≤ L * ((d n) ^ 2 * g.inner (i n z) W W) ∧
        (d n) ^ 2 * g.inner (i n z) W W ≤ L * h.inner z v v)
    (hspeed : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z,
      let X := gradFun g f (i n z)
      1 ≤ L * (g.inner (i n z) X X / α ^ 2) ∧ (g.inner (i n z) X X / α ^ 2) ≤ L) :
    ∀ A : ℝ, 0 ≤ A → ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ A →
      ∀ z, ∀ a : ℝ, ∀ v : TangentSpace J z,
        let ψ := fun q : ℝ × N => Φ (q.1 / (α * d n)) (i n q.2)
        let W := mfderiv (𝓘(ℝ).prod J) I ψ (s, z) (a, v)
        let H := ((euclideanMetric (E := ℝ)).prod h).inner (s, z) (a, v) (a, v)
        H ≤ L ^ 2 * ((d n)^2 * g.inner (ψ (s, z)) W W) ∧
          (d n)^2 * g.inner (ψ (s, z)) W W ≤ L ^ 2 * H := by
  intro A hA L hL
  have ht : Tendsto (fun n => d n * A) atTop (𝓝 0) := by simpa using hzero.mul_const A
  have he : Tendsto (fun n => Real.exp (2*(K/α)*d n*A)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 2*(K/α))).mul ht
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, mul_assoc] using
      Real.continuous_exp.continuousAt.tendsto.comp h
  filter_upwards [ht.eventually_lt_const (mul_pos hα hT), he.eventually_lt_const hL, hRic,
    hlink L hL, hspeed L hL] with n hn he hR hl hv
  intro s hs z a v
  dsimp only
  let W := mfderiv J I (i n) z v
  let X := gradFun g f (i n z)
  let ψ := fun q : ℝ × N => Φ (q.1 / (α * d n)) (i n q.2)
  let U := mfderiv (𝓘(ℝ).prod J) I ψ (s,z) (a,v)
  let B := (d n)^2 * g.inner (ψ (s,z)) U U
  let C := (d n)^2 * g.inner (i n z) W W + a^2 * (g.inner (i n z) X X / α ^ 2)
  let P := a^2 + h.inner z v v
  have hP : ((euclideanMetric (E := ℝ)).prod h).inner (s, z) (a,v) (a,v) = P := by
    rw [SmoothRiemannianMetric.prod_inner (euclideanMetric (E := ℝ)) h (s, z) (a,v) (a,v)]
    change a * a + h.inner z v v = a^2 + h.inner z v v
    ring
  rw [hP]
  change P ≤ L ^ 2 * B ∧ B ≤ L ^ 2 * P
  have hab := calibrated_anchor_distortion g f hc hsol (i n) (hi n) (hlevel n) hα (hd n)
    z s a v ((mul_le_mul_of_nonneg_left hs (hd n).le).trans hn.le) (hR z)
  change B ≤ Real.exp (2*(K/α)*d n*|s|) * C ∧ C ≤ Real.exp (2*(K/α)*d n*|s|) * B at hab
  have hcoef : 0 ≤ 2*(K/α)*d n :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hK hα.le)) (hd n).le
  have hex : Real.exp (2*(K/α)*d n*|s|) ≤ L :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hcoef)).trans he.le
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg ..)
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg ..))
    (mul_nonneg (sq_nonneg _) (div_nonneg (metric_inner_self_nonneg ..) (sq_nonneg α)))
  have hB'C : B ≤ L * C := hab.1.trans (mul_le_mul_of_nonneg_right hex hC)
  have hC'B : C ≤ L * B := hab.2.trans (mul_le_mul_of_nonneg_right hex hB)
  obtain ⟨h1,h2⟩ := hl z v
  obtain ⟨h3,h4⟩ := hv z
  have h3' := mul_le_mul_of_nonneg_left h3 (sq_nonneg a)
  have h4' := mul_le_mul_of_nonneg_left h4 (sq_nonneg a)
  change h.inner z v v ≤ L * ((d n)^2 * g.inner (i n z) W W) at h1
  change (d n)^2 * g.inner (i n z) W W ≤ L * h.inner z v v at h2
  change a^2 * 1 ≤ a^2 * (L * (g.inner (i n z) X X / α ^ 2)) at h3'
  change a^2 * (g.inner (i n z) X X / α ^ 2) ≤ a^2 * L at h4'
  have hPC : P ≤ L * C := by
    change a^2 + h.inner z v v ≤ L *
      ((d n)^2 * g.inner (i n z) W W + a^2 * (g.inner (i n z) X X / α ^ 2))
    nlinarith only [h1,h3']
  have hCP : C ≤ L * P := by
    change (d n)^2 * g.inner (i n z) W W + a^2 * (g.inner (i n z) X X / α ^ 2) ≤
      L * (a^2 + h.inner z v v)
    nlinarith only [h2,h4']
  have hL₀ := (zero_lt_one.trans hL).le
  constructor
  · exact hPC.trans ((mul_le_mul_of_nonneg_left hC'B hL₀).trans_eq (by ring))
  · exact hB'C.trans ((mul_le_mul_of_nonneg_left hCP hL₀).trans_eq (by ring))

/-- Quadratic convergence in the unit Hamilton normalization. -/
theorem translated_quadratic_comparison (h : SmoothRiemannianMetric J N)
    (i : ℕ → N → M) (hi : ∀ n, ContMDiff J I ∞ (i n)) (c : ℕ → ℝ)
    (hlevel : ∀ n z, f (i n z) = c n) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hzero : Tendsto d atTop (𝓝 0)) {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hRic : ∀ᶠ n in atTop, ∀ z, ∀ q ∈ Icc (-(T / (d n) ^ 2)) (T / (d n) ^ 2),
      ∀ V : TangentSpace I (i n z), |ricciTensor (G q) (i n z) V V| ≤
        (K * (d n) ^ 2) * (G q).inner (i n z) V V)
    (hlink : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z, ∀ v : TangentSpace J z,
      let W := mfderiv J I (i n) z v
      h.inner z v v ≤ L * ((d n) ^ 2 * g.inner (i n z) W W) ∧
        (d n) ^ 2 * g.inner (i n z) W W ≤ L * h.inner z v v)
    (hspeed : ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z,
      let X := gradFun g f (i n z)
      1 ≤ L * g.inner (i n z) X X ∧ g.inner (i n z) X X ≤ L) :
    ∀ A : ℝ, 0 ≤ A → ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ A →
      ∀ z, ∀ a : ℝ, ∀ v : TangentSpace J z,
        let ψ := fun q : ℝ × N => Φ (q.1 / d n) (i n q.2)
        let W := mfderiv (𝓘(ℝ).prod J) I ψ (s, z) (a, v)
        let H := ((euclideanMetric (E := ℝ)).prod h).inner (s, z) (a, v) (a, v)
        H ≤ L ^ 2 * ((d n)^2 * g.inner (ψ (s, z)) W W) ∧
          (d n)^2 * g.inner (ψ (s, z)) W W ≤ L ^ 2 * H := by
  have hh := translated_quadratic_comparison_calibrated g f hc hsol
    (α := 1) one_pos h i hi c hlevel d hd hzero hT hK hRic hlink (by
      simpa only [one_pow, div_one] using hspeed)
  intro A hA L hL
  filter_upwards [hh A hA L hL] with n hn
  intro s hs z a v
  have hmap : (fun q : ℝ × N => Φ (q.1 / (1 * d n)) (i n q.2)) =
      (fun q : ℝ × N => Φ (q.1 / d n) (i n q.2)) := by simp only [one_mul]
  let Q (ψ : ℝ × N → M) :=
    let U := mfderiv (𝓘(ℝ).prod J) I ψ (s,z) (a,v)
    let B := (d n)^2 * g.inner (ψ (s,z)) U U
    let P := ((euclideanMetric (E := ℝ)).prod h).inner (s,z) (a,v) (a,v)
    P ≤ L^2 * B ∧ B ≤ L^2 * P
  change Q (fun q => Φ (q.1 / d n) (i n q.2))
  rw [← hmap]
  exact hn s hs z a v

end BryantBlueprint.SteadyTranslation
