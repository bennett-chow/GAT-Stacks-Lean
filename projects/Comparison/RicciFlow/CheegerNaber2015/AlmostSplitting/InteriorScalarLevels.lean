/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarTransportBudget

/-!
# Quantitative scalar level lifting inside the original splitting ball

From every center in a smaller ball every scalar level with geometric room
is attained at its coordinate displacement plus an arbitrarily small error.
The tolerance depends only on the dimension, the radii and the requested error.
-/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian.BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- On a finite splitting ball B_S, each coordinate lifts all displacements
of size at most D from each point of the closed B_P, provided P+D<S.
The original point on the prescribed level lies within its displacement
plus ε. The estimate is uniform in the rank and permits collapsed balls. -/
theorem exists_pos_interior_scalar_level_tolerance
    (n : ℕ) (hn : 0 < n) {P S D ε : ℝ} (hP : 0 < P) (hD : 0 ≤ D) (hroom : P + D < S)
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ {k : ℕ} {u : Fin k → M → ℝ}, IsComponentSplittingOnBall g u p S δ →
      ∀ j x, x ∈ riemannianClosedBallOf g p P → ∀ b : ℝ, |b - u j x| ≤ D →
        ∃ z ∈ riemannianBallOf g p S, u j z = b ∧
          (riemannianEDistOf g x z).toReal ≤ |b - u j x| + ε := by
  let η := min P (min (ε / 16) ((S - P - D) / 16))
  have hη : 0 < η := lt_min hP (lt_min (by positivity) (by linarith))
  have hηP : η ≤ P := min_le_left ..
  have hηε : η ≤ ε / 16 := (min_le_right ..).trans (min_le_left ..)
  have hηS : η ≤ (S - P - D) / 16 := (min_le_right ..).trans (min_le_right ..)
  let V := hyperbolicRadialVolume 1 (n - 1)
  let B := (V S / V P) * (V (2 * P) / V η)
  have hV {a : ℝ} (ha : 0 < a) : 0 < V a := hyperbolicRadialVolume_pos zero_le_one ha
  have hB : 0 < B := mul_pos (div_pos (hV (by linarith)) (hV hP))
    (div_pos (hV (by positivity)) (hV hη))
  let N := 2 * (D + 3 * η) * B
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let δ := min 1 (min (η / (D + 1)) (η / (N + 1)))
  have hd : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hd1 : δ ≤ 1 := min_le_left ..
  have hdD : δ * D ≤ η := by
    have hh := (le_div_iff₀ (by positivity : 0 < D + 1)).mp
      (show δ ≤ η / (D + 1) from (min_le_right ..).trans (min_le_left ..))
    nlinarith
  have hdN : δ * N ≤ η := by
    have hh := (le_div_iff₀ (by positivity : 0 < N + 1)).mp
      (show δ ≤ η / (N + 1) from (min_le_right ..).trans (min_le_right ..))
    nlinarith
  refine ⟨δ, hd, hd1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k u hu j x hx b hb
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let d := |b - u j x|
  let C := 1 + δ
  let L := d + η * C + η
  let r := η + C * L
  have hd0 : 0 ≤ d := abs_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC2 : C ≤ 2 := by dsimp [C]; linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hLbd : L ≤ d + 3 * η := by
    dsimp [L]
    linarith [mul_le_mul_of_nonneg_left hC2 hη.le]
  have hrbd : r ≤ d + 8 * η := by
    have hδd := (mul_le_mul_of_nonneg_left (show d ≤ D from hb) hd.le).trans hdD
    have hh := mul_le_mul_of_nonneg_left hLbd hC
    have hηC := mul_le_mul_of_nonneg_left hC2 hη.le
    dsimp [C] at hh hηC
    dsimp [r, C]
    nlinarith
  have hcost : 2 * L * δ * B ≤ η := by
    have hLD : L ≤ D + 3 * η := hLbd.trans (add_le_add hb le_rfl)
    calc
      _ ≤ 2 * (D + 3 * η) * δ * B := by gcongr
      _ = δ * N := by dsimp [N]; ring
      _ ≤ η := hdN
  have hK : riemannianClosedBallOf g x r ⊆ riemannianBallOf g p S := by
    intro y hy
    apply (riemannianEDistOf_triangle g p x y).trans_lt
    apply (add_le_add hx hy).trans_lt
    rw [← ENNReal.ofReal_add hP.le hr]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    linarith [(show d ≤ D from hb)]
  have hlocal : ricciBoundedBelowOn g (riemannianBallOf g p (max S (3 * P)))
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    apply ricciBoundedBelowOn_of_global
    simpa using hRic
  have hbudget := hu.shifted_gradient_transport_budget hg hP (by linarith) hη
    (by linarith : η ≤ 2 * P) zero_le_one hL j hlocal hx
  have herr := hbudget.trans (ENNReal.ofReal_le_ofReal (by simpa [V, B] using hcost))
  obtain ⟨z, hz, hbz, hdist⟩ := exists_scalar_level_of_harmonic_gradient_defect g hg x (u j) b
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const) (hu.smooth j) (hu.harmonic j)
    hη hC hη.le (hu.gradient j) hK herr
  exact ⟨z, hz, hbz, hdist.trans (hrbd.trans (by change d + 8 * η ≤ d + ε; linarith))⟩

end DifferentialGeometry
