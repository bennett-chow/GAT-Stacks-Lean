/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.ScaleComparison
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.RescaledTube
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.StrataCurvature

/-! # The Einstein regularity-scale tube estimate (1.10) from harmonic-radius tubes -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
  HarmonicRadius RegularityScale

universe u
variable {n : ℕ}
local notation "E" => Coordinates n

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Volume available for the whole unit tube of any subset of the observation ball. -/
theorem volume_unitTube_unitBall_le (hn : 0 < n) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (p : M)
    (hRic : ∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1) :
    riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g 1 (riemannianBallOf g p 1)) ≤
      ENNReal.ofReal (radiusTwoVolumeUpper n) := by
  have hd : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hR : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) := by
    rw [hd, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, one_pow, mul_one]
    exact fun x v => ricciLower_of_hilbertSchmidt_bound g hRic x (mem_univ x) v
  have hB := riemannianVolumeMeasure_ball_le_exponential g hg p (q := 1) (R := 2)
    (by norm_num) (by norm_num) hR
  rw [hd] at hB
  rw [radiusTwoVolumeUpper, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply (measure_mono ?_).trans hB
  rintro y ⟨x, hx, hy⟩
  change riemannianEDistOf g p x < ENNReal.ofReal 1 at hx
  change riemannianEDistOf g x y < ENNReal.ofReal 1 at hy
  exact (riemannianEDistOf_triangle g p x y).trans_lt
    ((ENNReal.add_lt_add hx hy).trans_eq (by norm_num))

omit [SigmaCompactSpace M] in
theorem HasEinsteinConstantOn.abs_le_of_ricciBound (hn : 0 < n)
    {g : SmoothRiemannianMetric (𝓡 n) M} {U : Set M} {c N : ℝ} (h : HasEinsteinConstantOn g U c)
    {p : M} (hp : p ∈ U) (hRic : Real.sqrt (normSq0S g p 2 (metricRicciAt g p)) ≤ N) :
    |c| ≤ N := by
  rw [h.sqrt_normSq_ricci hp, finrank_euclideanSpace_fin] at hRic
  have hdim : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_sqrt.mpr hdim)).trans hRic

end Manifold

/-- For arbitrary positive dimension a uniform harmonic-radius tube constant gives the original
curvature regularity-scale tube constant on every complete Einstein manifold. -/
theorem exists_einstein_regularityScale_tube_of_ellipticHarmonicRadius
    (hn : 0 < n) {m L s A : ℝ} (hm : 0 < m) (hL : 0 < L) (hs : 0 ≤ s) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M) (c : ℝ),
      HasEinsteinConstantOn g univ c →
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      (∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | ellipticHarmonicRadius g m L x ≤ ENNReal.ofReal r})) ≤
          ENNReal.ofReal A * ENNReal.ofReal (r ^ s)) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | regularityScale g x ≤ r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r ^ s) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simpa using hn.ne'⟩
  obtain ⟨b, hb, hb1, H⟩ := exists_regularityScale_ge_ellipticHarmonicRadius.{u} (n := n)
    hm hL ((n : ℝ) - 1)
  let K := max A (radiusTwoVolumeUpper n) * b⁻¹ ^ s
  have hk : 0 ≤ K :=
    mul_nonneg (hA.trans (le_max_left ..)) (Real.rpow_nonneg (inv_nonneg.mpr hb.le) _)
  refine ⟨K + 1, by linarith, ?_⟩
  intro M _ _ _ _ _ g hg p c hE hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hT r hr hr1
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g p 1
  let ρ := ellipticHarmonicRadius g m L
  have hc : |c| ≤ (n : ℝ) - 1 := hE.abs_le_of_ricciBound hn (mem_univ p) (hRic p)
  have hcomp (x : M) : cappedInteriorRadius ρ b⁻¹ x ≤ ENNReal.ofReal (regularityScale g x) := by
    have hab := H g x 1 c zero_lt_one le_rfl (hE.mono (subset_univ _)) (by simpa using hc)
    simpa only [cappedInteriorRadius, ENNReal.ofReal_inv_of_pos hb, div_eq_mul_inv, inv_inv,
      ENNReal.ofReal_one, mul_comm (ENNReal.ofReal b)] using hab
  have hsub : riemannianTube g r (U ∩ {x | regularityScale g x ≤ r}) ⊆ riemannianTube g r
      (U ∩ {x | cappedInteriorRadius ρ b⁻¹ x ≤ ENNReal.ofReal r}) := by
    rintro y ⟨x, ⟨hx, hxr⟩, hy⟩
    exact ⟨x, ⟨hx, (hcomp x).trans (ENNReal.ofReal_le_ofReal hxr)⟩, hy⟩
  have ht := tube_bound_cappedInteriorRadius g μ U ρ ((one_le_inv₀ hb).mpr hb1) hs
    (ENNReal.ofReal A) (ENNReal.ofReal (radiusTwoVolumeUpper n))
    (volume_unitTube_unitBall_le hn g hg p hRic) hT hr hr1
  apply ((measure_mono hsub).trans ht).trans
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (hA.trans (le_max_left ..))]
  exact ENNReal.ofReal_le_ofReal (by change K ≤ K + 1; linarith)

end DifferentialGeometry
