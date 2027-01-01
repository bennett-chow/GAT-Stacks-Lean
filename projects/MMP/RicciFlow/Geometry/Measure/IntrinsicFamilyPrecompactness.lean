/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Measure.CompletedIntrinsicPacking
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.Sequences

/-!
# Uniform physical-volume families in Gromov--Hausdorff space

Uniform ball mass and total mass produce common covering caps. Uniform finite
metric diameter is retained separately when invoking the native GH criterion.
-/
noncomputable section
open Set Filter Manifold MeasureTheory GromovHausdorff
open scoped Topology Manifold ContDiff ENNReal Cardinal

namespace DifferentialGeometry.Geometry.Measure

/-- Uniform finite mass and ball lower bounds, together with a uniform metric
diameter, give compact GH closure and actual strictly monotone subsequential limits. -/
theorem gh_precompact_of_ball_volume_lower (A : Set GHSpace) {c N V D : ℝ}
    (hc : 0 < c) (hV : 0 ≤ V)
    (hdiam : ∀ p ∈ A, Metric.diam (univ : Set p.Rep) ≤ D)
    (hdata : ∀ p ∈ A,
      let : MeasurableSpace p.Rep := borel p.Rep
      ∃ ν : Measure p.Rep, ν univ ≤ ENNReal.ofReal V ∧
        ∀ (y : p.Rep) (r : ℝ), 0 < r → r ≤ 1 →
          ENNReal.ofReal (c * Real.rpow r N) ≤ ν (Metric.eball y (ENNReal.ofReal r))) :
    TotallyBounded A ∧ IsCompact (closure A) ∧
      ∀ x : ℕ → GHSpace, (∀ n, x n ∈ A) →
        ∃ p ∈ closure A, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p) := by
  classical
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose K hK using fun n : ℕ => exists_nat_ge (V / (c * Real.rpow (r n / 3) N))
  have hlim : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
    simpa [r] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  have htb : TotallyBounded A := by
    apply GromovHausdorff.totallyBounded (K := K) hlim hdiam
    intro p hp n
    let : MeasurableSpace p.Rep := borel p.Rep
    let : BorelSpace p.Rep := ⟨rfl⟩
    obtain ⟨ν, hmass, hlower⟩ := hdata p hp
    let : IsFiniteMeasure ν := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
    obtain ⟨F, hF, hbound⟩ := (packing_of_ball_volume_lower ν hc hlower).2.1
      (r n) (hr n) (hr1 n)
    have hcoef : 0 < c * Real.rpow (r n / 3) N :=
      mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
    have hcard : F.card ≤ K n := by
      have hreal : (F.card : ℝ) ≤ (K n : ℝ) :=
        ((le_div_iff₀ hcoef).mpr
          (hbound.trans (ENNReal.toReal_le_of_le_ofReal hV hmass))).trans (hK n)
      exact_mod_cast hreal
    refine ⟨↑F, ?_, ?_⟩
    · change Cardinal.mk F ≤ (K n : Cardinal)
      simpa only [Cardinal.mk_fintype, Fintype.card_coe] using
        (show (F.card : Cardinal) ≤ (K n : Cardinal) by exact_mod_cast hcard)
    · intro y _
      obtain ⟨z, hz, hyz⟩ := hF y
      refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
      have hyz' : dist y z ≤ r n := by
        rw [edist_dist] at hyz
        exact (ENNReal.ofReal_le_ofReal_iff (hr n).le).mp hyz
      exact hyz'.trans_lt (by linarith [hr n])
  have hcompact : IsCompact (closure A) := htb.closure.isCompact_of_isClosed isClosed_closure
  exact ⟨htb, hcompact, fun x hx => hcompact.tendsto_subseq
    (fun n => subset_closure (hx n))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual physical volumes and dense intrinsic-isometric markings supply the
uniform GH measure data; the diameter bound remains an independent input. -/
theorem intrinsic_family_precompact (A : Set GHSpace)
    (g : GHSpace → SmoothRiemannianMetric I M) {S q V D : ℝ}
    (hS : 0 < S) (hq : 1 < q) (hV : 0 ≤ V)
    (hmass : ∀ p ∈ A,
      (Integral.Measure.riemannianVolumeMeasure I M (g p)) univ ≤ ENNReal.ofReal V)
    (hrec : ∀ p ∈ A, ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 →
      Real.rpow ((Integral.Measure.riemannianVolumeMeasure I M (g p))
        {z | riemannianEDistOf (g p) x z < ENNReal.ofReal (r / 2)}).toReal (1 / q) ≤
        (5 * S / r ^ 2) * ((Integral.Measure.riemannianVolumeMeasure I M (g p))
          {z | riemannianEDistOf (g p) x z < ENNReal.ofReal r}).toReal)
    (ι : ∀ p : GHSpace, M → p.Rep)
    (hι : ∀ p ∈ A, Continuous (ι p)) (hdense : ∀ p ∈ A, DenseRange (ι p))
    (hdist : ∀ p ∈ A, ∀ x z : M, edist (ι p x) (ι p z) = riemannianEDistOf (g p) x z)
    (hdiam : ∀ p ∈ A, Metric.diam (univ : Set p.Rep) ≤ D) :
    TotallyBounded A ∧ IsCompact (closure A) ∧
      ∀ x : ℕ → GHSpace, (∀ n, x n ∈ A) →
        ∃ p ∈ closure A, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p) := by
  apply gh_precompact_of_ball_volume_lower (c := Real.rpow (5 * S) (-(q / (q - 1))) *
      Real.rpow 2 (-(2 * q / (q - 1) ^ 2))) (N := 2 * q / (q - 1)) A
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _))
    hV hdiam
  intro p hp
  let : MeasurableSpace p.Rep := borel p.Rep
  let : BorelSpace p.Rep := ⟨rfl⟩
  let μ := Integral.Measure.riemannianVolumeMeasure I M (g p)
  let : IsFiniteMeasure μ := ⟨(hmass p hp).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨_, htotal, hlower⟩ := intrinsic_pushforward_ball_volume_lower (g p) hS hq (hrec p hp)
    (ι p) (hι p hp) (hdense p hp) (hdist p hp)
  exact ⟨μ.map (ι p), htotal.le.trans (hmass p hp), hlower⟩

end DifferentialGeometry.Geometry.Measure
