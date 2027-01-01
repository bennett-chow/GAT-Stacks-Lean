/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Stable
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Schedule
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Gauge

/-! Outward original shell charts with vanishing errors for both charts and transition gauges. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "AVR" => PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Original outward charts on every dyadic scale from a fixed starting radius.
The same error controls the raw metric and two derivatives of the transition correction. -/
structure OutwardEndCharts (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
    (Q : RoundSphereQuotient V 3) where
  s : ℕ → ℝ
  pos : ∀ i, 0 < s i
  double : ∀ i, s (i + 1) = 2 * s i
  δ : ℕ → ℝ
  small : ∀ i, 0 < δ i ∧ δ i ≤ 1 / 512
  vanishing : Tendsto δ atTop (𝓝 0)
  e : ℕ → PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞
  marked : ∀ i, IsMarkedC1RoundShellApproximation Q
    (scaleMetric ((s i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (pos i))) g) p (1 / 4) 3 (δ i) (e i)
  gauge : ∀ i, DyadicShellGauge Q Q (e (i + 1)) (e i) (δ i)

theorem exists_vanishing_outward_charts (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hflat : ∀ x, metricRicciAt g x = 0)
    (hV : 0 < AVR g p) : ∃ Q : RoundSphereQuotient.{0, 0} V 3,
      (AVR g p).toReal = (Nat.card Q.Γ : ℝ)⁻¹ ∧ Nonempty (OutwardEndCharts g p Q) := by
  classical
  obtain ⟨Q,hQ,H⟩ := exists_stable_round_model_at_infinity g hg p hflat hV
  let d (i : ℕ) := (1/2:ℝ)^i/512
  have hd i : 0 < d i := by dsimp [d]; positivity
  have hd' i : d i ≤ 1/512 := by
    have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := i)
    dsimp [d]; linarith
  have hlim : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).div_const 512
  choose ε hε hεδ heps using fun i => exists_dyadic_shell_gauge Q Q (hd i)
  obtain ⟨a,ha,ha₀,haε⟩ := exists_antitone_positive_minorant ε hε
  let r (i : ℕ) := (2:ℝ)^i
  have hr i : 0 < r i := by dsimp [r]; positivity
  have htop : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  choose t ht using fun j => eventually_atTop.mp (htop.eventually
    (H (a := 1/4) (b := 3) (by norm_num) (by norm_num) (by norm_num) (ha₀ j)))
  obtain ⟨b,L,hL,hLtop,hLt⟩ := exists_outward_accuracy_schedule t
  let s i := r (b+i)
  have hdouble (i : ℕ) : s (i+1) = 2*s i := by dsimp [s,r]; rw [← Nat.add_assoc,pow_succ]; ring
  choose e he using fun i => ((ht (L i) (b+i) (hLt i)) (hr _)).2
  have hG (i : ℕ) : Nonempty (DyadicShellGauge Q Q (e (i+1)) (e i) (d (L i))) := by
    apply heps (L i) M g p (s (i+1)) (hr _) _ _ rfl
      ((he (i+1)).mono ((ha (hL (Nat.le_succ i))).trans (haε _)))
    have hhalf : s (i+1)/2 = s i := by rw [hdouble]; ring
    simpa only [hhalf] using (he i).mono (haε _)
  exact ⟨Q,hQ,⟨⟨s,fun _ => hr _,hdouble,d ∘ L,fun i => ⟨hd _,hd' _⟩,hlim.comp hLtop,e,
    fun i => (he i).mono ((haε _).trans (hεδ _)),fun i => (hG i).some⟩⟩⟩

end DifferentialGeometry.FourManifold
