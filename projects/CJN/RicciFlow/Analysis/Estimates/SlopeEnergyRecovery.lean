/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MeasuredSlopeRecovery
import RicciFlow.Analysis.Estimates.UpperSlopeApproximation
import RicciFlow.Analysis.Estimates.SlowDiagonal

/-! Recovery with the actual local asymptotic-slope energy upper bound.
Continuous slope majorants, transferred local patches and a slow diagonal
construct compact Lipschitz source functions on the original sequence and
maps. Scalar L2 errors vanish, scalar norms converge, and gradient energies
have limsup at most the squared-slope integral. An energy liminf, singular
quadraticity and identification of varying weak gradients are separate. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual compact source recovery with energy limsup bounded by the integral
of the local asymptotic slope, on the original sequence of measured maps. -/
theorem exists_measured_recovery_with_asymptoticSlope_energy
    (M : ℕ → Type*) [∀ n, MetricSpace (M n)] [∀ n, ProperSpace (M n)]
    [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (hmetric : ∀ n (x y : M n), edist x y = riemannianEDistOf (g n) x y)
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {t b B R : ℝ} (hR : 0 < R) (htb : t < b) (hbB : b < B) (hBR : B < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, Metric.closedBall (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ n (x y : Metric.closedBall (o n) R),
      |dist (F n x) (F n y) - dist (x : M n) y| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    (φ : Y →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hsupp : tsupport φ ⊆ Metric.closedBall z t)
    :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val ≪
      riemannianVolumeMeasure I (M n) (g n)) →
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    ∃ (K : ℕ → ℝ≥0) (u : ∀ n, M n → ℝ),
      (∀ n, LipschitzWith (K n) (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
      (∀ n, tsupport (u n) ⊆ Metric.ball (o n) R) ∧
      (∀ n x, |u n x| ≤ ‖φ‖) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => (u n x - φ (F n x)) ^ 2)
        (σ n : Measure (Metric.closedBall (o n) R))) ∧
      Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, (u n x - φ (F n x)) ^ 2
        ∂(σ n : Measure (Metric.closedBall (o n) R))) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => u n x ^ 2)
        (σ n : Measure (Metric.closedBall (o n) R))) ∧
      Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, u n x ^ 2
        ∂(σ n : Measure (Metric.closedBall (o n) R))) atTop
          (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => normGradSqFun (g n) (u n) x)
        (σ n : Measure (Metric.closedBall (o n) R))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (u n) x
          ∂(σ n : Measure (Metric.closedBall (o n) R))) ≤
            (∫ y, (asymptoticLipschitz φ y).toReal ^ 2 ∂(ν : Measure Y)) + ε := by
  classical
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ hσ hFm ν hweak
  obtain ⟨A, _, hAb, _, hAlim, _⟩ :=
    Metric.exists_asymptoticLipschitz_majorants (ν : Measure Y) hφ
  let η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hηpos (j : ℕ) : 0 < η j := by dsimp only [η]; positivity
  have hηone (j : ℕ) : η j ≤ 1 := by
    dsimp only [η]
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith only [hj]
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Q : ℕ → ℝ := fun j => ∫ y, (A j y + η j) ^ 2 ∂(ν : Measure Y)
  let J : ℝ := ∫ y, (asymptoticLipschitz φ y).toReal ^ 2 ∂(ν : Measure Y)
  have hQlim : Tendsto Q atTop (𝓝 J) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : Y => ((L : ℝ) + 1) ^ 2)
    · intro j
      exact (((A j).continuous.add_const (η j)).aestronglyMeasurable).pow 2
    · exact integrable_const _
    · intro j
      apply Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have ha0 : 0 ≤ A j y := ENNReal.toReal_nonneg.trans (hAb j y).1
      exact (sq_le_sq₀ (add_nonneg ha0 (hηpos j).le) (by positivity)).mpr
        (add_le_add (hAb j y).2 (hηone j))
    · apply Eventually.of_forall
      intro y
      have ht : Tendsto (fun j => A j y + η j) atTop
          (𝓝 ((asymptoticLipschitz φ y).toReal)) := by
        simpa only [add_zero] using (hAlim y).add hηlim
      exact ht.pow 2
  have hrows (j : ℕ) := exists_measured_recovery_of_slope_majorant
    M g hmetric o z hR htb hbB hBR δ hδ hδlim F hbase hdist hdense φ hφ hsupp
    (A j) (fun y => (hAb j y).1) (hηpos j) σ hσ hFm ν hweak
  choose K v hv hvc hvs hvB herrorInt herrorLim hnormInt hnormLim henergyInt henergy using hrows
  let e (j n : ℕ) : ℝ := ∫ x : Metric.closedBall (o n) R, (v j n x - φ (F n x)) ^ 2
    ∂(σ n : Measure (Metric.closedBall (o n) R))
  let w (j n : ℕ) : ℝ := ∫ x : Metric.closedBall (o n) R, v j n x ^ 2
    ∂(σ n : Measure (Metric.closedBall (o n) R))
  let Egrad (j n : ℕ) : ℝ := ∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (v j n) x
    ∂(σ n : Measure (Metric.closedBall (o n) R))
  let W : ℝ := ∫ y, φ y ^ 2 ∂(ν : Measure Y)
  have hp (j : ℕ) : ∀ᶠ n in atTop,
      e j n ≤ η j ∧ |w j n - W| ≤ η j ∧ Egrad j n ≤ Q j + η j := by
    have he := (herrorLim j).eventually (gt_mem_nhds (hηpos j))
    have hn : ∀ᶠ n in atTop, |w j n - W| < η j := by
      have hh := (Metric.tendsto_nhds.mp (hnormLim j)) (η j) (hηpos j)
      simpa only [Real.dist_eq] using hh
    filter_upwards [he, hn, henergy j (η j) (hηpos j)] with n he' hn' hE'
    exact ⟨he'.le, hn'.le, hE'⟩
  obtain ⟨k, _, hktop, hkprop⟩ := Filter.exists_slow_diagonal_of_eventually hp
  let u (n : ℕ) := v (k n) n
  have herror : Tendsto (fun n => e (k n) n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (fun _ => sq_nonneg _))
      (hkprop.mono fun _ h => h.1) (hηlim.comp hktop)
  have hnorm : Tendsto (fun n => w (k n) n) atTop (𝓝 W) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by
        filter_upwards [hkprop] with n hn
        change |w (k n) n - W| ≤ η (k n)
        exact hn.2.1)
      (hηlim.comp hktop)
  refine ⟨fun n => K (k n), u, fun n => hv (k n) n, fun n => hvc (k n) n,
    fun n => hvs (k n) n, fun n => hvB (k n) n, fun n => herrorInt (k n) n, herror,
    fun n => hnormInt (k n) n, hnorm, fun n => henergyInt (k n) n, ?_⟩
  intro ε hε
  have hupper : Tendsto (fun n => Q (k n) + η (k n)) atTop (𝓝 J) := by
    change Tendsto ((fun j => Q j + η j) ∘ k) atTop (𝓝 J)
    simpa only [add_zero] using (hQlim.add hηlim).comp hktop
  filter_upwards [hkprop, hupper.eventually (gt_mem_nhds (lt_add_of_pos_right J hε))]
    with n hn hbound
  exact hn.2.2.trans hbound.le

end RicciFlow.Analysis.Estimates
