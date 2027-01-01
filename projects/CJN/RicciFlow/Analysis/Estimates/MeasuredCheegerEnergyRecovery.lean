/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.BufferedSmoothSlopeRecovery
import RicciFlow.Analysis.Sobolev.BufferedCheegerGraphRecovery
import RicciFlow.Analysis.Estimates.FiniteMeasureRecoveryDiagonal

/-! Smooth measured recovery on the full finite Cheeger-energy domain of a
nonzero limit observation. A fixed buffer localizes actual Lipschitz energy
recovery; transferred local patches and localized H1 smoothing produce smooth
source rows. A slow diagonal of actual graph laws preserves the original maps,
scalar squared norms and the gradient-energy upper bound. Energy lower bounds
and identification of varying weak gradients remain separate. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every finite Cheeger-energy class on the smaller observation has actual
smooth source recovery in the larger support buffer. Its scalar graph laws and
squared norms converge and its gradient energy has the sharp recovery upper bound. -/
theorem exists_measured_smooth_cheegerEnergy_recovery
    (M : ℕ → Type*) [∀ n, MetricSpace (M n)] [∀ n, ProperSpace (M n)]
    [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n))
    (hmetric : ∀ n (x y : M n), edist x y = riemannianEDistOf (g n) x y)
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (z : Y)
    {a t b B R : ℝ} (hR : 0 < R) (hat : a < t) (htb : t < b) (hbB : b < B) (hBR : B < R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, Metric.closedBall (o n) R → Y)
    (hbase : ∀ n, F n ⟨o n, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ n (x y : Metric.closedBall (o n) R),
      |dist (F n x) (F n y) - dist (x : M n) y| ≤ δ n)
    (hdense : ∀ n y, y ∈ Metric.ball z R → ∃ x, dist (F n x) y ≤ δ n)
    :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (Metric.closedBall (o n) R)) (c : ℕ → ℝ≥0)
      (V : ∀ n, Set (M n)),
    (∀ n, (σ n : Measure (Metric.closedBall (o n) R)).map Subtype.val =
      c n • (riemannianVolumeMeasure I (M n) (g n)).restrict (V n)) →
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y), ν ≠ 0 →
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (∀ᵐ y ∂(ν : Measure Y), y ∈ Metric.ball z a) →
    ∀ u : Lp ℝ 2 (ν : Measure Y), cheegerEnergy (ν : Measure Y) u ≠ (⊤ : ℝ≥0∞) →
    ∃ (v : Y → ℝ) (_ : Measurable v) (_ : (u : Y → ℝ) =ᵐ[(ν : Measure Y)] v)
      (w : ∀ n, M n → ℝ),
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      (∀ n, tsupport (w n) ⊆ Metric.ball (o n) R) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => w n x ^ 2) (σ n : Measure _)) ∧
      Tendsto (fun n => ∫ x : Metric.closedBall (o n) R, w n x ^ 2 ∂(σ n : Measure _))
        atTop (𝓝 (‖u‖ ^ 2)) ∧
      (∀ n, Integrable (fun x : Metric.closedBall (o n) R => normGradSqFun (g n) (w n) x)
        (σ n : Measure _)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop,
        (∫ x : Metric.closedBall (o n) R, normGradSqFun (g n) (w n) x ∂(σ n : Measure _)) ≤
          2 * (cheegerEnergy (ν : Measure Y) u).toReal + ε) ∧
      Tendsto (fun n => (σ n).map (fun x => (F n x, w n x))) atTop
        (𝓝 (ν.map (fun y => (y, v y)))) := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  let : Nonempty Y := ⟨z⟩
  dsimp only
  intro σ c V hσ hFm ν hν hweak hcarry u hu
  obtain ⟨v, hvm, huv, φ, L, hφ, hφc, hφs, _, hgraph, hnorm, henergy⟩ :=
    Sobolev.exists_buffered_cheeger_graph_recovery z hat ν hcarry u hu
  have hrows (j : ℕ) := exists_buffered_smooth_recovery_with_asymptoticSlope_energy
    M g hmetric o z hR htb hbB hBR δ hδ hδlim F hbase hdist hdense
    (φ j) (hφ j) (hφs j) σ c V hσ hFm ν hweak
  choose S hS hSc hSs hei he hSi hSlim hEi hElim using hrows
  have hSm (j n : ℕ) : Measurable (fun x : Metric.closedBall (o n) R => S j n x) :=
    ((hS j n).continuous.comp continuous_subtype_val).measurable
  have hSMem (j n : ℕ) : MemLp (fun x : Metric.closedBall (o n) R => S j n x) 2
      (σ n : Measure _) :=
    (memLp_two_iff_integrable_sq (hSm j n).aestronglyMeasurable).mpr (hSi j n)
  let α (j n : ℕ) := (σ n).map (fun x => (F n x, S j n x))
  let β (j : ℕ) := ν.map (fun y => (y, φ j y))
  let γ := ν.map (fun y => (y, v y))
  have hrow (j : ℕ) : Tendsto (α j) atTop (𝓝 (β j)) :=
    tendsto_graph_of_scalar_sq_error σ F hFm ν hweak (φ j)
      (fun n x => S j n x) (hSm j) (hSMem j) (he j)
  have hmap_ne (f : Y → ℝ) (hf : Measurable f) : ν.map (fun y => (y, f y)) ≠ 0 := by
    intro hz
    have hm : (ν.map (fun y => (y, f y))).mass = ν.mass := by
      change (ν.map (fun y => (y, f y))) univ = ν univ
      simpa only [id_eq, preimage_univ] using
        (FiniteMeasure.map_apply ν (measurable_id.prodMk hf) MeasurableSet.univ)
    apply (ν.mass_nonzero_iff.mpr hν)
    rw [← hm, hz]
    rfl
  let η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hη (j : ℕ) : 0 < η j := by dsimp only [η]; positivity
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (j n : ℕ) := ∫ x : Metric.closedBall (o n) R, S j n x ^ 2 ∂(σ n : Measure _)
  let W (j : ℕ) := ∫ y, φ j y ^ 2 ∂(ν : Measure Y)
  let Egrad (j n : ℕ) := ∫ x : Metric.closedBall (o n) R,
    normGradSqFun (g n) (S j n) x ∂(σ n : Measure _)
  let J (j : ℕ) := ∫ y, (asymptoticLipschitz (φ j) y).toReal ^ 2 ∂(ν : Measure Y)
  have hp (j : ℕ) : ∀ᶠ n in atTop,
      |A j n - W j| ≤ η j ∧ Egrad j n ≤ J j + η j := by
    have hn : ∀ᶠ n in atTop, |A j n - W j| < η j := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hSlim j) (η j) (hη j)
    filter_upwards [hn, hElim j (η j) (hη j)] with n hn hEn
    exact ⟨hn.le, hEn⟩
  obtain ⟨k, _, hktop, hkp, hlim⟩ := exists_slow_diagonal_finiteMeasure α β γ
    (fun j => hmap_ne (φ j) (φ j).continuous.measurable) (hmap_ne v hvm) hrow hgraph hp
  have hnormlim : Tendsto (fun n => A (k n) n) atTop (𝓝 (‖u‖ ^ 2)) := by
    have hd : Tendsto (fun n => A (k n) n - W (k n)) atTop (𝓝 (0 : ℝ)) := by
      apply squeeze_zero_norm' (hkp.mono fun n hn => ?_) (hηlim.comp hktop)
      exact hn.1
    have hw : Tendsto (fun n => W (k n)) atTop (𝓝 (‖u‖ ^ 2)) := hnorm.comp hktop
    simpa only [sub_add_cancel, zero_add] using hd.add hw
  refine ⟨v, hvm, huv, fun n => S (k n) n, fun n => hS (k n) n,
    fun n => hSc (k n) n, fun n => hSs (k n) n, fun n => hSi (k n) n,
    hnormlim, fun n => hEi (k n) n, ?_, hlim⟩
  intro ε hε
  have hupper : Tendsto (fun n => J (k n) + η (k n)) atTop
      (𝓝 (2 * (cheegerEnergy (ν : Measure Y) u).toReal)) := by
    change Tendsto ((fun j => J j + η j) ∘ k) atTop _
    simpa only [add_zero] using (henergy.add hηlim).comp hktop
  filter_upwards [hkp, hupper.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with n hn hbound
  exact hn.2.trans hbound.le

end RicciFlow.Analysis.Estimates
