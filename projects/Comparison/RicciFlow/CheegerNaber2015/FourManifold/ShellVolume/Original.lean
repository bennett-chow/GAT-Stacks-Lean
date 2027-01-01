/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellVolume.Density
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Cartesian
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.SmallAlignment

/-! The actual round model in a fixed-window limit carries its sharp original density mark. -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius Metric.SplitCone
  DifferentialGeometry.Geometry
local notation "V" => Coordinates 4
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- The original [1/4,4] pinching and a fixed-window round radial model give *one*
marked smooth shell subsequence, its sharp unit volume, its Bishop logarithm, and
the sharp order bound from noncollapse, all for that model's actual group. -/
theorem exists_measured_roundShell_subsequence_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b : Y) (R : RoundRadialModel b)
    {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) (hu : u < 4) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ _C : ExpandingPointedComparisons p b,
    (Nat.card R.quotient.Γ : ℝ) * v ≤ euclideanUnitBallVolume 4 ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ e : ∀ i, PartialDiffeomorph J (𝓡 4)
      (positiveRadius × R.quotient.Q) (M (σ i)) ∞,
      (∀ ε > 0, ∀ᶠ i in atTop,
        IsMarkedC1RoundShellApproximation R.quotient (g (σ i)) (p (σ i)) a u ε (e i)) ∧
      Tendsto (fun i => (riemannianVolumeMeasure (𝓡 4) (M (σ i)) (g (σ i))).real
        (riemannianBallOf (g (σ i)) (p (σ i)) 1)) atTop
          (𝓝 (euclideanUnitBallVolume 4/(Nat.card R.quotient.Γ : ℝ))) ∧
      Tendsto (fun i => logVolumeRatio (g (σ i)) (δ (σ i)) (p (σ i)) 1) atTop
        (𝓝 (Real.log (Nat.card R.quotient.Γ))) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C
  obtain ⟨σ,hσ,e,he⟩ := exists_cartesian_roundShell_subsequence_of_fixed_window g hg p hδ hδ₀
    hRic hv hvol hpin b R (lt_min ha (by norm_num : (0:ℝ) < 1/4))
    ((min_le_left ..).trans (hau.trans (le_max_left ..))) (max_lt hu (by norm_num : (3:ℝ) < 4)) C
  have hκ i : RicciBoundedBelow (g i) (-3*δ i) := by
    simpa [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le (g i) _ (hRic i)
  have HH := tendsto_volume_and_density_of_marked_fixed_window (fun i => M (σ i))
    (fun i => g (σ i)) (fun i => hg (σ i)) (fun i => p (σ i)) R.quotient (fun i => hδ _)
    (hδ₀.comp hσ.tendsto_atTop) (fun i => hκ _) (hpin.comp hσ.tendsto_atTop) (fun ε hε =>
    (he ε hε).mono fun i hi => ⟨e i,hi.restrict_band (min_le_right ..) (le_max_right ..)⟩)
  have hv' : v ≤ euclideanUnitBallVolume 4/(Nat.card R.quotient.Γ : ℝ) := by
    apply ge_of_tendsto HH.1 (.of_forall fun i => ?_)
    have hf := (riemannianBall_volume_ne_zero_ne_top (g (σ i)) (hg _) (p (σ i)) zero_lt_one).2
    simpa only [measureReal_def,ENNReal.toReal_ofReal hv.le] using
      ENNReal.toReal_mono hf (hvol (σ i))
  have hcard : 0 < (Nat.card R.quotient.Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := R.quotient.Γ)
  refine ⟨(mul_comm _ v).trans_le ((le_div_iff₀ hcard).mp hv'),σ,hσ,e,?_,HH⟩
  exact fun ε hε => (he ε hε).mono fun i hi => hi.restrict_band (min_le_left ..) (le_max_left ..)

end DifferentialGeometry.FourManifold
