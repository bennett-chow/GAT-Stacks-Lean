import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.AnnularCharts

/-! # A finite fixed-window tolerance for harmonic regularity on the original annulus -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The finite-parameter annular regularity implication with the exact two logarithmic
volume ratios of Theorem 8.6. The threshold and chart radius are chosen before the manifold. -/
theorem exists_harmonic_chart_tolerance_of_fixed_window {v t b : ℝ}
    (hv : 0 < v) (ht : 0 < t) (hb : b < 4) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
      [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g δ p 4 - logVolumeRatio g δ p (1 / 4)| ≤ δ →
      letI := Manifold.metrizableSpace (𝓡 4) M
      letI := g.toPseudoMetricSpace
      ∀ x : M, t ≤ dist x p → dist x p ≤ b → HasEllipticChart g (1 / 2) 2 x r := by
  classical
  obtain ⟨r,hr,H⟩ := exists_uniform_annular_chart_radius_of_fixed_window hv ht hb
  refine ⟨r,hr,?_⟩
  by_contra! hbad
  let d (i : ℕ) := 1/((i:ℝ)+1)
  have hd i : 0 < d i := by dsimp [d]; positivity
  have hd₁ i : d i ≤ 1 := by
    dsimp [d]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd₀ : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose M top ch sm sep sepT sig conn g hg p hRic hvol hdrop x hx₁ hx₂ hfail using
    fun i => hbad (d i) (hd i) (hd₁ i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace E (M i) := ch
  let : ∀ i, IsManifold (𝓡 4) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 4) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  have hpin : Tendsto (fun i => logVolumeRatio (g i) (d i) (p i) 4 -
      logVolumeRatio (g i) (d i) (p i) (1/4)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => by simpa only [Real.norm_eq_abs] using hdrop i) hd₀
  obtain ⟨i,hi⟩ := (H M g hg p d (fun i => (hd i).le) hd₀ hRic hvol hpin).exists
  exact hfail i (hi (x i) (hx₁ i) (hx₂ i))

end DifferentialGeometry.FourManifold
