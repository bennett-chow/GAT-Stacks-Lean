import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.ChartTolerance
import RicciFlow.CheegerNaber2015.FourManifold.NeckTheorem.Scale
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Noncollapse

/-! # Uniform lower harmonic radius on the annuli around disjoint body seeds -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The pinching tolerance and the curvature parameter in the model volume may differ. This
separation preserves the volume hypothesis when zooming into a dyadic ball. -/
theorem exists_harmonic_chart_of_small_fixed_window_parameters {v t b : ℝ}
    (hv : 0 < v) (ht : 0 < t) (hb : b < 4) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
      [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M) (κ : ℝ),
      0 ≤ κ → κ ≤ δ →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * κ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g κ p 4 - logVolumeRatio g κ p (1 / 4)| ≤ δ →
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
  choose M top ch sm sep sepT sig conn g hg p κ hk hkδ hRic hvol hdrop x hx₁ hx₂ hfail using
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
  have hpin : Tendsto (fun i => logVolumeRatio (g i) (κ i) (p i) 4 -
      logVolumeRatio (g i) (κ i) (p i) (1/4)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => by simpa only [Real.norm_eq_abs] using hdrop i) hd₀
  obtain ⟨i,hi⟩ := (H M g hg p κ hk (squeeze_zero hk hkδ hd₀) hRic hvol hpin).exists
  exact hfail i (hi (x i) (hx₁ i) (hx₂ i))

/-- Every selected good scale controls the native harmonic coordinates on the full annulus
required for the buffer of its marked outer cut. All constants precede the scale choice. -/
theorem exists_elliptic_charts_on_body_seed_annuli {v t b : ℝ}
    (hv : 0 < v) (ht : 0 < t) (hb : b < 4) :
    ∃ r > (0:ℝ), ∃ η > (0:ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g) (p : M) (κ s : ℝ), 0 ≤ κ → κ ≤ η → 0 < s → s ≤ 1 →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*κ) →
      HasFourVolumeLowerBound g v → annularVolumeDrop g κ p s ≤ η →
      ∀ x : M, t*s ≤ (riemannianEDistOf g x p).toReal →
        (riemannianEDistOf g x p).toReal ≤ b*s → HasEllipticChart g (1/2) 2 x (r*s) := by
  obtain ⟨r,hr,η,hη,_,H⟩ := exists_harmonic_chart_of_small_fixed_window_parameters hv ht hb
  refine ⟨r,hr,η,hη,?_⟩
  intro M _ _ _ _ _ _ _ g hg p κ s hk hkη hs hs₁ hRic hV hdrop x hx hx'
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let d := s^2*κ
  have hd : 0 ≤ d := mul_nonneg (sq_nonneg s) hk
  have hdη : d ≤ η := (mul_le_of_le_one_left hk (pow_le_one₀ hs.le hs₁)).trans hkη
  have hcur z : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*d := by
    dsimp only [G]; rw [metricRicci_norm_scale,inv_pow,inv_inv]
    dsimp only [d]; linarith [mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg s)]
  have hvol := hV.blowup hs hs₁ p 1 zero_lt_one le_rfl
  have hvol' : ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M G (riemannianBallOf G p 1) :=
    (ENNReal.ofReal_le_ofReal (by simpa [G,Measure.real] using hvol)).trans ENNReal.ofReal_toReal_le
  have hp := (annularVolumeDrop_blowup g p (by simp) hs hk).le.trans hdrop
  have hc := H M G (hg.scaleMetric _ _) p d hd hdη hcur hvol'
    (by simpa only [G,d,annularVolumeDrop,mul_one,one_div] using hp)
  have hy : (riemannianEDistOf G x p).toReal = (riemannianEDistOf g x p).toReal / s := by
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le), div_eq_inv_mul]
  have hh := hc x (show t ≤ (riemannianEDistOf G x p).toReal by
    rwa [hy,le_div_iff₀ hs]) (show (riemannianEDistOf G x p).toReal ≤ b by rwa [hy,div_le_iff₀ hs])
  have he : scaleMetric (s^2) (sq_pos_of_pos hs) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z u w
    simp only [G,scaleMetric_inner]; field_simp
  simpa only [he,mul_comm s r] using hh.scaleMetric s hs

end DifferentialGeometry.FourManifold
