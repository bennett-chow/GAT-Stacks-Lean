/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.VolumeComparisonContract
import RicciFlow.Analysis.Estimates.LogDifference
import RicciFlow.Geometry.Comparison.VolumeRatioLowerBound

/-! A quantitative conditional consumer of the shared-witness entropy-volume
contract, with the positive volume floor and its numerical loss explicit. -/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.VolumeComparison RicciFlow.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- Use the same actual entropy at both times. The output retains the exact
`2ε + volume_difference/c` budget, so neither a ratio lower bound nor the
logarithmic loss can disappear in a subsequent neck argument. -/
theorem LocalEntropySetup.ComparesVolumeOnBuffer.entropy_drop_le
    {A : LocalEntropySetup g p δ Ccut} {n : ℕ} {Cerror ε K R T : ℝ}
    (h : A.ComparesVolumeOnBuffer n Cerror ε K R T) {x : M}
    (hx : x ∈ riemannianBallOf g p R) {a b c : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) T) (hb : b ∈ Ioc (0 : ℝ) T)
    (ha10 : a ≤ 10) (hb10 : b ≤ 10)
    (hpa : |(smoothVolumeRatio g K x (Real.sqrt a * δ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt a * δ)).toReal| ≤ δ)
    (hpb : |(smoothVolumeRatio g K x (Real.sqrt b * δ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt b * δ)).toReal| ≤ δ)
    (hc : 0 < c)
    (hca : c ≤ (smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt a)).toReal)
    (hcb : c ≤ (smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt b)).toReal) :
    |A.entropy n Cerror a x - A.entropy n Cerror b x| ≤ 2 * ε +
      |(smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt a)).toReal -
        (smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt b)).toReal| / c := by
  have he := abs_sub_le_of_log_approximations hc hca hcb
    (h x hx a ha ha10 hpa) (h x hx b hb hb10 hpb)
  linarith only [he]

variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- At the printed center/time range, actual curvature-scale noncollapse
supplies the ratio floor in the entropy-drop estimate. Only the two almost-cone
pinching hypotheses and the open comparison property remain analytic inputs. -/
theorem LocalEntropySetup.ComparesVolumeOnBuffer.entropy_drop_le_of_noncollapse
    {A : LocalEntropySetup g p δ Ccut} {Cerror ε K v : ℝ}
    (h : A.ComparesVolumeOnBuffer (Module.finrank ℝ E) Cerror ε K
      (δ⁻¹ / 2) ((δ⁻¹) ^ 2))
    (hg : RiemannianMetricComplete g) (hδ : 0 < δ) (hv : 0 < v)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (Integral.Measure.riemannianVolumeMeasure I M g).real
        (riemannianBallOf g p δ⁻¹))
    {x : M} (hx : x ∈ riemannianBallOf g p (δ⁻¹ / 2)) {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) ((δ⁻¹) ^ 2))
    (hb : b ∈ Ioc (0 : ℝ) ((δ⁻¹) ^ 2)) (ha10 : a ≤ 10) (hb10 : b ≤ 10)
    (hpa : |(smoothVolumeRatio g K x (Real.sqrt a * δ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt a * δ)).toReal| ≤ δ)
    (hpb : |(smoothVolumeRatio g K x (Real.sqrt b * δ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt b * δ)).toReal| ≤ δ) :
    |A.entropy (Module.finrank ℝ E) Cerror a x -
      A.entropy (Module.finrank ℝ E) Cerror b x| ≤ 2 * ε +
      |(smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt a)).toReal -
        (smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt b)).toReal| /
          (v / modelVolume (-1) (Module.finrank ℝ E) 2) := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hmodel : 0 < modelVolume (-1) (Module.finrank ℝ E) 2 :=
    modelVolume_pos hn (by norm_num) ⟨by norm_num, by norm_num⟩
  have hR : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hdist : riemannianEDistOf g x p ≤ ENNReal.ofReal δ⁻¹ := by
    rw [riemannianEDistOf_comm g]
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (by linarith : δ⁻¹ / 2 ≤ δ⁻¹))
  have hfloor {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) ((δ⁻¹) ^ 2)) :
      v / modelVolume (-1) (Module.finrank ℝ E) 2 ≤
        (smoothVolumeRatio g (-(δ ^ 2)) x (Real.sqrt t)).toReal := by
    have hsr : Real.sqrt t ≤ δ⁻¹ := by
      simpa only [Real.sqrt_sq hR.le] using Real.sqrt_le_sqrt ht.2
    exact smoothVolumeRatio_lower_of_curvature_scale_noncollapse g hg hδ hRic p x
      hdist hvol (Real.sqrt_pos.mpr ht.1) (by linarith)
  exact h.entropy_drop_le hx ha hb ha10 hb10 hpa hpb
    (div_pos hv hmodel) (hfloor ha) (hfloor hb)

end CheegerJiangNaber
