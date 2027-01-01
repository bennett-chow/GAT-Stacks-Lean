/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.RadialConnected.Collar

/-! One small annulus in every noncollapsed four-ball lies inside a connected collar. -/
noncomputable section
open Set Manifold MeasureTheory Metric Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Integral.Measure Tensor0SBundle
local notation "V₄" => EuclideanSpace ℝ (Fin 4)

/-- A positive lower scale, uniform over the manifolds, suffices to connect an entire
smaller centered annulus within a uniformly bounded punctured band. -/
theorem exists_uniform_connected_collar_scale {v A : ℝ} (hv : 0 < v) (hA : 0 < A) :
    ∃ b > (0 : ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V₄ M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      let d (x : M) := (riemannianEDistOf g x p).toReal
      ∃ s : ℝ, b ≤ s ∧ s ≤ A ∧ ∃ K : Set M, IsConnected K ∧
        {x | 7 * s / 8 ≤ d x ∧ d x ≤ 9 * s / 8} ⊆ K ∧ K ⊆ {x | s / 4 ≤ d x ∧ d x ≤ 3 * s} := by
  obtain ⟨_,_,H⟩ := exists_C1_roundShell_embeddings_of_pinched_volume_window hv
  obtain ⟨L,η,t,hL,hη,ht,hh⟩ := H (1 / 2) 2 (by norm_num) (by norm_num) (1 / 16) (by norm_num)
  have hLp := zero_lt_one.trans_le hL
  let s := min A (min 1 (min t L⁻¹))
  have hs : 0 < s := lt_min hA (lt_min zero_lt_one (lt_min ht (inv_pos.mpr hLp)))
  have hsA : s ≤ A := min_le_left ..
  have hs₁ : s ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hst : s ≤ t := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hsL : s ≤ L⁻¹ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let C := Real.log (modelVolume (-1) 4 2 / v)
  obtain ⟨b,hb,W⟩ := exists_good_multiplicative_window (C := C) hs hL hη
  refine ⟨b,hb,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ V₄) := ⟨by simp⟩
  intro p hvol
  have hx : p ∈ riemannianBallOf g p 1 := by
    change riemannianEDistOf g p p < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]; norm_num
  have hlower : RicciBoundedBelow g (((Module.finrank ℝ V₄ - 1 : ℕ) : ℝ) * (-1)) :=
    by simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic
  have htwo : L * s ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hsL hLp.le
    rw [mul_inv_cancel₀ hLp.ne'] at h
    linarith
  have hC := logVolumeRatio_le_log_model_div_noncollapse g hg zero_le_one hv hlower p hvol hx
    (mul_pos hLp hs) htwo
  obtain ⟨r,hbr,hrs,hr⟩ := W (logVolumeRatio g 1 p) (by simpa [C] using hC)
    (fun z hz => logVolumeRatio_nonneg g hg zero_le_one hlower p hz)
  have hrp := hb.trans_le hbr
  obtain ⟨Q,_,e,he⟩ := hh M g hg hRic p hvol p hx r hrp (hrs.trans hst) hr
  obtain ⟨K,hK,hin,hout⟩ := exists_connected_collar_of_scaled_mark g p hrp
    he.toIsMarkedRoundShellApproximation
  exact ⟨r,hbr,hrs.trans hsA,K,hK,hin,hout⟩

end DifferentialGeometry.FourManifold
