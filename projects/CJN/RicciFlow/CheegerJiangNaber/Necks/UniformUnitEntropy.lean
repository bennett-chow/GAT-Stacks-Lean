/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.UniformEntropyAverage
import RicciFlow.CheegerJiangNaber.Necks.SmoothNoncollapse

/-! Uniform actual neck entropy averages from unit-ball noncollapse. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
universe u

/-- The uniform entropy-average reduction with the actual unit-ball noncollapse
parameter. The all-scale lower bound is derived from this neck, so the setup
is produced after the neck; no simultaneous setup for all unit-volume necks
is claimed by this theorem. The buffered analytic existence input remains open. -/
theorem BufferedLocalEntropyVolumeComparisonTheorem.uniform_neck_average_of_unit_volume
    {n : ℕ} {v : ℝ}
    (h : BufferedLocalEntropyVolumeComparisonTheorem.{u} n
      (v / (2 * Real.exp ((n - 1 : ℕ) : ℝ)))) (hn : 0 < n) (hv : 0 < v) :
    ∃ Cerror : ℝ, 0 < Cerror ∧
    ∀ B : ℝ, 0 < B → ∀ τ : ℝ, 0 < τ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
    ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) ≤ δ₀ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ k : ℕ, k ≤ n → ∀ η : ℝ, ∀ N : NeckGeometry n k δ η p,
        RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
        HasAdmissibleNeckPackingBounds N B →
        (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
        ∃ A : LocalEntropySetup g p (δ : ℝ) (entropyCutoffConstant n),
          A.RegularOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
          A.DissipatesOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
          (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
            (∫⁻ x in N.centers ∩ ball p (15 / 8),
              N.admissibleDyadicEnergy (A.entropy n Cerror) x
                ∂neckPackingMeasure k N.centers N.radius) ≤ ENNReal.ofReal τ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  have hv' : 0 < v / (2 * Real.exp ((n - 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨Cerror, hCerror, hmain⟩ := h.uniform_neck_entropy_average hn hv'
  refine ⟨Cerror, hCerror, ?_⟩
  intro B hB τ hτ
  obtain ⟨d, hd, hdmax, hbound⟩ := hmain B hB τ hτ
  let q := v / (2 * unitModelVolumeUpper n)
  have hq : 0 < q := div_pos hv (mul_pos (by norm_num) (unitModelVolumeUpper_pos n))
  let δ₀ := min d (Real.sqrt q)
  have hδ₀ : 0 < δ₀ := lt_min hd (Real.sqrt_pos.mpr hq)
  refine ⟨δ₀, hδ₀, (min_le_left _ _).trans hdmax, ?_⟩
  intro δ hδ hδmax M _ _ _ _ _ _ _ g hg p
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol k hkn η N hRic hpack hsmall
  have hδd : (δ : ℝ) ≤ d := hδmax.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := by
    have hh := hδd.trans hdmax
    exact_mod_cast (show (δ : ℝ) ≤ 1 by linarith only [hh])
  have hδsq : (δ : ℝ) ^ 2 ≤ q := by
    have hh := hδmax.trans (min_le_right _ _)
    nlinarith only [sq_le_sq₀ δ.coe_nonneg (Real.sqrt_nonneg q) |>.mpr hh,
      Real.sq_sqrt hq.le]
  have hbase : (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1 :=
    (hsmall _).trans (by norm_num)
  have hvolAll := smooth_neck_noncollapse_to_curvature_scale (k := k) (δ := δ)
    (η := η) (p := p) (v := v) g hg hδ1 hv.le
  rw [finrank_euclideanSpace_fin] at hvolAll
  have hvolAll' := hvolAll hδsq N hRic hbase hvol
  have hRicδ : RicciBoundedBelow g (-((n : ℝ) - 1) * (δ : ℝ) ^ 2) := by
    apply hRic.mono
    have hN : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
    have hh := mul_le_mul_of_nonneg_left N.comparison_lower hN
    simpa only [mul_neg, neg_mul] using hh
  obtain ⟨A, hreg, hdiss, hall⟩ := hbound δ hδ hδd M g hg p hRicδ hvolAll'
  exact ⟨A, hreg, hdiss, hall k hkn η N hRic hpack hsmall⟩

end CheegerJiangNaber
