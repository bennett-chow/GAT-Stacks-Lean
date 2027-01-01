/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.EntropyFubiniFromComparison
import RicciFlow.CheegerJiangNaber.Necks.EntropyErrorSmall
import RicciFlow.CheegerJiangNaber.Necks.PackingConstantLower

/-! Uniform parameter choices for the actual neck entropy average.
The buffered analytic existence theorem is an explicit open input. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.BonnetMyers
universe u

/-- Conditional uniform small-energy estimate with the required quantifier
order: correction constant before packing and error parameters; positive neck
threshold before geometry; one actual entropy setup before every rank and neck.
The volume parameter is explicitly the all-scale noncollapse constant. -/
theorem BufferedLocalEntropyVolumeComparisonTheorem.uniform_neck_entropy_average
    {n : ℕ} {v : ℝ} (h : BufferedLocalEntropyVolumeComparisonTheorem.{u} n v)
    (hn : 0 < n) (hv : 0 < v) :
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
      RicciBoundedBelow g (-((n : ℝ) - 1) * (δ : ℝ) ^ 2) →
      (∀ r : ℝ, 0 < r → r ≤ (δ : ℝ)⁻¹ →
        v * r ^ n ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p r)) →
      ∃ A : LocalEntropySetup g p (δ : ℝ) (entropyCutoffConstant n),
        A.RegularOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
        A.DissipatesOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
        ∀ k : ℕ, k ≤ n → ∀ η : ℝ, ∀ N : NeckGeometry n k δ η p,
          RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
          HasAdmissibleNeckPackingBounds N B →
          (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
          (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
            (∫⁻ x in N.centers ∩ ball p (15 / 8),
              N.admissibleDyadicEnergy (A.entropy n Cerror) x
                ∂neckPackingMeasure k N.centers N.radius) ≤ ENNReal.ofReal τ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨Cerror, hCerror, analyticThreshold, hthreshold, hexists⟩ := h hn hv
  refine ⟨Cerror, hCerror, ?_⟩
  intro B hB τ hτ
  let C := neckEntropyAverageConstant n * B ^ 4
  have hC : 0 < C := mul_pos (neckEntropyAverageConstant_pos n) (pow_pos hB _)
  obtain ⟨ε, hε, d, hd, hdmax, hsmallError⟩ :=
    exists_neckEntropyComparisonError_le n v (div_pos hτ hC)
  let δ₀ := min d (analyticThreshold ε / 4)
  have hδ₀ : 0 < δ₀ := lt_min hd (div_pos (hthreshold ε hε).1 (by norm_num))
  have hδ₀max : δ₀ ≤ 1 / 4 := (min_le_left _ _).trans hdmax
  refine ⟨δ₀, hδ₀, hδ₀max, ?_⟩
  intro δ hδ hδmax M _ _ _ _ _ _ _ g hg p
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic hvol
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδsmallR : (δ : ℝ) ≤ 1 / 4 := hδmax.trans hδ₀max
  have hδsmall : δ ≤ 1 / 4 := by exact_mod_cast hδsmallR
  have hσ : 4 * (δ : ℝ) ≤ analyticThreshold ε := by
    have hh := hδmax.trans (min_le_right d (analyticThreshold ε / 4))
    linarith only [hh]
  have herr : C * neckEntropyComparisonError n v δ ε ≤ τ := by
    have hh := hsmallError δ δ.coe_nonneg (hδmax.trans (min_le_left _ _))
    have he := (le_div_iff₀ hC).mp hh
    simpa only [mul_comm] using he
  obtain ⟨A, hregular, hdiss, hcompare⟩ :=
    hexists δ hδR M g p hg hRic hvol
  refine ⟨A, hregular, hdiss, ?_⟩
  intro k hkn η N hRicN hpack hsmall
  have hRicNat : RicciBoundedBelow g (((n - 1 : ℕ) : ℝ) * N.comparisonCurvature) := by
    simpa only [Nat.cast_sub hn, Nat.cast_one] using hRicN
  have hcomp := hcompare ε hε (4 * (δ : ℝ)) (by linarith only [hδR]) hσ
    N.comparisonCurvature N.comparison_lower N.comparison_nonpos hRicNat
  have hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1 := by
    have hh := (hsmall ⟨p, N.base_mem⟩).trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
    exact_mod_cast hh
  have hB1 : 1 ≤ B := hpack.one_le_of_base_radius_le hbase
  have hmain := smooth_average_entropyEnergy_of_buffered_comparison (k := k) (δ := δ)
    (η := η) (p := p) (v := v) (B := B) (Ccut := entropyCutoffConstant n)
    (Cerror := Cerror) (ε := ε) g hg
  rw [finrank_euclideanSpace_fin] at hmain
  have hh := hmain hkn hδ hδsmall hv hB1
    (hvol (δ : ℝ)⁻¹ (inv_pos.mpr hδR) le_rfl) N hRicN hpack hsmall
    A hregular hdiss hcomp
  apply hh.trans
  rw [← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal herr

end CheegerJiangNaber
