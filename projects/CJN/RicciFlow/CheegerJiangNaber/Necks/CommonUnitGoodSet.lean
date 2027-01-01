/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.UnitVolumeGoodSet
import RicciFlow.CheegerJiangNaber.Necks.CommonUnitEntropy

/-! The same actual entropy setup supplies energy good sets for every
qualifying small-radius neck on the fixed unit-noncollapsed geometry. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.BonnetMyers
universe u

/-- With one neck witnessing geometry-wide noncollapse, a single actual
kernel and cutoff produce the measurable energy sublevels and retained mass
for every qualifying neck. The same setup has the exact common buffer
regularity. This is the mass and entropy part of the good-set route; no
splitting or metric distortion conclusion is asserted. -/
theorem BufferedLocalEntropyVolumeComparisonTheorem.common_energyGoodSet_of_unit_volume
    {n : ℕ} {v : ℝ}
    (h : BufferedLocalEntropyVolumeComparisonTheorem.{u} n
      (v / (2 * Real.exp ((n - 1 : ℕ) : ℝ)))) (hn : 0 < n) (hv : 0 < v) :
    ∃ Cerror : ℝ, 0 < Cerror ∧
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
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
      (∃ (k : ℕ) (η : ℝ) (N : NeckGeometry n k δ η p),
        RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) ∧
        (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1) →
      ∃ A : LocalEntropySetup g p (δ : ℝ) (entropyCutoffConstant n),
        A.RegularOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
        A.DissipatesOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
        A.RegularOnBuffer n Cerror 2 2 ∧
        ∀ k : ℕ, k ≤ n → ∀ η : ℝ, ∀ N : NeckGeometry n k δ η p,
          RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
          HasAdmissibleNeckPackingBounds N B →
          (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
          N.energyGoodSet (A.entropy n Cerror) ε ⊆ N.centers ∩ ball p (15 / 8) ∧
          (∀ x ∈ N.energyGoodSet (A.entropy n Cerror) ε,
            N.admissibleDyadicEnergy (A.entropy n Cerror) x ≤ ENNReal.ofReal ε) ∧
          MeasurableSet (N.energyGoodSet (A.entropy n Cerror) ε) ∧
          neckPackingMeasure k N.centers N.radius
            ((N.centers ∩ ball p (15 / 8)) \
              N.energyGoodSet (A.entropy n Cerror) ε) ≤
            ENNReal.ofReal ε * neckPackingMeasure k N.centers N.radius
              (N.centers ∩ ball p (15 / 8)) ∧
          ENNReal.ofReal (1 - ε) * neckPackingMeasure k N.centers N.radius
            (N.centers ∩ ball p (15 / 8)) ≤
            neckPackingMeasure k N.centers N.radius
              (N.energyGoodSet (A.entropy n Cerror) ε) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨Cerror, hCerror, hmain⟩ := h.common_neck_average_of_unit_volume hn hv
  refine ⟨Cerror, hCerror, ?_⟩
  intro B hB ε hε
  obtain ⟨δ₀, hδ₀, hδ₀max, hbound⟩ := hmain B hB (ε * ε) (mul_pos hε hε)
  refine ⟨δ₀, hδ₀, hδ₀max, ?_⟩
  intro δ hδ hδmax M _ _ _ _ _ _ _ g hg p
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hneck
  obtain ⟨A, hreg, hdiss, hreg2, hall⟩ :=
    hbound δ hδ hδmax M g hg p hvol hneck
  refine ⟨A, hreg, hdiss, hreg2, ?_⟩
  intro k hkn η N hRic hpack hsmall
  have havg := hall k hkn η N hRic hpack hsmall
  have hδsmall : δ ≤ 1 / 4 := by exact_mod_cast hδmax.trans hδ₀max
  have hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1 := by
    exact_mod_cast (hsmall ⟨p, N.base_mem⟩).trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
  have hmass := smooth_energyGoodSet_mass_of_entropy_average g hg hδ hδsmall
    hε hε.le N hpack hbase A hreg havg
  exact ⟨fun _ hx => hx.1, fun _ hx => hx.2, hmass⟩

end CheegerJiangNaber
