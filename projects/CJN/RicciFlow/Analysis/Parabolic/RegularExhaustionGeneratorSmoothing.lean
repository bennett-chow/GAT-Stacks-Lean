/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.DirichletHeatGeneratorBounds
import RicciFlow.Analysis.Parabolic.RegularExhaustionGeneratorResolvent
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertBoundedGraphClosure

/-!
# Positive-time regularization into the actual exhaustion generator domain

Uniform compact-domain estimates pass through strong exhaustion. A bounded
Hilbert graph limit places every positive-time heat value in the actual generator
domain with the same quantitative bound. Semigroup splitting then places it in
the ranges of all powers of the canonical unit resolvent.
-/
noncomputable section
open Manifold MeasureTheory Filter Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
section Ambient
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem sublevelResolventHeatDerivative_norm_le
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
    (hD : IsCompact (sublevel f a)) (σ : ℝ) (hσ : 0 < σ) (t : ℝ) (ht : 0 < t) :
    ‖σ⁻¹ • (sublevelAmbientResolvent I f a hf hreg g hD σ hσ *
        sublevelAmbientHeat I f a hf hreg g hD t -
      sublevelAmbientHeat I f a hf hreg g hD t)‖ ≤ 1 / (Real.exp 1 * t) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let q := sublevelMetric I g f a hf hreg
  let R := weightedResolventDirichletL2 q σ hσ
  let S := dirichletHeatSemigroup q t
  change ‖σ⁻¹ • (E.conjOperator R * E.conjOperator S - E.conjOperator S)‖ ≤ _
  rw [← E.conjOperator_mul, ← map_sub, ← map_smul, LinearIsometry.norm_map]
  exact dirichletResolventHeatDerivative_norm_le q σ hσ t ht

theorem regularExhaustionResolventHeatDerivative_norm_le
    (σ : ℝ) (hσ : 0 < σ) (t : ℝ) (ht : 0 < t) :
    ‖σ⁻¹ • (regularExhaustionResolvent I g σ hσ * regularExhaustionHeatSemigroup I g t -
      regularExhaustionHeatSemigroup I g t)‖ ≤ 1 / (Real.exp 1 * t) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  let R (n : ℕ) := sublevelAmbientResolvent I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) σ hσ
  let S (n : ℕ) := sublevelAmbientHeat I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) t
  have hR (n : ℕ) : ‖R n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    simpa only [one_mul] using sublevelAmbientResolvent_norm_le I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) σ hσ F
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro F
  have hS := tendsto_regularExhaustionHeatSemigroup I g D t ht.le F
  have hRS := ContinuousLinearMap.tendsto_apply_of_uniform_bound R
    (regularExhaustionResolvent I g σ hσ) 1 hR
    (tendsto_regularExhaustionResolvent I g D σ hσ) hS
  have hlim := (tendsto_const_nhds (x := σ⁻¹)).smul (hRS.sub hS)
  apply le_of_tendsto hlim.norm
  apply Eventually.of_forall
  intro n
  exact (σ⁻¹ • (R n * S n - S n)).le_of_opNorm_le
    (sublevelResolventHeatDerivative_norm_le I g (D.function n) (D.level n)
      (D.smooth n) (D.regular n) (D.compact n) σ hσ t ht) F

theorem regularExhaustionHeat_generator_regularization
    (t : ℝ) (ht : 0 < t) (F : L2) :
    ∃ u : (regularExhaustionGenerator I g).domain,
      (u : L2) = regularExhaustionHeatSemigroup I g t F ∧
      ‖regularExhaustionGenerator I g u‖ ≤ (1 / (Real.exp 1 * t)) * ‖F‖ := by
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let S := regularExhaustionHeatSemigroup I g
  let C := 1 / (Real.exp 1 * t)
  let σ : ℕ → {s : ℝ // 0 < s} := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let U (n : ℕ) := regularExhaustionResolvent I g (σ n).1 (σ n).2 (S t F)
  let V (n : ℕ) := (σ n).1⁻¹ • (U n - S t F)
  let Z (n : ℕ) := U n - V n
  have hRZ (n : ℕ) : R (Z n) = U n :=
    (ContinuousLinearMap.mem_oneSubInverse_graph R
      (regularExhaustionResolvent_injective I g 1 zero_lt_one) _).mp
        (regularExhaustionResolvent_mem_generator_graph I g (σ n).1 (σ n).2 (S t F))
  have hU (n : ℕ) : ‖U n‖ ≤ ‖F‖ := by
    have hb : ‖U n‖ ≤ ‖S t F‖ := by
      simpa only [one_mul] using
        ((regularExhaustionResolvent I g (σ n).1 (σ n).2).le_of_opNorm_le
          (regularExhaustionResolvent_norm_le I g (σ n).1 (σ n).2) (S t F))
    exact hb.trans (S.norm_apply_le ht.le F)
  have hV (n : ℕ) : ‖V n‖ ≤ C * ‖F‖ :=
    ((σ n).1⁻¹ • (regularExhaustionResolvent I g (σ n).1 (σ n).2 * S t - S t)).le_of_opNorm_le
      (regularExhaustionResolventHeatDerivative_norm_le I g (σ n).1 (σ n).2 t ht) F
  have hZ (n : ℕ) : ‖Z n‖ ≤ (1 + C) * ‖F‖ := by
    calc
      ‖Z n‖ ≤ ‖U n‖ + ‖V n‖ := norm_sub_le _ _
      _ ≤ ‖F‖ + C * ‖F‖ := add_le_add (hU n) (hV n)
      _ = (1 + C) * ‖F‖ := by ring
  have hσ : Tendsto σ atTop (comap Subtype.val (𝓝 (0 : ℝ))) :=
    tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => R (Z n)) atTop (𝓝 (S t F)) := by
    simp_rw [hRZ]
    exact (tendsto_regularExhaustionResolvent_zero I g (S t F)).comp hσ
  have hB (n : ℕ) : ‖(R - 1) (Z n)‖ ≤ C * ‖F‖ := by
    change ‖R (Z n) - Z n‖ ≤ _
    rw [hRZ]
    simpa only [Z, sub_sub_cancel] using hV n
  obtain ⟨w, hw, _, hBw⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    R (R - 1) Z hZ hlim (tendsto_const_nhds (x := C * ‖F‖)) hB
  refine ⟨⟨R w, ⟨w, rfl⟩⟩, hw, ?_⟩
  rw [regularExhaustionGenerator_apply]
  exact hBw

theorem regularExhaustionHeat_commutes_unitResolvent (t : ℝ) (ht : 0 ≤ t) (F : L2) :
    regularExhaustionHeatSemigroup I g t (regularExhaustionResolvent I g 1 zero_lt_one F) =
      regularExhaustionResolvent I g 1 zero_lt_one (regularExhaustionHeatSemigroup I g t F) := by
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let S := regularExhaustionHeatSemigroup I g
  let u : (regularExhaustionGenerator I g).domain := ⟨R F, ⟨F, rfl⟩⟩
  have h := regularExhaustionHeat_generator_graph I g u t ht
  have hg := (ContinuousLinearMap.mem_oneSubInverse_graph R
    (regularExhaustionResolvent_injective I g 1 zero_lt_one) _).mp h
  change R (S t (R F) - S t (regularExhaustionGenerator I g u)) = S t (R F) at hg
  have hu : regularExhaustionGenerator I g u = R F - F := regularExhaustionGenerator_apply I g F
  rw [hu] at hg
  simp only [map_sub, sub_sub_cancel] at hg
  exact hg.symm

theorem regularExhaustionHeat_mem_all_resolvent_ranges
    (k : ℕ) (t : ℝ) (ht : 0 < t) (F : L2) :
    regularExhaustionHeatSemigroup I g t F ∈
      (regularExhaustionResolvent I g 1 zero_lt_one ^ k).range := by
  let R := regularExhaustionResolvent I g 1 zero_lt_one
  let S := regularExhaustionHeatSemigroup I g
  induction k generalizing t F with
  | zero => exact ⟨S t F, by change S t F = S t F; rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, _⟩ :=
      regularExhaustionHeat_generator_regularization I g (t / 2) (by positivity) F
    obtain ⟨V, hV⟩ := u.property
    have hmid : R V = S (t / 2) F := hV.trans hu
    obtain ⟨W, hW⟩ := ih (t / 2) (by positivity) V
    refine ⟨W, ?_⟩
    change (R ^ (k + 1)) W = S t F
    rw [pow_succ']
    change R ((R ^ k) W) = S t F
    change (R ^ k) W = S (t / 2) V at hW
    rw [hW, ← regularExhaustionHeat_commutes_unitResolvent I g (t / 2) (by positivity), hmid]
    have hs := congrArg (fun T => T F) (S.apply_add (t / 2) (t / 2) (by positivity) (by positivity))
    rw [show t / 2 + t / 2 = t by ring] at hs
    exact hs.symm
end Ambient
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
