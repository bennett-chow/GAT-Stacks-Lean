/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RegularSublevelGlobalH1
import RicciFlow.Analysis.Elliptic.RegularExhaustionLaplacian
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertBoundedGraphClosure

/-!
# Finite energy of the actual exhaustion resolvent and generator domain

The compact-domain unit resolvents have uniform H¹ bounds after actual zero
extension. A bounded Hilbert graph limit retains a global H¹ witness for their
strong L² exhaustion limit. Consequently every element of the canonical
strong generator domain has an actual global H¹ representative, with a bound
in terms of its scalar value minus its generator.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
variable (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

private theorem weightedUnitResolvent_norm_le
    {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N]
    [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ N] [T2Space N] [CompactSpace N]
    (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) N)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) N q)) :
    ‖weightedResolventDirichlet q 1 zero_lt_one F‖ ≤ ‖F‖ := by
  let u := weightedResolventDirichlet q 1 zero_lt_one F
  have hu := weightedResolventDirichlet_bilin_eq q 1 zero_lt_one F u
  rw [dirichletResolventBilin_apply, one_mul, sub_self, zero_mul, add_zero,
    real_inner_self_eq_norm_sq] at hu
  have hi := real_inner_le_norm (H1ComplDirichletToLp q u) F
  have hb := mul_le_mul_of_nonneg_right (norm_H1ComplDirichletToLp_apply_le q u) (norm_nonneg F)
  change ‖u‖ ^ 2 = _ at hu
  change ‖u‖ ≤ ‖F‖
  nlinarith [norm_nonneg u, norm_nonneg F]

def sublevelGlobalH1Resolvent :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorH1Compl g 0 0 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let q := sublevelMetric I g f a hf hreg
  let E := (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap
  exact (sublevelDirichletGlobalH1 I f a hf hreg g hD).toContinuousLinearMap.comp
    ((weightedResolventDirichlet q 1 zero_lt_one).comp E.adjoint)

theorem sublevelGlobalH1Resolvent_scalarLp
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    tensorH1ScalarLpNoncompact g (sublevelGlobalH1Resolvent I f a hf hreg g hD F) =
      sublevelAmbientResolvent I f a hf hreg g hD 1 zero_lt_one F := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  exact sublevelDirichletGlobalH1_scalarLp I f a hf hreg g hD _

theorem sublevelGlobalH1Resolvent_norm
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖sublevelGlobalH1Resolvent I f a hf hreg g hD F‖ ≤ ‖F‖ := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let q := sublevelMetric I g f a hf hreg
  change ‖sublevelDirichletGlobalH1 I f a hf hreg g hD
    (weightedResolventDirichlet q 1 zero_lt_one (E.toContinuousLinearMap.adjoint F))‖ ≤ ‖F‖
  rw [(sublevelDirichletGlobalH1 I f a hf hreg g hD).norm_map]
  have hE : ‖E.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp only [LinearIsometry.coe_toContinuousLinearMap, E.norm_map, one_mul, le_refl]
  have hEA : ‖E.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hE
  exact (weightedUnitResolvent_norm_le q _).trans
    ((E.toContinuousLinearMap.adjoint.le_opNorm F).trans
      ((mul_le_mul_of_nonneg_right hEA (norm_nonneg F)).trans_eq (one_mul ‖F‖)))

theorem regularExhaustionUnitResolvent_exists_H1
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ∃ u : TensorH1Compl g 0 0,
      tensorH1ScalarLpNoncompact g u = regularExhaustionResolvent I g 1 zero_lt_one F ∧
      ‖u‖ ≤ ‖F‖ := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  let u (n : ℕ) := sublevelGlobalH1Resolvent I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) F
  have hn (n : ℕ) : ‖u n‖ ≤ ‖F‖ :=
    sublevelGlobalH1Resolvent_norm I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) F
  have hlim : Tendsto (fun n => tensorH1ScalarLpNoncompact g (u n)) atTop
      (𝓝 (regularExhaustionResolvent I g 1 zero_lt_one F)) := by
    have heq (n : ℕ) := sublevelGlobalH1Resolvent_scalarLp I (D.function n)
      (D.level n) (D.smooth n) (D.regular n) g (D.compact n) F
    simp_rw [show ∀ n, tensorH1ScalarLpNoncompact g (u n) =
      sublevelAmbientResolvent I (D.function n) (D.level n) (D.smooth n)
        (D.regular n) g (D.compact n) 1 zero_lt_one F from heq]
    exact tendsto_regularExhaustionResolvent I g D 1 zero_lt_one F
  obtain ⟨w, hw, hn, _⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    (tensorH1ScalarLpNoncompact g) (0 : TensorH1Compl g 0 0 →L[ℝ] ℝ) u hn hlim
    (tendsto_const_nhds (x := (0 : ℝ))) (fun _ => by simp)
  exact ⟨w, hw, hn⟩

theorem regularExhaustionGenerator_exists_H1
    (u : (regularExhaustionGenerator I g).domain) :
    ∃ v : TensorH1Compl g 0 0, tensorH1ScalarLpNoncompact g v = u ∧
      ‖v‖ ≤ ‖(u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) - regularExhaustionGenerator I g u‖ := by
  have hR := regularExhaustionResolvent_oneSub_generator I g 1 zero_lt_one u
  rw [one_smul] at hR
  obtain ⟨v, hv, hn⟩ := regularExhaustionUnitResolvent_exists_H1 I g
    ((u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) - regularExhaustionGenerator I g u)
  exact ⟨v, hv.trans hR, hn⟩

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
