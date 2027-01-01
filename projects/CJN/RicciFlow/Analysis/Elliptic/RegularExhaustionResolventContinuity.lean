/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionResolventIdentities
import RicciFlow.Analysis.Elliptic.DirichletResolventContinuity
import RicciFlow.MeasureTheory.Function.RegularSublevelL2Projection

/-!
# The initial-value limit of the canonical exhaustion resolvent

Nested-domain variational comparison passes to the canonical resolvent pairing.
The zero-parameter domain limit is the actual L² range projection. Exhaustion
of these projections and the quadratic contraction estimate prove that the
canonical resolvent converges strongly to the identity.
-/

noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Topology.Morse
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
variable (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- A compact domain resolvent pairing is bounded above by the canonical exhaustion pairing. -/
theorem sublevelAmbientResolvent_pairing_le
    (τ : ℝ) (hτ : 0 < τ) (F : L2) :
    inner ℝ (sublevelAmbientResolvent I f a hf hreg g hD τ hτ F) F ≤
      inner ℝ (regularExhaustionResolvent I g τ hτ F) F := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  have hmono : Monotone (fun n => {x : M | D.function n x < D.level n}) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    exact D.nested n (show D.function n x ≤ D.level n from hx.le)
  obtain ⟨N, hN⟩ := hD.elim_directed_cover (fun n => {x : M | D.function n x < D.level n})
    (fun n => isOpen_lt (D.smooth n).continuous continuous_const)
    (fun x _ => by obtain ⟨n, hn⟩ := D.exhaustive x; exact mem_iUnion.mpr ⟨n, hn⟩)
    hmono.directed_le
  have hlim := (tendsto_regularExhaustionResolvent I g D τ hτ F).inner
    (𝕜 := ℝ) (tendsto_const_nhds : Tendsto (fun _ : ℕ => F) atTop (𝓝 F))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  have he := sublevelAmbientResolvent_comparison I f a hf hreg g hD
    (D.function n) (D.level n) (D.smooth n) (D.regular n) (D.compact n)
    (hN.trans (hmono hn)) τ hτ F
  dsimp only at he
  rw [inner_sub_left] at he
  linarith [sq_nonneg ‖sublevelAmbientResolvent I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) τ hτ F -
      sublevelAmbientResolvent I f a hf hreg g hD τ hτ F‖]

/-- The ambient domain resolvent tends to its actual zero-extension range projection. -/
theorem tendsto_sublevelAmbientResolvent_zero (F : L2) :
    let E := sublevelL2ZeroExtend I f a hf hreg g
    Tendsto (fun τ : {τ : ℝ // 0 < τ} => sublevelAmbientResolvent I f a hf hreg g hD τ.1 τ.2 F)
      (comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 (E (E.toContinuousLinearMap.adjoint F))) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  have h := tendsto_weightedResolventDirichletL2_zero
    (sublevelMetric I g f a hf hreg) (E.toContinuousLinearMap.adjoint F)
  exact (E.continuous.tendsto _).comp h

set_option maxHeartbeats 600000 in
-- The double-limit estimate normalizes nested L² and manifold instance terms;
-- profiling the default-budget failure confirmed reduction cost in this declaration.
/-- The canonical exhaustion resolvent tends strongly to the identity at parameter zero. -/
theorem tendsto_regularExhaustionResolvent_zero (F : L2) :
    Tendsto (fun τ : {τ : ℝ // 0 < τ} => regularExhaustionResolvent I g τ.1 τ.2 F)
      (comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 F) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  have hproj := (tendsto_sublevelL2Projection I g D F).inner
    (𝕜 := ℝ) (tendsto_const_nhds : Tendsto (fun _ : ℕ => F) atTop (𝓝 F))
  rw [real_inner_self_eq_norm_sq] at hproj
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hproj) (ε ^ 2 / 4) (by positivity))
  have hnear := hN N le_rfl
  let E := sublevelL2ZeroExtend I (D.function N) (D.level N) (D.smooth N) (D.regular N) g
  change dist (inner ℝ (E (E.toContinuousLinearMap.adjoint F)) F) (‖F‖ ^ 2) < ε ^ 2 / 4 at hnear
  have htime := (tendsto_sublevelAmbientResolvent_zero I
    (D.function N) (D.level N) (D.smooth N) (D.regular N) g (D.compact N) F).inner
    (𝕜 := ℝ) (tendsto_const_nhds : Tendsto (fun _ : {τ : ℝ // 0 < τ} => F)
      (comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 F))
  filter_upwards [(Metric.tendsto_nhds.mp htime) (ε ^ 2 / 4) (by positivity)] with τ hτ
  have hc := sublevelAmbientResolvent_pairing_le I
    (D.function N) (D.level N) (D.smooth N) (D.regular N) g (D.compact N) τ.1 τ.2 F
  have hq := regularExhaustionResolvent_quadratic I g τ.1 τ.2 F
  have he := norm_sub_sq_real (regularExhaustionResolvent I g τ.1 τ.2 F) F
  rw [Real.dist_eq] at hnear hτ
  have hnear' := (abs_sub_lt_iff.mp hnear).2
  have hτ' := (abs_sub_lt_iff.mp hτ).2
  change inner ℝ (E (E.toContinuousLinearMap.adjoint F)) F -
    inner ℝ (sublevelAmbientResolvent I (D.function N) (D.level N) (D.smooth N)
      (D.regular N) g (D.compact N) τ.1 τ.2 F) F < ε ^ 2 / 4 at hτ'
  rw [dist_eq_norm]
  nlinarith only [hnear', hτ', hc, hq, he, hε]
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
