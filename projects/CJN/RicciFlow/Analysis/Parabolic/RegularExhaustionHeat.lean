/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.DirichletUniformEulerApproximation
import RicciFlow.Analysis.Parabolic.DirichletHeatPositivity
import RicciFlow.Analysis.Parabolic.SpectralSemigroupSymmetry
import RicciFlow.Analysis.Elliptic.RegularExhaustionResolventIdentities
import RicciFlow.Analysis.FunctionalAnalysis.IsometricConjugation
import RicciFlow.Analysis.FunctionalAnalysis.UniformStrongApproximation

/-!
# Positive-time heat evolution from regular domain exhaustion

The actual Dirichlet heat operators, transported by L² zero extension and its
adjoint, converge strongly along every regular exhaustion to the same operator.
The canonical resolvent Euler powers converge to it in operator norm. The limit
is a nonnegative, symmetric contraction and satisfies the positive-time semigroup
law. Continuity at time zero and a pointwise complete kernel are not asserted here.
-/

noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
variable (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The actual domain heat operator transported to ambient L² by zero extension. -/
def sublevelAmbientHeat (t : ℝ) : L2 →L[ℝ] L2 := by
  letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
  letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  exact (sublevelL2ZeroExtend I f a hf hreg g).conjOperator
    (dirichletHeatSemigroup (sublevelMetric I g f a hf hreg) t)

/-- The ambiently transported domain heat operator is a contraction. -/
theorem sublevelAmbientHeat_norm_le (t : ℝ) :
    ‖sublevelAmbientHeat I f a hf hreg g hD t‖ ≤ 1 := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  change ‖(sublevelL2ZeroExtend I f a hf hreg g).conjOperator _‖ ≤ 1
  rw [LinearIsometry.norm_map]
  rw [dirichletHeatSemigroup_apply]
  exact abstractSpectralSemigroup_opNorm_le_one _
    (fun i => dirichletLaplacianEigenvalue_nonneg i) t

/-- The uniform Euler error is preserved exactly by zero-extension transport. -/
theorem sublevelAmbientHeat_dyadicEuler_bound
    (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hcoeff : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - Real.dyadicEulerCoeff j x| ≤ ε)
    (t : ℝ) (ht : 0 < t) :
    ‖sublevelAmbientHeat I f a hf hreg g hD t -
      sublevelAmbientResolvent I f a hf hreg g hD (t / (2 : ℝ) ^ j) (by positivity) ^
        (2 ^ j)‖ ≤ ε := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let R := weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg)
    (t / (2 : ℝ) ^ j) (by positivity)
  let S := dirichletHeatSemigroup (sublevelMetric I g f a hf hreg) t
  change ‖E.conjOperator S - E.conjOperator R ^ (2 ^ j)‖ ≤ ε
  rw [← E.conjOperator_pow R (2 ^ j) (by positivity),
    ← map_sub, LinearIsometry.norm_map]
  exact dirichlet_dyadicEuler_bound _ j ε hε hcoeff t ht

omit f a hf hreg hD in
private theorem exists_heat_limit
    (D : RegularSublevelExhaustion (M := M) I) (t : ℝ) (ht : 0 < t) :
    ∃ S : L2 →L[ℝ] L2,
      Tendsto (fun j => regularExhaustionResolvent I g (t / (2 : ℝ) ^ j)
        (by positivity) ^ (2 ^ j)) atTop (𝓝 S) ∧
      ∀ F, Tendsto (fun n => sublevelAmbientHeat I (D.function n) (D.level n)
        (D.smooth n) (D.regular n) g (D.compact n) t F) atTop (𝓝 (S F)) := by
  let A := fun n => sublevelAmbientHeat I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) t
  let B := fun j n => sublevelAmbientResolvent I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) (t / (2 : ℝ) ^ j) (by positivity) ^ (2 ^ j)
  let T := fun j => regularExhaustionResolvent I g (t / (2 : ℝ) ^ j)
    (by positivity) ^ (2 ^ j)
  apply ContinuousLinearMap.exists_limit_of_uniform_strong_approximation A B T
  · intro j F
    apply ContinuousLinearMap.tendsto_pow_apply_of_uniform_bound _ _ 1
    · intro n
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro V
      simpa only [one_mul] using sublevelAmbientResolvent_norm_le I
        (D.function n) (D.level n) (D.smooth n) (D.regular n) g (D.compact n)
        (t / (2 : ℝ) ^ j) (by positivity) V
    · exact tendsto_regularExhaustionResolvent I g D (t / (2 : ℝ) ^ j) (by positivity)
  · intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp Real.tendstoUniformlyOn_dyadicEulerCoeff)
      ε hε] with j hj
    intro n
    exact sublevelAmbientHeat_dyadicEuler_bound I
      (D.function n) (D.level n) (D.smooth n) (D.regular n) g (D.compact n) j ε hε.le
      (fun x hx => by simpa only [Real.dist_eq] using (hj x hx).le) t ht

omit f a hf hreg hD in
/-- A unique positive-time operator is obtained from every regular exhaustion
and canonical Euler powers. -/
theorem exists_unique_regularExhaustionHeat (t : ℝ) (ht : 0 < t) :
    ∃! S : L2 →L[ℝ] L2, ‖S‖ ≤ 1 ∧
      Tendsto (fun j => regularExhaustionResolvent I g (t / (2 : ℝ) ^ j)
        (by positivity) ^ (2 ^ j)) atTop (𝓝 S) ∧
      ∀ (D : RegularSublevelExhaustion (M := M) I) F,
        Tendsto (fun n => sublevelAmbientHeat I (D.function n) (D.level n)
          (D.smooth n) (D.regular n) g (D.compact n) t F) atTop (𝓝 (S F)) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  obtain ⟨S, hEuler, hS⟩ := exists_heat_limit I g D t ht
  refine ⟨S, ⟨?_, hEuler, ?_⟩, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    apply le_of_tendsto (hS F).norm
    exact Eventually.of_forall fun n =>
      (sublevelAmbientHeat I (D.function n) (D.level n)
        (D.smooth n) (D.regular n) g (D.compact n) t).le_of_opNorm_le
        (sublevelAmbientHeat_norm_le I (D.function n) (D.level n)
          (D.smooth n) (D.regular n) g (D.compact n) t) F
  · intro K F
    obtain ⟨U, hU, hUK⟩ := exists_heat_limit I g K t ht
    rw [tendsto_nhds_unique hU hEuler] at hUK
    exact hUK F
  · intro U hU
    exact tendsto_nhds_unique hU.2.1 hEuler


omit f a hf hreg hD in
/-- The canonical positive-time L² heat operator obtained by regular domain exhaustion. -/
def regularExhaustionHeat (t : ℝ) (ht : 0 < t) : L2 →L[ℝ] L2 :=
  (exists_unique_regularExhaustionHeat I g t ht).choose

omit f a hf hreg hD in
/-- The positive-time exhaustion heat operator is a contraction. -/
theorem regularExhaustionHeat_norm_le (t : ℝ) (ht : 0 < t) :
    ‖regularExhaustionHeat I g t ht‖ ≤ 1 :=
  (exists_unique_regularExhaustionHeat I g t ht).choose_spec.1.1

omit f a hf hreg hD in
/-- Canonical resolvent Euler powers converge to heat evolution in operator norm. -/
theorem tendsto_regularExhaustionHeat_euler (t : ℝ) (ht : 0 < t) :
    Tendsto (fun j => regularExhaustionResolvent I g (t / (2 : ℝ) ^ j)
      (by positivity) ^ (2 ^ j)) atTop (𝓝 (regularExhaustionHeat I g t ht)) :=
  (exists_unique_regularExhaustionHeat I g t ht).choose_spec.1.2.1

omit f a hf hreg hD in
/-- Every regular exhaustion converges strongly to the same positive-time heat operator. -/
theorem tendsto_regularExhaustionHeat
    (D : RegularSublevelExhaustion (M := M) I) (t : ℝ) (ht : 0 < t) (F : L2) :
    Tendsto (fun n => sublevelAmbientHeat I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) t F) atTop
      (𝓝 (regularExhaustionHeat I g t ht F)) :=
  (exists_unique_regularExhaustionHeat I g t ht).choose_spec.1.2.2 D F

/-- Zero-extended domain heat evolution preserves almost-everywhere nonnegativity. -/
theorem sublevelAmbientHeat_nonneg (t : ℝ) (ht : 0 ≤ t) (F : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ sublevelAmbientHeat I f a hf hreg g hD t F x := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  apply sublevelL2ZeroExtend_nonneg I f a hf hreg g
  apply dirichletHeatSemigroup_nonneg _ ht
  exact sublevelL2ZeroExtend_adjoint_nonneg I f a hf hreg g F hF

omit f a hf hreg hD in
/-- The canonical positive-time heat operator preserves almost-everywhere nonnegativity. -/
theorem regularExhaustionHeat_nonneg (t : ℝ) (ht : 0 < t) (F : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ regularExhaustionHeat I g t ht F x := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  apply (Lp.coeFn_nonneg _).mpr
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_regularExhaustionHeat I g D t ht F)
  intro n
  exact (Lp.coeFn_nonneg _).mp (sublevelAmbientHeat_nonneg I
    (D.function n) (D.level n) (D.smooth n) (D.regular n) g (D.compact n) t ht.le F hF)

/-- Zero-extension transport preserves the domain heat semigroup law. -/
theorem sublevelAmbientHeat_add (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    sublevelAmbientHeat I f a hf hreg g hD (t + s) =
      (sublevelAmbientHeat I f a hf hreg g hD t).comp
        (sublevelAmbientHeat I f a hf hreg g hD s) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let S := dirichletHeatSemigroup (sublevelMetric I g f a hf hreg)
  change E.conjOperator (S (t + s)) =
    (E.conjOperator (S t)).comp (E.conjOperator (S s))
  rw [S.apply_add t s ht hs]
  exact E.conjOperator_mul (S t) (S s)

omit f a hf hreg hD in
/-- The canonical exhaustion heat operators satisfy the positive-time semigroup law. -/
theorem regularExhaustionHeat_add (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    regularExhaustionHeat I g (t + s) (add_pos ht hs) =
      (regularExhaustionHeat I g t ht).comp
        (regularExhaustionHeat I g s hs) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  apply ContinuousLinearMap.ext
  intro F
  have hc := ContinuousLinearMap.tendsto_apply_of_uniform_bound
    (fun n => sublevelAmbientHeat I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) t)
    (regularExhaustionHeat I g t ht) 1
    (fun n => sublevelAmbientHeat_norm_le I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) t)
    (tendsto_regularExhaustionHeat I g D t ht)
    (tendsto_regularExhaustionHeat I g D s hs F)
  have he : (fun n => sublevelAmbientHeat I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) t
      (sublevelAmbientHeat I (D.function n) (D.level n)
        (D.smooth n) (D.regular n) g (D.compact n) s F)) =
      (fun n => sublevelAmbientHeat I (D.function n) (D.level n)
        (D.smooth n) (D.regular n) g (D.compact n) (t + s) F) := by
    funext n
    rw [sublevelAmbientHeat_add I _ _ _ _ g _ t s ht.le hs.le]
    rfl
  rw [he] at hc
  exact tendsto_nhds_unique
    (tendsto_regularExhaustionHeat I g D (t + s) (add_pos ht hs) F) hc

/-- The transported domain heat operator is symmetric for the ambient L² pairing. -/
theorem sublevelAmbientHeat_inner (t : ℝ) (F G : L2) :
    inner ℝ (sublevelAmbientHeat I f a hf hreg g hD t F) G =
      inner ℝ F (sublevelAmbientHeat I f a hf hreg g hD t G) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap
  let S := dirichletHeatSemigroup (sublevelMetric I g f a hf hreg) t
  change inner ℝ (E (S (E.adjoint F))) G = inner ℝ F (E (S (E.adjoint G)))
  rw [← E.adjoint_inner_right, ← E.adjoint_inner_left]
  exact abstractSpectralSemigroup_inner _
    (fun i => dirichletLaplacianEigenvalue_nonneg i) t _ _

omit f a hf hreg hD in
/-- The exhaustion heat operator is symmetric for the ambient L² pairing. -/
theorem regularExhaustionHeat_inner (t : ℝ) (ht : 0 < t) (F G : L2) :
    inner ℝ (regularExhaustionHeat I g t ht F) G =
      inner ℝ F (regularExhaustionHeat I g t ht G) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  have hF := (tendsto_regularExhaustionHeat I g D t ht F).inner (𝕜 := ℝ)
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => G) atTop (𝓝 G))
  have hG := (tendsto_const_nhds : Tendsto (fun _ : ℕ => F) atTop (𝓝 F)).inner (𝕜 := ℝ)
    (tendsto_regularExhaustionHeat I g D t ht G)
  apply tendsto_nhds_unique hF
  convert hG using 1
  funext n
  exact sublevelAmbientHeat_inner I (D.function n) (D.level n)
    (D.smooth n) (D.regular n) g (D.compact n) t F G

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
