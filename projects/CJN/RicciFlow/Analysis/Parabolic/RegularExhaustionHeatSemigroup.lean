/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionHeat
import RicciFlow.Analysis.Elliptic.RegularExhaustionResolventContinuity
import RicciFlow.Analysis.FunctionalAnalysis.ContractionSemigroupContinuity

/-!
# The strongly continuous heat semigroup from regular exhaustion

Uniform Euler approximation transfers the actual canonical-resolvent initial
value to the exhaustion heat operator. Extending by the identity at time zero
gives a bounded C₀ semigroup, with positivity, symmetry, and strong convergence
from every regular domain exhaustion at every nonnegative time.

This is an actual L² semigroup. A pointwise complete heat kernel and identification
with the local smooth Laplace equation require further results.
-/

noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The canonical heat operator retains the domain-independent uniform Euler error bound. -/
theorem regularExhaustionHeat_dyadicEuler_bound
    (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hcoeff : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - Real.dyadicEulerCoeff j x| ≤ ε)
    (t : ℝ) (ht : 0 < t) :
    ‖regularExhaustionHeat I g t ht -
      regularExhaustionResolvent I g (t / (2 : ℝ) ^ j) (by positivity) ^ (2 ^ j)‖ ≤ ε := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro F
  have hpow := ContinuousLinearMap.tendsto_pow_apply_of_uniform_bound
    (fun n => sublevelAmbientResolvent I (D.function n) (D.level n) (D.smooth n)
      (D.regular n) g (D.compact n) (t / (2 : ℝ) ^ j) (by positivity))
    (regularExhaustionResolvent I g (t / (2 : ℝ) ^ j) (by positivity)) 1
    (fun n => by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro V
      simpa only [one_mul] using sublevelAmbientResolvent_norm_le I (D.function n) (D.level n)
        (D.smooth n) (D.regular n) g (D.compact n) (t / (2 : ℝ) ^ j) (by positivity) V)
    (tendsto_regularExhaustionResolvent I g D (t / (2 : ℝ) ^ j) (by positivity)) (2 ^ j) F
  change ‖regularExhaustionHeat I g t ht F -
    (regularExhaustionResolvent I g (t / (2 : ℝ) ^ j) (by positivity) ^ (2 ^ j)) F‖ ≤ _
  apply le_of_tendsto ((tendsto_regularExhaustionHeat I g D t ht F).sub hpow).norm
  apply Eventually.of_forall
  intro n
  exact (sublevelAmbientHeat I (D.function n) (D.level n) (D.smooth n)
    (D.regular n) g (D.compact n) t -
      sublevelAmbientResolvent I (D.function n) (D.level n) (D.smooth n)
        (D.regular n) g (D.compact n) (t / (2 : ℝ) ^ j) (by positivity) ^ (2 ^ j)).le_of_opNorm_le
    (sublevelAmbientHeat_dyadicEuler_bound I (D.function n) (D.level n) (D.smooth n)
      (D.regular n) g (D.compact n) j ε hε hcoeff t ht) F

/-- The positive-time exhaustion heat operator has the strong L² initial-value limit. -/
theorem tendsto_regularExhaustionHeat_zero (F : L2) :
    Tendsto (fun t : {t : ℝ // 0 < t} => regularExhaustionHeat I g t.1 t.2 F)
      (comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 F) := by
  let l : Filter {t : ℝ // 0 < t} := comap Subtype.val (𝓝 (0 : ℝ))
  let B := fun j (t : {t : ℝ // 0 < t}) =>
    regularExhaustionResolvent I g (t.1 / (2 : ℝ) ^ j) (div_pos t.2 (by positivity)) ^ (2 ^ j)
  have hBT (j : ℕ) : Tendsto (fun t => B j t F) l (𝓝 F) := by
    let p : {t : ℝ // 0 < t} → {t : ℝ // 0 < t} := fun t =>
      ⟨t.1 / (2 : ℝ) ^ j, div_pos t.2 (by positivity)⟩
    have hp : Tendsto p l l := by
      apply tendsto_comap_iff.mpr
      change Tendsto (fun t : {t : ℝ // 0 < t} => t.1 / (2 : ℝ) ^ j) l (𝓝 0)
      simpa only [zero_div] using
        (tendsto_comap : Tendsto (Subtype.val : {t : ℝ // 0 < t} → ℝ) l (𝓝 0)).div_const
          ((2 : ℝ) ^ j)
    have hR (x : L2) := (tendsto_regularExhaustionResolvent_zero I g x).comp hp
    have hout := ContinuousLinearMap.tendsto_pow_apply_of_uniform_bound
      (fun t : {t : ℝ // 0 < t} => regularExhaustionResolvent I g (p t).1 (p t).2)
      (1 : L2 →L[ℝ] L2) 1
      (fun t => regularExhaustionResolvent_norm_le I g (p t).1 (p t).2) hR (2 ^ j) F
    rw [one_pow] at hout
    exact hout
  have hu : TendstoUniformly (fun j t => B j t F)
      (fun t : {t : ℝ // 0 < t} => regularExhaustionHeat I g t.1 t.2 F) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    let δ := ε / (‖F‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp Real.tendstoUniformlyOn_dyadicEulerCoeff)
      δ hδ] with j hj
    intro t
    rw [dist_eq_norm]
    have he := (regularExhaustionHeat I g t.1 t.2 - B j t).le_of_opNorm_le
      (regularExhaustionHeat_dyadicEuler_bound I g j δ hδ.le
        (fun x hx => by simpa only [Real.dist_eq] using (hj x hx).le) t.1 t.2) F
    have hsmall : δ * ‖F‖ < ε := by
      have hh : δ * (‖F‖ + 1) = ε := by dsimp only [δ]; field_simp
      nlinarith
    exact he.trans_lt hsmall
  exact hu.tendsto_of_eventually_tendsto (Eventually.of_forall hBT) tendsto_const_nhds

/-- Exhaustion heat evolution with the identity at zero and zero at negative times. -/
def regularExhaustionHeatOperator (t : ℝ) : L2 →L[ℝ] L2 :=
  if ht : 0 < t then regularExhaustionHeat I g t ht else if t = 0 then 1 else 0

/-- At positive times the operator is the original exhaustion heat operator. -/
theorem regularExhaustionHeatOperator_pos {t : ℝ} (ht : 0 < t) :
    regularExhaustionHeatOperator I g t = regularExhaustionHeat I g t ht := by
  simp only [regularExhaustionHeatOperator, dite_eq_left ht]

/-- The extended heat operator is the identity at time zero. -/
theorem regularExhaustionHeatOperator_zero :
    regularExhaustionHeatOperator I g 0 = 1 := by
  simp [regularExhaustionHeatOperator]

/-- The extended operators satisfy the nonnegative-time semigroup law. -/
theorem regularExhaustionHeatOperator_add (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    regularExhaustionHeatOperator I g (t + s) =
      (regularExhaustionHeatOperator I g t).comp
        (regularExhaustionHeatOperator I g s) := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp only [zero_add, regularExhaustionHeatOperator_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rcases hs.eq_or_lt with hs | hs
  · subst s
    simp only [add_zero, regularExhaustionHeatOperator_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  rw [regularExhaustionHeatOperator_pos I g (add_pos ht hs),
    regularExhaustionHeatOperator_pos I g ht,
    regularExhaustionHeatOperator_pos I g hs]
  exact regularExhaustionHeat_add I g t s ht hs

/-- The extended heat operators are contractions at nonnegative times. -/
theorem regularExhaustionHeatOperator_norm_le (t : ℝ) (ht : 0 ≤ t) :
    ‖regularExhaustionHeatOperator I g t‖ ≤ 1 := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    rw [regularExhaustionHeatOperator_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  rw [regularExhaustionHeatOperator_pos I g ht]
  exact regularExhaustionHeat_norm_le I g t ht

/-- The extended heat operator is strongly right-continuous at zero. -/
theorem tendsto_regularExhaustionHeatOperator_zero (F : L2) :
    Tendsto (fun t => regularExhaustionHeatOperator I g t F)
      (𝓝[Ici 0] 0) (𝓝 F) := by
  have hright : Tendsto (fun t => regularExhaustionHeatOperator I g t F)
      (𝓝[Ioi 0] 0) (𝓝 F) := by
    have heq : map (Subtype.val : {t : ℝ // 0 < t} → ℝ)
        (comap Subtype.val (𝓝 (0 : ℝ))) = 𝓝[Ioi 0] (0 : ℝ) := by
      have hr : range (Subtype.val : {t : ℝ // 0 < t} → ℝ) = Ioi 0 := by
        ext t
        constructor
        · rintro ⟨u, rfl⟩; exact u.2
        · intro ht; exact ⟨⟨t, ht⟩, rfl⟩
      rw [Filter.map_comap, hr]
      rfl
    rw [← heq, tendsto_map'_iff]
    apply (tendsto_regularExhaustionHeat_zero I g F).congr'
    exact Eventually.of_forall fun t => by
      simp only [Function.comp_apply, regularExhaustionHeatOperator_pos I g t.2]
  rw [← Ioi_insert, nhdsWithin_insert]
  apply Tendsto.sup
  · simpa only [regularExhaustionHeatOperator_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply] using
      (tendsto_pure_nhds _ _ : Tendsto (fun t => regularExhaustionHeatOperator I g t F)
        (pure 0) (𝓝 (regularExhaustionHeatOperator I g 0 F)))
  · exact hright

/-- Exhaustion heat evolution is strongly continuous on nonnegative times. -/
theorem regularExhaustionHeatOperator_continuousOn (F : L2) :
    ContinuousOn (fun t => regularExhaustionHeatOperator I g t F) (Ici 0) :=
  ContinuousLinearMap.continuousOn_of_contraction_semigroup
    (regularExhaustionHeatOperator I g)
    (regularExhaustionHeatOperator_add I g)
    (regularExhaustionHeatOperator_norm_le I g)
    (tendsto_regularExhaustionHeatOperator_zero I g) F

/-- The actual bounded C₀ heat semigroup obtained from regular Dirichlet exhaustion. -/
def regularExhaustionHeatSemigroup : BoundedC0Semigroup L2 where
  toFun := regularExhaustionHeatOperator I g
  apply_zero := regularExhaustionHeatOperator_zero I g
  apply_add := regularExhaustionHeatOperator_add I g
  opNorm_le_one := regularExhaustionHeatOperator_norm_le I g
  continuousOn_apply := regularExhaustionHeatOperator_continuousOn I g

/-- The C₀ semigroup retains exactly the previous positive-time exhaustion operators. -/
theorem regularExhaustionHeatSemigroup_apply_pos {t : ℝ} (ht : 0 < t) :
    regularExhaustionHeatSemigroup I g t = regularExhaustionHeat I g t ht :=
  regularExhaustionHeatOperator_pos I g ht

/-- The C₀ heat semigroup preserves almost-everywhere nonnegativity. -/
theorem regularExhaustionHeatSemigroup_nonneg (t : ℝ) (ht : 0 ≤ t) (F : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ regularExhaustionHeatSemigroup I g t F x := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    rw [(regularExhaustionHeatSemigroup I g).apply_zero]
    exact hF
  rw [regularExhaustionHeatSemigroup_apply_pos I g ht]
  exact regularExhaustionHeat_nonneg I g t ht F hF

/-- The C₀ heat semigroup is symmetric for the actual ambient L² pairing. -/
theorem regularExhaustionHeatSemigroup_inner (t : ℝ) (ht : 0 ≤ t) (F G : L2) :
    inner ℝ (regularExhaustionHeatSemigroup I g t F) G =
      inner ℝ F (regularExhaustionHeatSemigroup I g t G) := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    rw [(regularExhaustionHeatSemigroup I g).apply_zero]
    rfl
  rw [regularExhaustionHeatSemigroup_apply_pos I g ht]
  exact regularExhaustionHeat_inner I g t ht F G

/-- Every regular Dirichlet exhaustion converges strongly to the C₀ semigroup at every
nonnegative time. -/
theorem tendsto_regularExhaustionHeatSemigroup
    (D : RegularSublevelExhaustion (M := M) I) (t : ℝ) (ht : 0 ≤ t) (F : L2) :
    Tendsto (fun n => sublevelAmbientHeat I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) t F) atTop
      (𝓝 (regularExhaustionHeatSemigroup I g t F)) := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    rw [(regularExhaustionHeatSemigroup I g).apply_zero]
    apply (tendsto_sublevelL2Projection I g D F).congr'
    apply Eventually.of_forall
    intro n
    let := manifoldSublevelEuclideanChartedSpace I (D.function n) (D.level n)
      (D.smooth n) (D.regular n)
    let := manifoldSublevelEuclidean_isManifold I (D.function n) (D.level n)
      (D.smooth n) (D.regular n)
    let : CompactSpace (SublevelSpace (D.function n) (D.level n)) :=
      isCompact_iff_compactSpace.mp (D.compact n)
    let E := sublevelL2ZeroExtend I (D.function n) (D.level n) (D.smooth n) (D.regular n) g
    let S := dirichletHeatSemigroup (sublevelMetric I g (D.function n) (D.level n)
      (D.smooth n) (D.regular n))
    change E (E.toContinuousLinearMap.adjoint F) = E (S 0 (E.toContinuousLinearMap.adjoint F))
    exact congrArg E (congrArg (fun T => T (E.toContinuousLinearMap.adjoint F))
      S.apply_zero).symm
  rw [regularExhaustionHeatSemigroup_apply_pos I g ht]
  exact tendsto_regularExhaustionHeat I g D t ht F

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
