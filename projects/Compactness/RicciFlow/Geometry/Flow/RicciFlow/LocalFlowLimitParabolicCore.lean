/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import RicciFlow.Geometry.Operator.ParabolicChart
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local parabolic compactness on an open subset of a fixed manifold, with a time change

The generic core of lane L2 of the scout S-HKC (the project notes): local
parabolic compactness for the equations `∂_τ w = Δ_{m_n(τ)} w + P_n w` on an open subset `W` of a
fixed manifold `N`, where `τ = θ σ` is an *engine time* obtained from the original time `σ` by a
homeomorphism `θ : ℝ ≃ₜ ℝ`, smooth in both directions. The functions live on `ℝ × N` in original
time; the spacetime charts carry the time change, so the parabolic engine
`exists_smooth_chart_parabolic_limit` states its conclusions directly in original time. This
handles the backward conjugate heat equation (`θ σ = t - σ`) and the forward heat equation
(`θ σ = σ - c`) with one argument.

## Main results

- `timeSpacetimeChart I θ W p`: the chart `(σ, x) ↦ (θ σ, chart_p x)` of `ℝ × N`, with
  `contMDiffOn_timeSpacetimeChart`.
- `exists_countable_buffered_timeSpacetime_cover`: a countable cover of `θ⁻¹' (0, T) ×ˢ W` by
  such charts, with two strict spatial and two strict bottom-time buffers (the variant of
  `exists_countable_buffered_spacetime_cover` for one open subset instead of an exhaustion of the
  whole manifold, and with a time change).
- `tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub`: uniform convergence of
  mixed jets is preserved by the time reflection `t ↦ B - t`.
- `ParabolicCoefficientConvergence W T m m₀ P P₀`: the coefficient hypotheses (smoothness and
  mixed-jet convergence of the Euclidean chart coefficients on compact engine-time cylinders,
  eventual uniform ellipticity).
- `contDiffOn_comp_timeSpacetimeChart_symm`, `cylinder_equation_timeSpacetimeChart`: smoothness
  and the cylinder equation of solutions in the time-changed charts.
- `exists_eventual_bound_of_chart_mass`: the local scalar bound from slice mass in the
  time-changed charts (`exists_eventual_scalar_bound_of_slice_mass`).
- `exists_smooth_limit_of_parabolic_family`: **the core.** The coefficient hypotheses, a local
  scalar bound in charts and the equations give a subsequence and a smooth limit on
  `θ⁻¹' (0, T) ×ˢ W`, with local uniform convergence, uniform convergence on compacts, `C^∞`
  convergence on compacts in every smooth chart, the limit equation, and nonnegativity of the
  limit for nonnegative inputs. It is `exists_smooth_chart_parabolic_limit` with the cover
  `exists_countable_buffered_timeSpacetime_cover`.
-/

open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff Topology BigOperators NNReal Pointwise

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic

section Reflection

/-- **Mixed jets under the time reflection `t ↦ B - t`.** If the mixed jets (spatial
`iteratedFDeriv` of time `iteratedDerivWithin`) of `G n` converge uniformly on
`[B - b, B - a] × K`, then those of `t ↦ G n (B - t)` converge uniformly on `[a, b] × K`: by
`iteratedDerivWithin_comp_const_sub` they differ by the sign `(-1)^q` and the reflection. -/
theorem tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G : ℕ → ℝ → V → F) (G₀ : ℝ → V → F) (B a b : ℝ) (K : Set V) (q r : ℕ)
    (h : TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G n t y)
        (Icc (B - b) (B - a)) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G₀ t y)
        (Icc (B - b) (B - a)) z.1) z.2) atTop (Icc (B - b) (B - a) ×ˢ K)) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G n (B - t) y)
        (Icc a b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G₀ (B - t) y)
        (Icc a b) z.1) z.2) atTop (Icc a b ×ˢ K) := by
  have hset : B +ᵥ -Icc a b = Icc (B - b) (B - a) := by
    rw [neg_Icc, vadd_Icc, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have key : ∀ (G' : ℝ → V → F) (z : ℝ × V),
      iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G' (B - t) y) (Icc a b) z.1)
          z.2 =
        (-1 : ℝ) ^ q • iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G' t y)
          (Icc (B - b) (B - a)) (B - z.1)) z.2 := by
    intro G' z
    have hfun : (fun y => iteratedDerivWithin q (fun t => G' (B - t) y) (Icc a b) z.1) =
        fun y => (-1 : ℝ) ^ q • iteratedDerivWithin q (fun t => G' t y)
          (Icc (B - b) (B - a)) (B - z.1) := by
      funext y
      have h1 := congrFun (iteratedDerivWithin_comp_const_sub (n := q) (s := Icc a b)
        (f := fun t => G' t y) B) z.1
      rw [hset] at h1
      exact h1
    rw [hfun]
    rcases neg_one_pow_eq_or ℝ q with h1 | h1 <;> rw [h1]
    · simp only [one_smul]
    · simp only [neg_one_smul]
      exact iteratedFDeriv_neg_apply (f := fun y => iteratedDerivWithin q (fun t => G' t y)
        (Icc (B - b) (B - a)) (B - z.1))
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz
  have hz' := hn (B - z.1, z.2) ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
  rw [key, key]
  rcases neg_one_pow_eq_or ℝ q with h1 | h1 <;> rw [h1]
  · simpa only [one_smul] using hz'
  · simpa only [neg_one_smul, dist_neg_neg] using hz'

end Reflection

universe uE uH uN

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H N]

section Charts

/-- **The time-changed spacetime chart** `(σ, x) ↦ (θ σ, chart_p x)` of `ℝ × N`: the time
coordinate is changed by `θ`, the spatial chart is the genuine Euclidean chart of the open subset
`W` at `p`, viewed on `N` (`openDomainEuclideanChart`). -/
def timeSpacetimeChart (I : ModelWithCorners ℝ E H) [I.Boundaryless] (θ : ℝ ≃ₜ ℝ) (W : Opens N)
    (p : W) :
    OpenPartialHomeomorph (ℝ × N) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  θ.toOpenPartialHomeomorph.prod (openDomainEuclideanChart I W p)

/-- The inverse of the time-changed chart. -/
@[simp] theorem timeSpacetimeChart_symm_apply (θ : ℝ ≃ₜ ℝ) (W : Opens N) (p : W)
    (z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (timeSpacetimeChart I θ W p).symm z =
      (θ.symm z.1, ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val) :=
  rfl

/-- The time-changed chart at a point of `W`. -/
@[simp] theorem timeSpacetimeChart_apply_coe (θ : ℝ ≃ₜ ℝ) (W : Opens N) (p x : W) (σ : ℝ) :
    timeSpacetimeChart I θ W p (σ, x.val) = (θ σ, toEuclidean (extChartAt I p x)) :=
  Prod.ext rfl (openDomainEuclideanChart_apply_coe W p x)

/-- The source of the time-changed chart. -/
theorem timeSpacetimeChart_source (θ : ℝ ≃ₜ ℝ) (W : Opens N) (p : W) :
    (timeSpacetimeChart I θ W p).source = univ ×ˢ (openDomainEuclideanChart I W p).source :=
  rfl

/-- **The time-changed chart is smooth** when `θ` is. -/
theorem contMDiffOn_timeSpacetimeChart [IsManifold I ∞ N] {θ : ℝ ≃ₜ ℝ}
    (hθ : ContDiff ℝ ∞ θ) (W : Opens N) (p : W) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (timeSpacetimeChart I θ W p) (timeSpacetimeChart I θ W p).source := by
  have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ∞
      (fun z : ℝ × N => (θ z.1, openDomainEuclideanChart I W p z.2))
      (timeSpacetimeChart I θ W p).source :=
    ((hθ.contMDiff).comp contMDiff_fst).contMDiffOn.prodMk
      ((openDomainEuclideanChart_contMDiffOn W p).comp contMDiffOn_snd (fun z hz => hz.2))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hh

/-- **The inverse of the time-changed chart is smooth** on its target when `θ⁻¹` is. -/
theorem contMDiffOn_timeSpacetimeChart_symm [IsManifold I ∞ N] {θ : ℝ ≃ₜ ℝ}
    (hθs : ContDiff ℝ ∞ θ.symm) (W : Opens N) (p : W) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod I) ∞
      (timeSpacetimeChart I θ W p).symm (univ ×ˢ
        ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  have he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      𝓘(ℝ, E) ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (toEuclidean (E := E)).symm z.2) :=
    (toEuclidean (E := E)).symm.contDiff.contMDiff.comp contMDiff_snd
  have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (θ.symm z.1, ((extChartAt I p).symm ((toEuclidean (E := E)).symm z.2)).val))
      (univ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) :=
    ((hθs.contMDiff).comp contMDiff_fst).contMDiffOn.prodMk
      ((contMDiff_subtype_val (I := I) (U := W)).comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm p).comp he.contMDiffOn (fun z hz => hz.2)))
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hh

end Charts

section Cover

/-- **A countable buffered cover of `θ⁻¹' (0, T) ×ˢ W`** by time-changed spacetime charts of the
open subset `W`: in engine time `τ = θ σ` every chart cylinder `[a₁, b] × B(center, r)` has two
strict bottom-time buffers `0 < a₀ < a < a₁` and two strict spatial buffers `r < R < Rext ≤ 1`
inside the chart target, and the open cylinders `(a₁, b) × B(center, r)` cover. This is
`exists_countable_buffered_spacetime_cover` for one open subset (not an exhaustion of `N`), with a
time change. -/
theorem exists_countable_buffered_timeSpacetime_cover [SecondCountableTopology N]
    (W : Opens N) [Nonempty W] (θ : ℝ ≃ₜ ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ (p : ℕ → W) (a₀ a a₁ b r R Rext : ℕ → ℝ),
      (∀ i, 0 < a₀ i ∧ a₀ i < a i ∧ a i < a₁ i ∧ a₁ i < b i ∧ b i < T) ∧
      (∀ i, 0 < r i ∧ r i < R i ∧ R i < Rext i ∧ Rext i ≤ 1) ∧
      (∀ i, closedBall (toEuclidean (extChartAt I (p i) (p i))) (Rext i) ⊆
        (toEuclidean (E := E)).symm ⁻¹' (extChartAt I (p i)).target) ∧
      ∀ z ∈ (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N), ∃ i,
        z ∈ (timeSpacetimeChart I θ W (p i)).source ∧
        timeSpacetimeChart I θ W (p i) z ∈
          Ioo (a₁ i) (b i) ×ˢ ball (toEuclidean (extChartAt I (p i) (p i))) (r i) := by
  classical
  let S : Set (ℝ × N) := (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  have : Nonempty S := ⟨⟨(θ.symm (T / 2), w.val), ⟨by
    change θ (θ.symm (T / 2)) ∈ Ioo 0 T
    rw [Homeomorph.apply_symm_apply]
    exact ⟨by linarith, by linarith⟩, w.2⟩⟩⟩
  let p : S → W := fun z => ⟨z.val.2, z.property.2⟩
  let τ : S → ℝ := fun z => θ z.val.1
  have hτ (z : S) : τ z ∈ Ioo 0 T := z.property.1
  let center := fun z : S => toEuclidean (extChartAt I (p z) (p z))
  let chart := fun z : S => timeSpacetimeChart I θ W (p z)
  have htarget (z : S) : center z ∈ (euclideanChart I (p z)).target := by
    change (toEuclidean (E := E)).symm (toEuclidean (extChartAt I (p z) (p z))) ∈
      (extChartAt I (p z)).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target (p z)
  have hlocal (z : S) : ∃ ε : ℝ, 0 < ε ∧ ball (center z) ε ⊆
      (euclideanChart I (p z)).target :=
    Metric.isOpen_iff.mp (euclideanChart I (p z)).open_target _ (htarget z)
  choose ε hε hball using hlocal
  let Rext := fun z : S => min (ε z / 2) 1
  have hRext (z : S) : 0 < Rext z := lt_min (by linarith [hε z]) zero_lt_one
  have hRε (z : S) : Rext z < ε z := (min_le_left _ _).trans_lt (by linarith [hε z])
  let a₀ := fun z : S => τ z / 4
  let a := fun z : S => τ z / 2
  let a₁ := fun z : S => 3 * τ z / 4
  let b := fun z : S => (τ z + T) / 2
  let r := fun z : S => Rext z / 4
  let R := fun z : S => Rext z / 2
  let V := fun z : S => (chart z).source ∩
    chart z ⁻¹' (Ioo (a₁ z) (b z) ×ˢ ball (center z) (r z))
  have hVopen (z : S) : IsOpen (V z) :=
    (chart z).continuousOn.isOpen_inter_preimage (chart z).open_source
      (isOpen_Ioo.prod isOpen_ball)
  have hself (z : S) : z.val ∈ V z := by
    have ht := hτ z
    have hr : 0 < r z := by dsimp [r]; linarith [hRext z]
    refine ⟨?_, ?_⟩
    · change z.val.1 ∈ (univ : Set ℝ) ∧
        z.val.2 ∈ (openDomainEuclideanChart I W (p z)).source
      exact ⟨mem_univ _, (mem_openDomainEuclideanChart_source _ (p z) (p z)).mpr
        (mem_extChartAt_source (p z))⟩
    · change timeSpacetimeChart I θ W (p z) (z.val.1, (p z).val) ∈
        Ioo (a₁ z) (b z) ×ˢ ball (center z) (r z)
      rw [timeSpacetimeChart_apply_coe]
      exact ⟨⟨by dsimp [a₁, τ]; linarith [ht.1], by dsimp [b, τ]; linarith [ht.2]⟩,
        mem_ball_self hr⟩
  obtain ⟨q, hq⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    V hVopen (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hself ⟨z, hz⟩⟩)
  refine ⟨fun i => p (q i), fun i => a₀ (q i), fun i => a (q i),
    fun i => a₁ (q i), fun i => b (q i), fun i => r (q i), fun i => R (q i),
    fun i => Rext (q i), ?_, ?_, ?_, ?_⟩
  · intro i
    have ht := hτ (q i)
    dsimp [a₀, a, a₁, b]
    exact ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.1],
      by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  · intro i
    dsimp only [r, R]
    exact ⟨by linarith [hRext (q i)], by linarith [hRext (q i)],
      by linarith [hRext (q i)], min_le_right _ _⟩
  · intro i x hx
    exact hball (q i) (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (hRε (q i))))
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hq hz)
    exact ⟨i, hi⟩

end Cover

section Core

/-- **The coefficient hypotheses of local parabolic compactness** for engine-time metric families
`m n` (limit `m₀`) and potentials `P n` (limit `P₀`) on an open subset `W` of `N`, over engine
times `(0, T)`. For every `p ∈ W`, every `[a, b] ⊆ (0, T)` and every compact `K` in the Euclidean
chart image `U_p = toEuclidean.symm ⁻¹' (extChartAt I p).target`, the Euclidean chart
coefficients of `∂_τ - Δ_{m(τ)} - P` (principal matrix, drift vector and potential, as in
`exists_smooth_chart_parabolic_limit`) are smooth on `[a, b] × U_p`, have mixed jets converging
uniformly on `[a, b] × K`, and are eventually symmetric and uniformly elliptic on `[a, b] × K`. -/
structure ParabolicCoefficientConvergence [IsManifold I ∞ N] (W : Opens N) (T : ℝ)
    (m : ℕ → ℝ → SmoothRiemannianMetric I W) (m₀ : ℝ → SmoothRiemannianMetric I W)
    (P : ℕ → ℝ → W → ℝ) (P₀ : ℝ → W → ℝ) : Prop where
  /-- The coefficients are smooth on every closed engine-time chart cylinder. -/
  contDiffOn : ∀ (p : W) {a b : ℝ}, 0 < a → a < b → b < T →
    (∀ n, (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        parabolicChartPrincipalCoefficient (m n) p i j (parabolicPoint z.1 z.2))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ k, parabolicChartDriftCoefficient (m n) p k (parabolicPoint z.1 z.2) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        parabolicChartPotentialCoefficient (I := I) (P n) p (parabolicPoint z.1 z.2))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        parabolicChartPrincipalCoefficient m₀ p i j (parabolicPoint z.1 z.2))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ k, parabolicChartDriftCoefficient m₀ p k (parabolicPoint z.1 z.2) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        parabolicChartPotentialCoefficient (I := I) P₀ p (parabolicPoint z.1 z.2))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
  /-- The mixed jets of the coefficients converge uniformly on compact chart cylinders. -/
  tendstoUniformlyOn : ∀ (p : W) {a b : ℝ}, 0 < a → a < b → b < T →
    ∀ {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}, IsCompact K →
    K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target → ∀ q s : ℕ,
    (∀ i j, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ s (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient (m n) p i j (parabolicPoint t y))
        (Icc a b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ s (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient m₀ p i j (parabolicPoint t y))
        (Icc a b) z.1) z.2) atTop (Icc a b ×ˢ K)) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ s (fun y => iteratedDerivWithin q
        (fun t => ∑ k, parabolicChartDriftCoefficient (m n) p k (parabolicPoint t y) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) (Icc a b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ s (fun y => iteratedDerivWithin q
        (fun t => ∑ k, parabolicChartDriftCoefficient m₀ p k (parabolicPoint t y) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) (Icc a b) z.1) z.2)
      atTop (Icc a b ×ˢ K) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ s (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPotentialCoefficient (I := I) (P n) p (parabolicPoint t y))
        (Icc a b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ s (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPotentialCoefficient (I := I) P₀ p (parabolicPoint t y))
        (Icc a b) z.1) z.2) atTop (Icc a b ×ˢ K)
  /-- The principal coefficients are eventually symmetric and uniformly elliptic on compact chart
  cylinders. -/
  elliptic : ∀ (p : W) {a b : ℝ}, 0 < a → a < b → b < T →
    ∀ {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}, IsCompact K →
    K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target →
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ K,
      (Matrix.of (fun i j => parabolicChartPrincipalCoefficient (m n) p i j
        (parabolicPoint t y))).IsHermitian ∧
      ∀ z : Fin (Module.finrank ℝ E) → ℝ, ell * (∑ i, z i ^ 2) ≤
        ∑ i, ∑ j, parabolicChartPrincipalCoefficient (m n) p i j (parabolicPoint t y) *
          z i * z j

/-- **Functions in the time-changed charts are smooth** on every closed engine-time chart
cylinder `[a, b] × U_p` with `[a, b] ⊆ (0, T)`, when they are smooth on `θ⁻¹' (0, T) ×ˢ W`. -/
theorem contDiffOn_comp_timeSpacetimeChart_symm [IsManifold I ∞ N] {W : Opens N} {θ : ℝ ≃ₜ ℝ}
    (hθs : ContDiff ℝ ∞ θ.symm) {T : ℝ} {F : ℝ × N → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)))
    (p : W) {a b : ℝ} (habT : Icc a b ⊆ Ioo 0 T) :
    ContDiffOn ℝ ∞
      (Function.uncurry fun τ y => F ((timeSpacetimeChart I θ W p).symm (τ, y)))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  have hh := hF.comp ((contMDiffOn_timeSpacetimeChart_symm hθs W p).mono
    (prod_mono (subset_univ _) Subset.rfl)) (fun z hz => by
      rw [mem_preimage, timeSpacetimeChart_symm_apply]
      refine ⟨?_, Subtype.prop _⟩
      change θ (θ.symm z.1) ∈ Ioo 0 T
      rw [Homeomorph.apply_symm_apply]
      exact habT hz.1)
  rw [← contMDiffOn_iff_contDiffOn]
  exact hh

/-- **The equation in the time-changed charts.** If `F` is smooth on `θ⁻¹' (0, T) ×ˢ W` and
solves `∂_τ F(θ⁻¹ τ, x) = Δ_{m(τ)} F(θ⁻¹ τ, ·)(x) + P(τ, x) F(θ⁻¹ τ, x)`, then on every closed
engine-time chart cylinder `[a, b] × U_p` with `[a, b] ⊆ (0, T)` its chart representation solves
the cylinder equation with the Euclidean chart coefficients of `m` and `P`. -/
theorem cylinder_equation_timeSpacetimeChart [IsManifold I ∞ N] [T2Space N] {W : Opens N}
    {θ : ℝ ≃ₜ ℝ} {T : ℝ} (m : ℝ → SmoothRiemannianMetric I W) (P : ℝ → W → ℝ)
    {F : ℝ × N → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)))
    (hPDE : ∀ τ ∈ Ioo 0 T, ∀ x : W,
      HasDerivAt (fun τ' => F (θ.symm τ', x.val))
        (laplacian (LeviCivita (m τ)) (m τ) (fun y : W => F (θ.symm τ, y.val)) x +
          P τ x * F (θ.symm τ, x.val)) τ)
    (p : W) {a b : ℝ} (hab : a < b) (habT : Icc a b ⊆ Ioo 0 T) :
    ∀ τ ∈ Icc a b, ∀ y ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target,
      cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
        (fun τ y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient m p i j
          (parabolicPoint τ y)))
        (fun τ y => ∑ k, parabolicChartDriftCoefficient m p k (parabolicPoint τ y) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        (fun τ y => F ((timeSpacetimeChart I θ W p).symm (τ, y))) τ y =
      parabolicChartPotentialCoefficient (I := I) P p (parabolicPoint τ y) *
        F ((timeSpacetimeChart I θ W p).symm (τ, y)) := by
  intro τ hτ y hy
  have hmem (z : W) : (θ.symm τ, z.val) ∈ (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N) := by
    refine ⟨?_, z.2⟩
    change θ (θ.symm τ) ∈ Ioo 0 T
    rw [Homeomorph.apply_symm_apply]
    exact habT hτ
  exact RicciFlow.Geometry.Operator.cylinder_equation_of_intrinsic_heat_equation a b m P p
    (fun τ' (z : W) => F (θ.symm τ', z.val)) (parabolicPoint τ y)
    (hF.comp_contMDiff (contMDiff_const.prodMk contMDiff_subtype_val) hmem) hy
    (uniqueDiffOn_Icc hab τ hτ) (hPDE τ (habT hτ) _).hasDerivWithinAt

/-- **A local scalar bound from slice mass in the time-changed charts.** Under the coefficient
hypotheses, let `f n` be smooth solutions on `θ⁻¹' (0, T) ×ˢ W`, nonnegative on a chart cylinder
`[a₀, b] × B̄(x₀, R)`, whose chart representations have eventually bounded mass
`∫_{B(x₀, R)} f_n ρ_n ≤ M₀` against weights `ρ n ≥ m₁ > 0`. Then the `f n` are eventually
uniformly bounded on `[a, b] × B̄(x₀, r)`, for `0 < a₀ < a < b < T`, `r < R ≤ 1`. This is
`exists_eventual_scalar_bound_of_slice_mass`, with the first coefficient bounds of
`exists_eventual_first_coefficient_bound`. -/
theorem exists_eventual_bound_of_chart_mass [IsManifold I ∞ N] [T2Space N]
    [NeZero (Module.finrank ℝ E)] {W : Opens N} {θ : ℝ ≃ₜ ℝ} (hθs : ContDiff ℝ ∞ θ.symm)
    {T : ℝ} {m : ℕ → ℝ → SmoothRiemannianMetric I W} {m₀ : ℝ → SmoothRiemannianMetric I W}
    {P : ℕ → ℝ → W → ℝ} {P₀ : ℝ → W → ℝ}
    (hcoef : ParabolicCoefficientConvergence W T m m₀ P P₀) (f : ℕ → ℝ × N → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f n) ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)))
    (hPDE : ∀ n, ∀ τ ∈ Ioo 0 T, ∀ x : W,
      HasDerivAt (fun τ' => f n (θ.symm τ', x.val))
        (laplacian (LeviCivita (m n τ)) (m n τ) (fun y : W => f n (θ.symm τ, y.val)) x +
          P n τ x * f n (θ.symm τ, x.val)) τ)
    (p : W) {a₀ a b R r m₁ M₀ : ℝ} (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (ha₀ : 0 < a₀) (ha₀a : a₀ < a) (hab : a < b) (hbT : b < T) (hR : 0 < R) (hR1 : R ≤ 1)
    (hrR : r < R)
    (hball : closedBall x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)
    (ρ : ℕ → ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) (hm₁ : 0 < m₁)
    (hM₀ : 0 ≤ M₀)
    (hnn : ∀ᶠ n in atTop, ∀ τ ∈ Icc a₀ b, ∀ y ∈ closedBall x₀ R,
      0 ≤ f n ((timeSpacetimeChart I θ W p).symm (τ, y)))
    (hρ : ∀ᶠ n in atTop, ∀ τ ∈ Icc a₀ b, ∀ y ∈ ball x₀ R, m₁ ≤ ρ n τ y)
    (hmass : ∀ᶠ n in atTop, ∀ τ ∈ Icc a₀ b,
      ∫⁻ y in ball x₀ R, ENNReal.ofReal (f n ((timeSpacetimeChart I θ W p).symm (τ, y)) *
        ρ n τ y) ≤ ENNReal.ofReal M₀) :
    ∃ M : ℝ≥0, ∀ᶠ n in atTop, ∀ τ ∈ Icc a b, ∀ y ∈ closedBall x₀ r,
      |f n ((timeSpacetimeChart I θ W p).symm (τ, y))| ≤ M := by
  have hab₀ : a₀ < b := ha₀a.trans hab
  have hJ : Icc a₀ b ⊆ Ioo 0 T := fun τ hτ => ⟨ha₀.trans_le hτ.1, hτ.2.trans_lt hbT⟩
  have hU : IsOpen ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous
  have hsmall : ball x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target :=
    ball_subset_closedBall.trans hball
  have hs := hcoef.contDiffOn p ha₀ hab₀ hbT
  have hj := hcoef.tendstoUniformlyOn p ha₀ hab₀ hbT (isCompact_closedBall x₀ R) hball
  obtain ⟨ell, hell, hgeom⟩ := hcoef.elliptic p ha₀ hab₀ hbT (isCompact_closedBall x₀ R) hball
  let A := fun n τ y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient (m n) p i j
    (parabolicPoint τ y))
  let drift := fun n τ y => ∑ k, parabolicChartDriftCoefficient (m n) p k
    (parabolicPoint τ y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k
  let potential := fun n τ y => parabolicChartPotentialCoefficient (I := I) (P n) p
    (parabolicPoint τ y)
  obtain ⟨C, hC, hcoeff⟩ := exists_eventual_first_coefficient_bound (uniqueDiffOn_Icc hab₀)
    isCompact_Icc hU (isCompact_closedBall x₀ R) hball A
    (fun τ y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient m₀ p i j
      (parabolicPoint τ y))) drift
    (fun τ y => ∑ k, parabolicChartDriftCoefficient m₀ p k (parabolicPoint τ y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) potential
    (fun τ y => parabolicChartPotentialCoefficient (I := I) P₀ p (parabolicPoint τ y))
    hs.2.1 hs.2.2.1 hs.2.2.2 (fun i j q s => (hj q s).1 i j) (fun q s => (hj q s).2.1)
    (fun q s => (hj q s).2.2)
  exact exists_eventual_scalar_bound_of_slice_mass volume
    (by simpa using NeZero.pos (Module.finrank ℝ E)) hR hR1 ha₀a hab hrR hell hC hm₁ hM₀ x₀
    hU hball (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) A drift potential
    (fun n τ y => f n ((timeSpacetimeChart I θ W p).symm (τ, y))) ρ
    (Eventually.of_forall fun n => contDiffOn_comp_timeSpacetimeChart_symm hθs (hf n) p hJ)
    (Eventually.of_forall fun n =>
      ⟨fun i j => ((hs.1 n).1 i j).mono (prod_mono Subset.rfl hsmall),
        (hs.1 n).2.1.mono (prod_mono Subset.rfl hsmall),
        (hs.1 n).2.2.mono (prod_mono Subset.rfl hsmall)⟩)
    (hgeom.mono fun n hn τ hτ y hy => (hn τ hτ y (ball_subset_closedBall hy)).1)
    (hgeom.mono fun n hn τ hτ y hy => (hn τ hτ y (ball_subset_closedBall hy)).2)
    (hcoeff.mono fun n hn τ hτ y hy => hn τ hτ y (ball_subset_closedBall hy))
    (Eventually.of_forall fun n τ hτ y hy => cylinder_equation_timeSpacetimeChart (m n) (P n)
      (hf n) (hPDE n) p hab₀ hJ τ hτ y (hsmall hy)) hnn hρ hmass

/-- **Local parabolic compactness on an open subset of a fixed manifold, with a time change**
(the core of lane L2). Let `W` be a non-empty open subset of a Hausdorff, second-countable
manifold `N`, `θ : ℝ ≃ₜ ℝ` smooth in both directions (original time `σ`, engine time
`τ = θ σ`), `T > 0`, and let `m n → m₀` be families of metrics on `W` and `P n → P₀` potentials
on `W`, in engine time, satisfying the coefficient hypotheses
`ParabolicCoefficientConvergence W T m m₀ P P₀`. Let `f n : ℝ × N → ℝ` be smooth on
`S = θ⁻¹' (0, T) ×ˢ W`, solve
`∂_τ f_n(θ⁻¹ τ, x) = Δ_{m_n(τ)} f_n(θ⁻¹ τ, ·)(x) + P_n(τ, x) f_n(θ⁻¹ τ, x)`, and satisfy a local
scalar bound in charts (`hbound`: whenever `0 < a₀ < a < b < T` and `B̄(x₀, R) ⊆ U_p` with
`r < R ≤ 1`, the `f n` are eventually bounded on `[a, b] × B̄(x₀, r)` in the chart at `p`). Then
a subsequence converges to a function `v` smooth on `S`: locally uniformly on `S`, uniformly on
compacts of `S`, and in `C^∞` on compacts in every smooth chart; `v` solves the limit equation,
and `v ≥ 0` on `S` if every `f n ≥ 0` on `S`. -/
theorem exists_smooth_limit_of_parabolic_family [IsManifold I ∞ N] [T2Space N]
    [SecondCountableTopology N] (W : Opens N) [Nonempty W] (θ : ℝ ≃ₜ ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hθs : ContDiff ℝ ∞ θ.symm) {T : ℝ} (hT : 0 < T)
    {m : ℕ → ℝ → SmoothRiemannianMetric I W} {m₀ : ℝ → SmoothRiemannianMetric I W}
    {P : ℕ → ℝ → W → ℝ} {P₀ : ℝ → W → ℝ}
    (hcoef : ParabolicCoefficientConvergence W T m m₀ P P₀) (f : ℕ → ℝ × N → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f n) ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)))
    (hPDE : ∀ n, ∀ τ ∈ Ioo 0 T, ∀ x : W,
      HasDerivAt (fun τ' => f n (θ.symm τ', x.val))
        (laplacian (LeviCivita (m n τ)) (m n τ) (fun y : W => f n (θ.symm τ, y.val)) x +
          P n τ x * f n (θ.symm τ, x.val)) τ)
    (hbound : ∀ (p : W) {a₀ a b R r : ℝ} (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      0 < a₀ → a₀ < a → a < b → b < T → 0 < R → R ≤ 1 → r < R →
      closedBall x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target →
      ∃ M : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ closedBall x₀ r,
        |f n ((timeSpacetimeChart I θ W p).symm (t, y))| ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × N → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)) ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) v atTop ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)) ∧
      (∀ K, K ⊆ (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N) → IsCompact K →
        TendstoUniformlyOn (fun n => f (φ n)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × N) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod I) ∞
          c.symm c.target →
        MapCInfConvergenceOnCompacts
          (c.target ∩ c.symm ⁻¹' ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)))
          (fun n z => f (φ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      (∀ τ ∈ Ioo 0 T, ∀ x : W,
        HasDerivAt (fun τ' => v (θ.symm τ', x.val))
          (laplacian (LeviCivita (m₀ τ)) (m₀ τ) (fun y : W => v (θ.symm τ, y.val)) x +
            P₀ τ x * v (θ.symm τ, x.val)) τ) ∧
      ((∀ n, ∀ z ∈ (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N), 0 ≤ f n z) →
        ∀ z ∈ (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N), 0 ≤ v z) := by
  classical
  obtain ⟨p, a₀, a, a₁, b, r, R, Rext, ht, hr, houter, hcover⟩ :=
    exists_countable_buffered_timeSpacetime_cover (I := I) W θ hT
  let S : Set (ℝ × N) := (θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)
  have hSopen : IsOpen S := (isOpen_Ioo.preimage θ.continuous).prod W.isOpen
  have hmemS {τ : ℝ} (hτ : τ ∈ Ioo 0 T) (x : W) : (θ.symm τ, x.val) ∈ S := by
    refine ⟨?_, x.2⟩
    change θ (θ.symm τ) ∈ Ioo 0 T
    rw [Homeomorph.apply_symm_apply]
    exact hτ
  let chart := fun i => timeSpacetimeChart I θ W (p i)
  let center := fun i => toEuclidean (extChartAt I (p i) (p i))
  let U := fun i => (toEuclidean (E := E)).symm ⁻¹' (extChartAt I (p i)).target
  let A := fun i n t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    (m n) (p i) j l (parabolicPoint t y))
  let Alim := fun i t y => Matrix.of (fun j l => parabolicChartPrincipalCoefficient
    m₀ (p i) j l (parabolicPoint t y))
  let drift := fun i n t y => ∑ j, parabolicChartDriftCoefficient
    (m n) (p i) j (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  let driftlim := fun i t y => ∑ j, parabolicChartDriftCoefficient
    m₀ (p i) j (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j
  let c := fun i n t y => parabolicChartPotentialCoefficient (I := I) (P n) (p i)
    (parabolicPoint t y)
  let clim := fun i t y => parabolicChartPotentialCoefficient (I := I) P₀ (p i)
    (parabolicPoint t y)
  have hU (i : ℕ) : IsOpen (U i) :=
    (isOpen_extChartAt_target (p i)).preimage (toEuclidean (E := E)).symm.continuous
  have hball (i : ℕ) : closedBall (center i) (R i) ⊆ U i :=
    (closedBall_subset_closedBall (hr i).2.2.1.le).trans (houter i)
  have hsmall (i : ℕ) : ball (center i) (R i) ⊆ U i :=
    ball_subset_closedBall.trans (hball i)
  have ha (i : ℕ) : 0 < a i := (ht i).1.trans (ht i).2.1
  have hab (i : ℕ) : a i < b i := (ht i).2.2.1.trans (ht i).2.2.2.1
  have hsub (i : ℕ) : Icc (a i) (b i) ⊆ Ioo 0 T := fun t hh =>
    ⟨(ha i).trans_le hh.1, hh.2.trans_lt (ht i).2.2.2.2⟩
  have hs (i : ℕ) := hcoef.contDiffOn (p i) (ha i) (hab i) (ht i).2.2.2.2
  have hj (i q s : ℕ) := hcoef.tendstoUniformlyOn (p i) (ha i) (hab i) (ht i).2.2.2.2
    (isCompact_closedBall (center i) (R i)) (hball i) q s
  have hgeom (i : ℕ) := hcoef.elliptic (p i) (ha i) (hab i) (ht i).2.2.2.2
    (isCompact_closedBall (center i) (R i)) (hball i)
  have hcover' : ∀ z ∈ S, ∃ i, z ∈ (chart i).source ∧
      chart i z ∈ Icc (a₁ i) (b i) ×ˢ ball (center i) (r i) ∧
      (chart i).source ∩ chart i ⁻¹'
        (Icc (a₁ i) (b i) ×ˢ ball (center i) (r i)) ∈ 𝓝[S] z := by
    intro z hz
    obtain ⟨i, hi, hc⟩ := hcover z hz
    exact ⟨i, hi, ⟨Ioo_subset_Icc_self hc.1, hc.2⟩,
      nhdsWithin_le_nhds (closed_cylinder_preimage_mem_nhds (chart i) hi hc)⟩
  obtain ⟨φ, v, hφ, hvsmooth, hvlocal, hvcompact, hvpatch, hvcharts, hvpos⟩ :=
    exists_smooth_chart_parabolic_limit f S chart
      (fun i => contMDiffOn_timeSpacetimeChart hθ W (p i)) a a₁ b R r center
      (fun i => (ht i).2.2.1) (fun i => (ht i).2.2.2.1)
      (fun i => (hr i).1) (fun i => (hr i).2.1) U hU hball hcover'
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      A Alim drift driftlim c clim
      (fun i => Eventually.of_forall fun n =>
        contDiffOn_comp_timeSpacetimeChart_symm hθs (hf n) (p i) (hsub i))
      (fun i => Eventually.of_forall fun n j l =>
        ((hs i).1 n).1 j l |>.mono (prod_mono Subset.rfl (hsmall i)))
      (fun i => Eventually.of_forall fun n =>
        ((hs i).1 n).2.1.mono (prod_mono Subset.rfl (hsmall i)))
      (fun i => Eventually.of_forall fun n =>
        ((hs i).1 n).2.2.mono (prod_mono Subset.rfl (hsmall i)))
      (by
        intro i
        obtain ⟨ell, hell, hh⟩ := hgeom i
        filter_upwards [hh] with n hn
        exact fun t ht x hx => (hn t ht x (ball_subset_closedBall hx)).1)
      (by
        intro i
        obtain ⟨ell, hell, hh⟩ := hgeom i
        refine ⟨ell, hell, ?_⟩
        filter_upwards [hh] with n hn
        exact fun t ht x hx => (hn t ht x (ball_subset_closedBall hx)).2)
      (fun i => hbound (p i) (center i) (ht i).1 (ht i).2.1 (hab i) (ht i).2.2.2.2
        ((hr i).1.trans ((hr i).2.1.trans (hr i).2.2.1)) (hr i).2.2.2 (hr i).2.2.1 (houter i))
      (fun i => Eventually.of_forall fun n t ht x hx =>
        cylinder_equation_timeSpacetimeChart (m n) (P n) (hf n) (hPDE n) (p i) (hab i)
          (hsub i) t ht x (hsmall i hx))
      (fun i j l => (hs i).2.1 j l) (fun i j l q s => (hj i q s).1 j l)
      (fun i => (hs i).2.2.1) (fun i q s => (hj i q s).2.1)
      (fun i => (hs i).2.2.2) (fun i q s => (hj i q s).2.2)
  refine ⟨φ, v, hφ, hvsmooth, hvlocal, hvcompact, ?_, ?_, ?_⟩
  · intro c hc
    simpa only [hSopen.interior_eq] using hvcharts c hc
  · intro τ hτ x
    obtain ⟨i, hi, hc⟩ := hcover (θ.symm τ, x.val) (hmemS hτ x)
    let y := (chart i (θ.symm τ, x.val)).2
    let q : W := (extChartAt I (p i)).symm ((toEuclidean (E := E)).symm y)
    have hyx : q = x := Subtype.ext (congrArg Prod.snd ((chart i).left_inv hi))
    have hτc : τ ∈ Ioo (a₁ i) (b i) := by
      have h1 := hc.1
      simpa only [chart, timeSpacetimeChart_apply_coe, Homeomorph.apply_symm_apply] using h1
    have hy : y ∈ ball (center i) (r i) := hc.2
    have hyt : y ∈ (openDomainEuclideanChart I W (p i)).target :=
      ((chart i).map_source hi).2
    rw [openDomainEuclideanChart_target] at hyt
    have hvslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : W => v (θ.symm τ, z.val)) :=
      hvsmooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_subtype_val)
        (fun z => hmemS hτ z)
    have htime : ContDiffOn ℝ ∞ (fun s => v (θ.symm s, q.val)) (Ioo 0 T) :=
      (hvsmooth.comp ((hθs.contMDiff.prodMk contMDiff_const).contMDiffOn)
        (fun s hs => hmemS hs q)).contDiffOn
    have hdt : DifferentiableAt ℝ (fun s => v (θ.symm s, q.val)) τ :=
      (htime.contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt (by simp)
    have heq := (hvpatch i).2.2.2.2 τ (Ioo_subset_Icc_self hτc) y hy
    have hheat := RicciFlow.Geometry.Operator.hasDerivAt_heat_of_cylinder_equation
      m₀ P₀ (p i) (fun s (z : W) => v (θ.symm s, z.val)) (parabolicPoint τ y)
      hτc hvslice hdt hyt heq
    change HasDerivAt (fun s => v (θ.symm s, q.val))
      (laplacian (LeviCivita (m₀ τ)) (m₀ τ) (fun z : W => v (θ.symm τ, z.val)) q +
        P₀ τ q * v (θ.symm τ, q.val)) τ at hheat
    rw [hyx] at hheat
    exact hheat
  · intro hnn
    exact hvpos (fun i => Eventually.of_forall fun n z hz => hnn n _ (by
      simpa only [chart, timeSpacetimeChart_symm_apply] using hmemS
        (hsub i ⟨(ht i).2.2.1.le.trans hz.1.1, hz.1.2⟩)
        ((extChartAt I (p i)).symm ((toEuclidean (E := E)).symm z.2))))

end Core

end RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic

end
