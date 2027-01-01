/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolic

/-!
# Time localization of the conjugate-density limit on a `LocalFlowLimit`

The two-sided time localization of IC-45 (`LocalFlowLimit.exists_density_smooth_limit`): smooth
subsequential limits of pulled-back nonnegative conjugate heat densities of bounded chart mass on
any sub-slab `(a, b)` of the convergence window, `(s + t)/2 ≤ a < b ≤ t`, where the densities are
only required to exist, be smooth, solve the conjugate heat equation, be nonnegative and have
bounded chart masses on `(a, b)`. Both ends are free: this is the form needed in Bamler's Claim
9.23.4(a) and Claim 9.23.8(a), where the densities of the lifted flows exist only at the moving
times `(lo - τ_k, T - τ_k)`, below the top `t` of the window.

The proof is that of `exists_density_smooth_limit` with the engine time `timeReflection b`
(`σ ↦ b - σ`) and the engine horizon `b - a` in place of `timeReflection t` and `(t - s)/2`. The
coefficient hypotheses on `(0, b - a)` are the backward ones on `(0, (t - s)/2)`
(`parabolicCoefficientConvergence_backward`, reflected at `t`) translated by `t - b`, through a
generic translation lemma for `ParabolicCoefficientConvergence`; the original flows are still
required to be Ricci flows on the whole convergence window `[(s + t)/2, t]`.

## Main results

- `Parabolic.tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_add`: uniform
  convergence of mixed jets is preserved by the time translation `τ ↦ c + τ`.
- `Parabolic.ParabolicCoefficientConvergence.comp_const_add`: **the coefficient hypotheses are
  preserved by a time translation** `τ ↦ c + τ`, `c ≥ 0`, onto any horizon `T'` with
  `c + T' ≤ T`.
- `Parabolic.preimage_timeReflection_sub_Ioo`: engine times `(0, b - a)` of `timeReflection b` are
  original times `(a, b)`.
- `LocalFlowLimit.parabolicCoefficientConvergence_backward_of_subset`,
  `LocalFlowLimit.hasDerivAt_pullbackFun_backward_Ioo`,
  `LocalFlowLimit.exists_eventual_density_bound_of_subset`: the coefficient hypotheses, the
  pulled-back conjugate heat equation and the local scalar bound in the engine time
  `timeReflection b`, for densities on `(a, b)`.
- `LocalFlowLimit.exists_density_smooth_limit_of_subset`: **the time-localized conjugate-density
  limit.** All the hypotheses and conclusions of `exists_density_smooth_limit` (including `C^∞`
  convergence on compacts in every smooth chart), with the slab `((s + t)/2, t)` replaced by
  `(a, b)` in the hypotheses on `u` and in every conclusion.
- `LocalFlowLimit.exists_density_smooth_limit_of_subset_of_total_mass`: the same under a bound on
  the total slice mass on `(a, b)`.
-/

open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Measure
open RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal Pointwise

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

namespace Parabolic

/-- **Mixed jets under the time translation `τ ↦ c + τ`.** If the mixed jets (spatial
`iteratedFDeriv` of time `iteratedDerivWithin`) of `G n` converge uniformly on
`[c + a, c + b] × K`, then those of `τ ↦ G n (c + τ)` converge uniformly on `[a, b] × K`: by
`iteratedDerivWithin_comp_const_add` they are the translated jets. -/
theorem tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_add
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G : ℕ → ℝ → V → F) (G₀ : ℝ → V → F) (c a b : ℝ) (K : Set V) (q r : ℕ)
    (h : TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G n t y)
        (Icc (c + a) (c + b)) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G₀ t y)
        (Icc (c + a) (c + b)) z.1) z.2) atTop (Icc (c + a) (c + b) ×ˢ K)) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G n (c + t) y)
        (Icc a b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G₀ (c + t) y)
        (Icc a b) z.1) z.2) atTop (Icc a b ×ˢ K) := by
  have key : ∀ (G' : ℝ → V → F) (z : ℝ × V),
      iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G' (c + t) y) (Icc a b) z.1)
          z.2 =
        iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => G' t y)
          (Icc (c + a) (c + b)) (c + z.1)) z.2 := by
    intro G' z
    congr 1
    funext y
    have h1 := congrFun (iteratedDerivWithin_comp_const_add (n := q) (s := Icc a b)
      (f := fun t => G' t y) c) z.1
    rw [vadd_Icc] at h1
    exact h1
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz
  rw [key, key]
  exact hn (c + z.1, z.2) ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

/-- Engine times `(0, b - a)` of the time reflection at `b` are original times `(a, b)`. -/
theorem preimage_timeReflection_sub_Ioo (a b : ℝ) :
    timeReflection b ⁻¹' Ioo 0 (b - a) = Ioo a b := by
  ext σ
  simp only [mem_preimage, timeReflection_apply, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

section Translation

universe uE uH uN

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H N]

/-- **The coefficient hypotheses under a time translation.** If the families `m n → m₀`,
`P n → P₀` satisfy the coefficient hypotheses over engine times `(0, T)`, then for `c ≥ 0` and
`c + T' ≤ T` the translated families `τ ↦ m n (c + τ)`, `τ ↦ P n (c + τ)` satisfy them over
engine times `(0, T')`: every closed cylinder `[a, b] ⊆ (0, T')` is carried to
`[c + a, c + b] ⊆ (0, T)`, and the chart coefficients of the translated families are the
translated chart coefficients. -/
theorem ParabolicCoefficientConvergence.comp_const_add [IsManifold I ∞ N] {W : Opens N} {T : ℝ}
    {m : ℕ → ℝ → SmoothRiemannianMetric I W} {m₀ : ℝ → SmoothRiemannianMetric I W}
    {P : ℕ → ℝ → W → ℝ} {P₀ : ℝ → W → ℝ}
    (h : ParabolicCoefficientConvergence W T m m₀ P P₀) {c T' : ℝ} (hc : 0 ≤ c)
    (hT' : c + T' ≤ T) :
    ParabolicCoefficientConvergence W T' (fun n τ => m n (c + τ)) (fun τ => m₀ (c + τ))
      (fun n τ => P n (c + τ)) (fun τ => P₀ (c + τ)) where
  contDiffOn := by
    intro p a b ha hab hb
    have h' := h.contDiffOn p (a := c + a) (b := c + b) (by linarith) (by linarith)
      (by linarith)
    have he : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (c + z.1, z.2)) :=
      (contDiff_const.add contDiff_fst).prodMk contDiff_snd
    have hm : MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => (c + z.1, z.2))
        (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
        (Icc (c + a) (c + b) ×ˢ
          ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) :=
      fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    refine ⟨fun n => ⟨fun i j => (((h'.1 n).1 i j).comp he.contDiffOn hm).congr
          fun z _ => ?_, ((h'.1 n).2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
        ((h'.1 n).2.2.comp he.contDiffOn hm).congr fun z _ => ?_⟩,
      fun i j => ((h'.2.1 i j).comp he.contDiffOn hm).congr fun z _ => ?_,
      (h'.2.2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
      (h'.2.2.2.comp he.contDiffOn hm).congr fun z _ => ?_⟩ <;>
    simp only [Function.comp_apply, parabolicChartPrincipalCoefficient,
      parabolicChartDriftCoefficient, parabolicChartChristoffelCoefficient,
      parabolicChartPotentialCoefficient, euclideanChartPoint, parabolicPoint_time,
      parabolicPoint_space]
  tendstoUniformlyOn := by
    intro p a b ha hab hb K hK hKt q k
    have hj := h.tendstoUniformlyOn p (a := c + a) (b := c + b) (by linarith) (by linarith)
      (by linarith) hK hKt q k
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have h1 := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_add
        (fun n τ w => parabolicChartPrincipalCoefficient (m n) p i j (parabolicPoint τ w))
        (fun τ w => parabolicChartPrincipalCoefficient m₀ p i j (parabolicPoint τ w))
        c a b K q k (hj.1 i j)
      simp only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at h1 ⊢
      exact h1
    · have h1 := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_add
        (fun n τ w => ∑ l, parabolicChartDriftCoefficient (m n) p l (parabolicPoint τ w) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ l)
        (fun τ w => ∑ l, parabolicChartDriftCoefficient m₀ p l (parabolicPoint τ w) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ l)
        c a b K q k hj.2.1
      simp only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
        parabolicChartChristoffelCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at h1 ⊢
      exact h1
    · have h1 := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_add
        (fun n τ w => parabolicChartPotentialCoefficient (I := I) (P n) p (parabolicPoint τ w))
        (fun τ w => parabolicChartPotentialCoefficient (I := I) P₀ p (parabolicPoint τ w))
        c a b K q k hj.2.2
      simp only [parabolicChartPotentialCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at h1 ⊢
      exact h1
  elliptic := by
    intro p a b ha hab hb K hK hKt
    obtain ⟨ell, hell, he⟩ := h.elliptic p (a := c + a) (b := c + b) (by linarith)
      (by linarith) (by linarith) hK hKt
    refine ⟨ell, hell, he.mono fun n hn τ hτ w hw => ?_⟩
    have h1 := hn (c + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ w hw
    simp only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
      parabolicPoint_space] at h1 ⊢
    exact h1

end Translation

end Parabolic

open Parabolic

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- **The coefficient hypotheses for the pulled-back conjugate heat equation on a sub-slab.**
For `(s + t)/2 ≤ a` and `b ≤ t`, in the engine time `τ = b - σ ∈ (0, b - a)`, the metric families
`τ ↦ pullback n (b - τ)` with potentials `-R_{pullback n (b - τ)}` converge to
`τ ↦ limit (b - τ)` with potential `-R_{limit (b - τ)}` in the sense of
`ParabolicCoefficientConvergence`: they are the backward families of
`parabolicCoefficientConvergence_backward` translated by `t - b`
(`ParabolicCoefficientConvergence.comp_const_add`). For `a = (s + t)/2`, `b = t` these are the
families of `parabolicCoefficientConvergence_backward`. -/
theorem parabolicCoefficientConvergence_backward_of_subset [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {a b : ℝ} (ha : (s + t) / 2 ≤ a) (hb : b ≤ t) :
    ParabolicCoefficientConvergence L.domain (b - a)
      (fun n τ => L.pullback n (b - τ)) (fun τ => L.limit (b - τ))
      (fun n τ x => -metricScalarAt (L.pullback n (b - τ)) x)
      (fun τ x => -metricScalarAt (L.limit (b - τ)) x) := by
  have h := (L.parabolicCoefficientConvergence_backward hS hslab hreg).comp_const_add
    (c := t - b) (T' := b - a) (by linarith) (by linarith)
  have e : ∀ τ : ℝ, t - (t - b + τ) = b - τ := fun τ => by ring
  simpa only [e] using h

/-- **The pulled-back conjugate heat equation on a slab, in engine time.** If the `u i` solve the
conjugate heat equation `-∂_σ u = Δ_{g(σ)} u - R_{g(σ)} u` on `(a, b)`, the pulled-back functions
solve `∂_τ w = Δ_{m(τ)} w - R_{m(τ)} w` in the engine time `τ = b - σ ∈ (0, b - a)`, with
`m(τ) = pullback k (b - τ)`. No inequality between `(a, b)` and the window is needed. For
`a = (s + t)/2`, `b = t` this is `hasDerivAt_pullbackFun_backward`. -/
theorem hasDerivAt_pullbackFun_backward_Ioo [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ) {a b : ℝ}
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo a b ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo a b, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ) (k : ℕ) :
    ∀ τ ∈ Ioo 0 (b - a), ∀ x : L.domain,
      HasDerivAt (fun τ' => L.pullbackFun u k ((timeReflection b).symm τ', x.val))
        (laplacian (LeviCivita (L.pullback k (b - τ))) (L.pullback k (b - τ))
            (fun z : L.domain => L.pullbackFun u k ((timeReflection b).symm τ, z.val)) x +
          -metricScalarAt (L.pullback k (b - τ)) x *
            L.pullbackFun u k ((timeReflection b).symm τ, x.val)) τ := by
  intro τ hτ x
  have hσ : b - τ ∈ Ioo a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hslice : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u (L.sub k) (b - τ)) univ :=
    (hu k).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      fun z _ => ⟨hσ, mem_univ z⟩
  have hlap := laplacian_localPull_of_contMDiffOn (g (L.sub k) (b - τ)) (L.domainMap k)
    (L.isLocalDiffeomorph_domainMap k) isOpen_univ hslice x (mem_univ _)
  have hR := metricScalarAt_localPull (g (L.sub k) (b - τ)) (L.domainMap k)
    (L.isLocalDiffeomorph_domainMap k) x
  rw [← L.pullback_eq_localPullMetric] at hlap hR
  have hd := (hPDE k (b - τ) hσ (L.domainMap k x)).comp τ ((hasDerivAt_id' τ).const_sub b)
  have key : laplacian (LeviCivita (L.pullback k (b - τ))) (L.pullback k (b - τ))
        (fun z : L.domain => L.pullbackFun u k ((timeReflection b).symm τ, z.val)) x +
      -metricScalarAt (L.pullback k (b - τ)) x *
        L.pullbackFun u k ((timeReflection b).symm τ, x.val) =
      -(laplacian (LeviCivita (g (L.sub k) (b - τ))) (g (L.sub k) (b - τ))
          (u (L.sub k) (b - τ)) (L.domainMap k x) -
        metricScalarAt (g (L.sub k) (b - τ)) (L.domainMap k x) *
          u (L.sub k) (b - τ) (L.domainMap k x)) * -1 := by
    change laplacian (LeviCivita (L.pullback k (b - τ))) (L.pullback k (b - τ))
        (u (L.sub k) (b - τ) ∘ L.domainMap k) x +
      -metricScalarAt (L.pullback k (b - τ)) x * u (L.sub k) (b - τ) (L.domainMap k x) = _
    rw [hlap, hR]
    ring
  rw [key]
  exact hd

/-- **The local scalar bound for pulled-back conjugate heat densities on a sub-slab.** Let the
original flows be solutions on an interval containing the convergence window, let
`(s + t)/2 ≤ a`, `b ≤ t`, and let `u i ≥ 0` be smooth solutions of the conjugate heat equation on
`(a, b)` whose slice masses on the chart images `chart_k(domain)` are at most `M₀`. Then in the
engine time `τ = b - σ` the pulled-back functions are eventually uniformly bounded on every chart
cylinder `[τ₁, τ₂] × B̄(x₀, r')` with `0 < τ₀ < τ₁ < τ₂ < b - a` and `B̄(x₀, ρ) ⊆ U_p`,
`r' < ρ ≤ 1`. This is `exists_eventual_density_bound` with the reflection at `b` and the horizon
`b - a`. -/
theorem exists_eventual_density_bound_of_subset [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {a b : ℝ} (ha : (s + t) / 2 ≤ a) (hb : b ≤ t)
    (u : ∀ i, ℝ → M i → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo a b ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo a b, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ)
    (hu0 : ∀ k, ∀ σ ∈ Ioo a b, ∀ x, 0 ≤ u (L.sub k) σ x)
    (hmass : ∀ k, ∀ σ ∈ Ioo a b,
      ∫⁻ x in Subtype.val '' (L.chart k '' (L.domain : Set L.Q)), ENNReal.ofReal (u (L.sub k) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀)
    (p : L.domain) {τ₀ τ₁ τ₂ ρ r' : ℝ} (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ < b - a) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hrρ : r' < ρ)
    (hball : closedBall x₀ ρ ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ M' : ℝ≥0, ∀ᶠ n in atTop, ∀ τ ∈ Icc τ₁ τ₂, ∀ w ∈ closedBall x₀ r',
      |L.pullbackFun u n ((timeSpacetimeChart 𝓘(ℝ, E) (timeReflection b) L.domain p).symm
        (τ, w))| ≤ M' := by
  have hwin : ∀ τ ∈ Icc τ₀ τ₂, b - τ ∈ Ioo a b := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1, hτ₀]⟩
  obtain ⟨δ, hδ, hdens⟩ := L.exists_eventual_chartDensity_lower_bound (c := b - τ₂)
    (J := Icc τ₀ τ₂) (by linarith) (by linarith) (fun τ => b - τ)
    (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1, hτ₀]⟩) p (isCompact_closedBall x₀ ρ)
    hball
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (L.pullbackFun u n)
      ((timeReflection b ⁻¹' Ioo 0 (b - a)) ×ˢ (L.domain : Set L.Q)) := by
    rw [preimage_timeReflection_sub_Ioo]
    exact L.contMDiffOn_pullbackFun u hu n
  have hKt : (toEuclidean (E := E)) ⁻¹' closedBall x₀ ρ ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
    intro w hw
    have hh := hball hw
    change (toEuclidean (E := E)).symm ((toEuclidean (E := E)) w) ∈
      (extChartAt 𝓘(ℝ, E) p).target at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  refine exists_eventual_bound_of_chart_mass (contDiff_timeReflection_symm b)
    (L.parabolicCoefficientConvergence_backward_of_subset hS hslab hreg ha hb) (L.pullbackFun u)
    hf (L.hasDerivAt_pullbackFun_backward_Ioo u hu hPDE) p x₀ hτ₀ hτ₀₁ hτ₁₂ hτ₂ hρ hρ1 hrρ hball
    (fun n τ w => chartDensityOnE (L.pullback n (b - τ)) p ((toEuclidean (E := E)).symm w))
    hδ hM₀ (Eventually.of_forall fun n τ hτ w _ => hu0 n (b - τ) (hwin τ hτ) _)
    (hdens.mono fun n hn τ hτ w hw => hn τ hτ w (ball_subset_closedBall hw))
    (Eventually.of_forall fun n τ hτ => ?_)
  let _ : MeasurableSpace L.domain := borel L.domain
  have _ : BorelSpace L.domain := ⟨rfl⟩
  have hσ := hwin τ hτ
  have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u (L.sub n) (b - τ)) :=
    contMDiffOn_univ.mp ((hu n).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      fun z _ => ⟨hσ, mem_univ z⟩)
  have hmeas : Measurable fun x : L.domain => u (L.sub n) (b - τ) (L.domainMap n x) :=
    (hslice.continuous.comp (L.contMDiff_domainMap n).continuous).measurable
  have h1 := lintegral_euclidean_chartDensity_le (L.pullback n (b - τ)) p
    (isCompact_closedBall x₀ ρ) hKt ball_subset_closedBall
    (fun x => u (L.sub n) (b - τ) (L.domainMap n x)) hmeas
  have h2 := setLIntegral_image_of_injective_local_isometry (L.pullback n (b - τ))
    (g (L.sub n) (b - τ)) (L.domainMap n) (L.isLocalDiffeomorph_domainMap n)
    (L.injective_domainMap n) (L.pullback_inner_domainMap n (b - τ)) univ
    (fun x => ENNReal.ofReal (u (L.sub n) (b - τ) x))
  rw [Measure.restrict_univ, L.image_domainMap_univ] at h2
  exact h1.trans (h2.symm.le.trans (hmass n (b - τ) hσ))

/-- **Smooth limits of pulled-back conjugate heat densities on a sub-slab** (Bamler, the
convergence step of Claim 9.23.4(a) on `(a, b)`, a local form of Theorem 9.21(e),(f); as used in
Claims 9.23.4(a) and 9.23.8(a)). Let `L` be a local flow limit whose original flows are Ricci
flows on a time interval `D` containing the convergence window `[(s + t)/2, t]`, let
`(s + t)/2 ≤ a < b ≤ t`, and let `u i ≥ 0` be smooth on
`(a, b) × M i`, solve the conjugate heat equation `-∂_σ u = Δ_{g(σ)} u - R_{g(σ)} u` there, and
have slice masses `∫_{chart_k(domain)} u_{sub k}(σ, ·) dg_{sub k}(σ) ≤ M₀` on the chart images
for `σ ∈ (a, b)`. Then there are a strictly increasing `φ` and `v : ℝ × Q → ℝ`, smooth and
nonnegative on `S = (a, b) × domain`, such that the pull-backs
`(σ, q) ↦ u_{sub (φ n)}(σ, chart_{φ n} q)` converge to `v` locally uniformly on `S`, uniformly on
compacts of `S`, and in `C^∞` on compacts in every smooth chart of `ℝ × Q`; and `v` solves the
conjugate heat equation of the limit flow on `S`. For `a = (s + t)/2`, `b = t` this is
`exists_density_smooth_limit`. -/
theorem exists_density_smooth_limit_of_subset [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {a b : ℝ} (ha : (s + t) / 2 ≤ a) (hab : a < b) (hb : b ≤ t)
    (u : ∀ i, ℝ → M i → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo a b ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo a b, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ)
    (hu0 : ∀ k, ∀ σ ∈ Ioo a b, ∀ x, 0 ≤ u (L.sub k) σ x)
    (hmass : ∀ k, ∀ σ ∈ Ioo a b,
      ∫⁻ x in Subtype.val '' (L.chart k '' (L.domain : Set L.Q)), ENNReal.ofReal (u (L.sub k) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ (L.domain : Set L.Q)) ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
        (Ioo a b ×ˢ (L.domain : Set L.Q)) ∧
      (∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
        TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.Q) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts
          (c.target ∩ c.symm ⁻¹' (Ioo a b ×ˢ (L.domain : Set L.Q)))
          (fun n z => L.pullbackFun u (φ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      (∀ σ ∈ Ioo a b, ∀ x : L.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
            metricScalarAt (L.limit σ) x * v (σ, x.val))) σ) ∧
      ∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ v z := by
  have : Nonempty L.domain := ⟨⟨L.center, L.center_mem⟩⟩
  have hS' : (timeReflection b ⁻¹' Ioo 0 (b - a)) ×ˢ (L.domain : Set L.Q) =
      Ioo a b ×ˢ (L.domain : Set L.Q) := by
    rw [preimage_timeReflection_sub_Ioo]
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (L.pullbackFun u n)
      ((timeReflection b ⁻¹' Ioo 0 (b - a)) ×ˢ (L.domain : Set L.Q)) := by
    rw [hS']
    exact L.contMDiffOn_pullbackFun u hu n
  obtain ⟨φ, v, hφ, hvs, hvl, hvc, hvch, hvpde, hvpos⟩ :=
    exists_smooth_limit_of_parabolic_family L.domain (timeReflection b)
      (contDiff_timeReflection b) (contDiff_timeReflection_symm b) (by linarith : 0 < b - a)
      (L.parabolicCoefficientConvergence_backward_of_subset hS hslab hreg ha hb)
      (L.pullbackFun u) hf (L.hasDerivAt_pullbackFun_backward_Ioo u hu hPDE)
      (fun p _ _ _ _ _ x₀ hτ₀ hτ₀₁ hτ₁₂ hτ₂ hρ hρ1 hrρ hball =>
        L.exists_eventual_density_bound_of_subset hS hslab hreg ha hb u hM₀ hu hPDE hu0 hmass p
          x₀ hτ₀ hτ₀₁ hτ₁₂ hτ₂ hρ hρ1 hrρ hball)
  rw [hS'] at hvs hvl hvc hvch hvpos
  refine ⟨φ, v, hφ, hvs, hvl, hvc, hvch, fun σ hσ x => ?_,
    hvpos fun n z hz => hu0 n z.1 hz.1 _⟩
  have hτ : b - σ ∈ Ioo 0 (b - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have h := (hvpde (b - σ) hτ x).comp σ ((hasDerivAt_id' σ).const_sub b)
  simp only [Function.comp_def, timeReflection_symm_apply, sub_sub_cancel] at h
  convert h using 1
  ring

/-- **Smooth limits of pulled-back conjugate heat densities of bounded total mass on a
sub-slab.** The form of `exists_density_smooth_limit_of_subset` for densities whose total slice
masses on `M (sub k)` are at most `M₀` for `σ ∈ (a, b)` (e.g. conjugate heat kernels, or
densities of probability measures on the base balls of a chart flow limit). For
`a = (s + t)/2`, `b = t` this is `exists_density_smooth_limit_of_total_mass`. -/
theorem exists_density_smooth_limit_of_subset_of_total_mass [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {a b : ℝ} (ha : (s + t) / 2 ≤ a) (hab : a < b) (hb : b ≤ t)
    (u : ∀ i, ℝ → M i → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo a b ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo a b, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ)
    (hu0 : ∀ k, ∀ σ ∈ Ioo a b, ∀ x, 0 ≤ u (L.sub k) σ x)
    (hmass : ∀ k, ∀ σ ∈ Ioo a b,
      ∫⁻ x, ENNReal.ofReal (u (L.sub k) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ (L.domain : Set L.Q)) ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
        (Ioo a b ×ˢ (L.domain : Set L.Q)) ∧
      (∀ K, K ⊆ Ioo a b ×ˢ (L.domain : Set L.Q) → IsCompact K →
        TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.Q) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts
          (c.target ∩ c.symm ⁻¹' (Ioo a b ×ˢ (L.domain : Set L.Q)))
          (fun n z => L.pullbackFun u (φ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      (∀ σ ∈ Ioo a b, ∀ x : L.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
            metricScalarAt (L.limit σ) x * v (σ, x.val))) σ) ∧
      ∀ z ∈ Ioo a b ×ˢ (L.domain : Set L.Q), 0 ≤ v z :=
  L.exists_density_smooth_limit_of_subset hS hslab hreg ha hab hb u hM₀ hu hPDE hu0
    fun k σ hσ => (setLIntegral_le_lintegral _ _).trans (hmass k σ hσ)

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
