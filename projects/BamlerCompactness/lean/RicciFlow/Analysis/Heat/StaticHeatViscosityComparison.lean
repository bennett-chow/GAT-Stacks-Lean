/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Geometry.Manifold.SmoothApprox
import RicciFlow.Analysis.Heat.StaticSemigroupApproximateIdentity
import RicciFlow.Analysis.Heat.StaticSemigroupInitial
import RicciFlow.Geometry.SquaredDistanceLaplacian

/-!
# Comparison principle for the static heat semigroup under a viscosity Laplacian bound

For a metric `g` on a compact connected boundaryless manifold `M`, let
`ν_{y,τ;0} = H_g(τ, y, ·) dg` be the static heat-kernel measure `staticHeatKernel g 0 τ y`.

- `integral_staticHeatKernel_le_of_viscosity`: **comparison principle.** If `f` is continuous and
  `Δ_g f ≤ c` holds in the viscosity sense at every point
  (`RicciFlow.Geometry.IsLaplacianLEViscosityAt`), then `∫ f dν_{y,τ;0} ≤ f(y) + c τ` for every
  `τ > 0`. No sign condition on `c` is assumed: at a minimum point of `f` the viscosity bound
  forces `0 ≤ c` (`IsLaplacianLEViscosityAt.nonneg_of_isLocalMin`). The proof is the first-time
  argument for `u(t, ·) - f - (c + δ) t`, where `u(t, x) = ∫ f dν_{x,t;0}` is a classical heat
  solution at positive times (`isHeatOnStationary_integral_staticHeatKernel`) and tends to `f`
  uniformly as `t → 0`.
- `integral_sqDist_staticHeatKernel_le`: for `Ric_g ≥ 0`, the sharp viscosity comparison
  `Δ_g d_g(O, ·)² ≤ 2n` (`RicciFlow.Geometry.isLaplacianLEViscosityAt_sqDist`) gives
  `∫ d_g(O, ·)² dν_{y,τ;0} ≤ d_g(O, y)² + 2nτ`.

These are the analytic inputs of the static case of Bamler, *Compactness theory of the space of
super Ricci flows*, Inventiones 2023, Theorem 3.36 (`H_n`-concentration), assembled in
`RicciFlow.Bamler.MetricFlow.SmoothFlowStaticConcentrationBound`.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `hasDerivAt_nonneg_of_le_left` from
`nonneg_of_hasDerivAt_of_le_left` in `Topology/Morse/Cancellation/Flow/CancelFlow.lean`. Changes: a
left-neighbourhood filter in place of an interval `Ico`.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] borelOf

/-- A differentiable function that is maximal from the left at `a` has nonnegative derivative. -/
private theorem hasDerivAt_nonneg_of_le_left {φ : ℝ → ℝ} {d a : ℝ} (hφ : HasDerivAt φ d a)
    (hle : ∀ᶠ s in 𝓝[<] a, φ s ≤ φ a) : 0 ≤ d := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hφ
  have hs' : Tendsto (slope φ a) (𝓝[<] a) (𝓝 d) :=
    hs.mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
  refine ge_of_tendsto hs' ?_
  filter_upwards [hle, self_mem_nhdsWithin] with s hs hsa
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [show s < a from hsa])

/-- **Comparison principle for the static heat semigroup.** On a compact connected
boundaryless manifold, if `f` is continuous and `Δ_g f ≤ c` holds in the viscosity sense at
every point, then for every `τ > 0` and `y`, `∫ f dν_{y,τ;0} ≤ f(y) + c τ`, where
`ν_{y,τ;0} = H_g(τ, y, ·) dg`. (The bound forces `0 ≤ c`; it is not assumed.) -/
theorem integral_staticHeatKernel_le_of_viscosity (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : Continuous f) {c : ℝ} (hvisc : ∀ x, IsLaplacianLEViscosityAt g f c x)
    {τ : ℝ} (hτ : 0 < τ) (y : M) :
    ∫ z, f z ∂staticHeatKernel g 0 τ y ≤ f y + c * τ := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  -- the viscosity bound at a minimum point of `f` forces `0 ≤ c`
  have hc : 0 ≤ c := by
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn ⟨y, mem_univ y⟩ hf.continuousOn
    exact (hvisc p).nonneg_of_isLocalMin (hp.isLocalMin univ_mem)
  have hfi : Integrable f (riemannianVolumeMeasure I M g) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y => hC y (mem_univ y))
  set u : ℝ → M → ℝ := fun t x => ∫ z, f z ∂staticHeatKernel g 0 t x with hu
  change u τ y ≤ f y + c * τ
  by_contra hcon
  push Not at hcon
  set δ : ℝ := (u τ y - f y - c * τ) / (2 * τ) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  set z : ℝ → M → ℝ := fun t x => u t x - f x - (c + δ) * t with hz
  have hηeq : z τ y = (u τ y - f y - c * τ) / 2 := by
    simp only [hz, hδ]
    field_simp
    ring
  set η : ℝ := z τ y with hη
  have hηpos : 0 < η := by rw [hηeq]; linarith
  -- uniform approximation at small times
  obtain ⟨ε₀, hε₀, happrox₀⟩ :=
    exists_pos_of_eventually_nhdsGE (eventually_dist_integral_staticHeatKernel_lt g hf hηpos)
  have happrox : ∀ t : ℝ, 0 ≤ t → t < ε₀ → ∀ x : M,
      dist (∫ y, f y ∂staticHeatKernel g 0 (0 + t) x) (f x) < η :=
    fun t ht0 htε x => happrox₀ t ht0 htε 0 x
  set t₀ : ℝ := min (ε₀ / 2) (τ / 2) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀τ : t₀ < τ := (min_le_right _ _).trans_lt (by linarith)
  have hsmall : ∀ t ∈ Ioc 0 t₀, ∀ x, z t x < η := by
    intro t ht x
    have hlt := happrox t ht.1.le (by linarith [min_le_left (ε₀ / 2) (τ / 2), ht.2]) x
    rw [zero_add, Real.dist_eq] at hlt
    have h1 : u t x - f x < η := (abs_lt.mp hlt).2
    have h2 : 0 ≤ (c + δ) * t := mul_nonneg (by linarith) ht.1.le
    change u t x - f x - (c + δ) * t < η
    linarith
  -- classical solution on `[t₀, τ + 1]`
  have hheat := isHeatOnStationary_integral_staticHeatKernel g ht₀pos
    (show t₀ ≤ τ + 1 by linarith) hfi
  obtain ⟨-, hjc, hss, heq⟩ := hheat
  -- the compact set of bad times in `[t₀, τ]` and its first time `ts`
  set S : Set (ℝ × M) := Icc t₀ τ ×ˢ (univ : Set M) with hS
  have hzc : ContinuousOn (fun q : ℝ × M => z q.1 q.2) S := by
    have hu' : ContinuousOn (fun q : ℝ × M => u q.1 q.2) S :=
      hjc.mono (prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl)
    exact (hu'.sub (hf.comp continuous_snd).continuousOn).sub
      ((continuous_const.mul continuous_fst).continuousOn)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_univ
  set K : Set (ℝ × M) := S ∩ (fun q : ℝ × M => z q.1 q.2) ⁻¹' Ici η with hK
  have hKc : IsCompact K :=
    hSc.of_isClosed_subset (hzc.preimage_isClosed_of_isClosed hSc.isClosed isClosed_Ici)
      inter_subset_left
  set A : Set ℝ := Prod.fst '' K with hA
  have hAc : IsCompact A := hKc.image continuous_fst
  have hτA : τ ∈ A :=
    ⟨(τ, y), ⟨⟨⟨ht₀τ.le, le_rfl⟩, mem_univ _⟩, show η ≤ z τ y from le_rfl⟩, rfl⟩
  set ts : ℝ := sInf A with hts
  obtain ⟨q, hqK, hq⟩ : ts ∈ A := hAc.sInf_mem ⟨τ, hτA⟩
  set p : M := q.2 with hp
  have htsI : ts ∈ Icc t₀ τ := hq ▸ hqK.1.1
  have hzp : η ≤ z ts p := hq ▸ hqK.2
  have hbdd : BddBelow A := hAc.bddBelow
  have ht₀ts : t₀ < ts := by
    rcases htsI.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hzp
      exact absurd (hsmall t₀ ⟨ht₀pos, le_rfl⟩ p) (not_lt.mpr hzp)
  have hbefore : ∀ t ∈ Ioo 0 ts, ∀ x, z t x < η := by
    intro t ht x
    by_cases htt : t ≤ t₀
    · exact hsmall t ⟨ht.1, htt⟩ x
    · push Not at htt
      by_contra hge
      push Not at hge
      have htA : t ∈ A := ⟨(t, x), ⟨⟨⟨htt.le, ht.2.le.trans htsI.2⟩, mem_univ _⟩, hge⟩, rfl⟩
      exact absurd (csInf_le hbdd htA) (not_le.mpr ht.2)
  have htsreg : ts ∈ Ioo t₀ (τ + 1) := ⟨ht₀ts, by linarith [htsI.2]⟩
  have hderiv : ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u ts) x) ts := by
    intro x
    have h := heq ts htsreg x
    simp only [zero_mul, add_zero] at h
    exact h
  -- at the first time, `z ts ·` is maximal at `p` with value `η`
  have hle_all : ∀ x, z ts x ≤ η := by
    intro x
    have hcont : ContinuousAt (fun s => z s x) ts :=
      ((hderiv x).continuousAt.sub continuousAt_const).sub
        (continuousAt_const.mul continuousAt_id)
    have ht : Tendsto (fun s => z s x) (𝓝[<] ts) (𝓝 (z ts x)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show 0 < ts by linarith)] with s hs
    exact (hbefore s hs x).le
  have hzeq : z ts p = η := le_antisymm (hle_all p) hzp
  -- the time derivative at `(ts, p)` is nonnegative
  have hzd : HasDerivAt (fun s => z s p) (laplacian (LeviCivita g) g (u ts) p - (c + δ)) ts := by
    have h1 : HasDerivAt (fun s => u s p - f p) (laplacian (LeviCivita g) g (u ts) p) ts :=
      (hderiv p).sub_const (f p)
    have h2 : HasDerivAt (fun s : ℝ => (c + δ) * s) (c + δ) ts := by
      simpa using (hasDerivAt_id ts).const_mul (c + δ)
    exact h1.sub h2
  have hnn := hasDerivAt_nonneg_of_le_left hzd (by
    filter_upwards [Ioo_mem_nhdsLT (show 0 < ts by linarith)] with s hs
    rw [hzeq]
    exact (hbefore s hs p).le)
  -- the viscosity inequality at `p` with the test function `u ts`
  have hmax : IsLocalMax (fun x => u ts x - f x) p :=
    Filter.Eventually.of_forall fun x => by
      have h := hle_all x
      rw [← hzeq] at h
      simp only [hz] at h
      change u ts x - f x ≤ u ts p - f p
      linarith
  have hvp := hvisc p (u ts) (hss ts ⟨htsI.1, by linarith [htsI.2]⟩) hmax
  linarith

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The squared Riemannian distance from a point is continuous. -/
private theorem continuous_sqDist (g : SmoothRiemannianMetric I M) (O : M) :
    Continuous fun z : M => (riemannianEDistOf (I := I) g O z).toReal ^ 2 := by
  let m : PseudoMetricSpace M := SmoothRiemannianMetric.toPseudoMetricSpace g
  have h : Continuous fun z : M => dist O z := continuous_const.dist continuous_id
  refine (h.congr fun z => ?_).pow 2
  rw [dist_edist, SmoothRiemannianMetric.toPseudoMetricSpace_edist]

/-- **The squared distance under the static heat semigroup.** For `Ric_g ≥ 0` on a compact
connected boundaryless `n`-manifold, the static heat evolution of the squared distance from a
point grows at most like the Euclidean one:
`∫ d_g(O, ·)² dν_{y,τ;0} ≤ d_g(O, y)² + 2nτ` for all `τ > 0`. -/
theorem integral_sqDist_staticHeatKernel_le (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    (O y : M) {τ : ℝ} (hτ : 0 < τ) :
    ∫ z, (riemannianEDistOf (I := I) g O z).toReal ^ 2 ∂staticHeatKernel g 0 τ y ≤
      (riemannianEDistOf (I := I) g O y).toReal ^ 2 + 2 * Module.finrank ℝ E * τ :=
  integral_staticHeatKernel_le_of_viscosity g (continuous_sqDist g O)
    (fun x => isLaplacianLEViscosityAt_sqDist g hg O x) hτ y

end RicciFlow.Analysis.Heat.SmoothKernel

end
