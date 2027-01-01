/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRadialNull

/-! # The radial slice limit over its children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5915–5949. The frozen child `CodimTwoRadialSliceLimitStatement E n` of
`CodimTwoRadialNull.lean` is closed here (`codimTwoRadialSliceLimit_of_children`) over:

* new: `CodimTwoRegularSliceAtAgeStatement E n` (Paper II, Theorems 9.31 and 9.58, at the
  single time `-a`, with `eq_M_minus_V_i_0`): the whole regular slice `ℛ_{-a}` is the target
  `(N, g)` of a slice convergence `SliceConvergence` (Lane B's structure) along `φ`, the limit
  measure is `ν^∞_{-a} = v dg` on it with `∫ v dg < ∞`, and the regular-scale row points
  outside the chart image of a compact `K` carry at most `ν^∞(Kᶜ) + ε`;
* reused: `StrongSplittingSliceCompactnessStatement E (n - 1)` (the compactness child of
  `Thm_limit_from_strong_splitting`), which yields the coordinate limit `y∞` on `N`;
* new: `CodimTwoAlmostConeSliceStatement E n` (`Thm_limit_from_almost_cone` with `k = n - 1`,
  read on one slice convergence and along a given coordinate limit `y∞`): after a further
  subsequence `qᵢ ∘ ψᵢ → q∞` locally uniformly, with `|∇q∞|² = 4q∞` and
  `∇²q∞ = 2g - 2 Σ dy∞ ⊗ dy∞` (`eq_q_infty_idenitities`).

Only one age `a` is needed, so the slice-wise statements suffice: no space-time subsequence
compatible across times is used.

Proved here: `ν^∞ ≪ dg` and `ν^∞(N) < ∞` (the measure is `dg.withDensity v`),
`q∞ = |∇q∞|²/4 ≥ 0`, and `∇²q∞ ≠ 0` at every point (`hessTensorAt_ne_zero_of_eq`): the
`n - 1` covectors `dy∞_j` have a common nonzero kernel vector `w` in the `n`-dimensional
tangent space, and `∇²q∞(w, w) = 2|w|² > 0`. This holds also where `q∞ = 0`.

Note: the qᵢ themselves need not be nonnegative, so `q∞ ≥ 0` is not proved as a limit of
nonnegative functions; it comes from the identity `|∇q∞|² = 4q∞`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (the regular slice, lines 5915–5949; Paper II Theorems 9.31 and 9.58;
`eq_M_minus_V_i_0`).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to
zero, at an age `a ∈ (1, 2)` with `ν^∞_{-a}(𝒮_{-a}) = 0`, there are an `n`-manifold `(N, g)`
(the regular part `ℛ_{-a}` with `g∞_{-a}`), a slice convergence along `φ` of the rows at time
`Tᵢ - a` onto `(N, g)`, and a density `v` (condition (5) of a regular chart:
`ν^∞_{-a} = v dg` on `ℛ_{-a}`) of finite total mass, such that the regular-scale row points
outside the chart image of a compact `K` carry, eventually, at most `ν^∞(Kᶜ) + ε`.

Why true: `ℛ_{-a}` is an open subset of the complete separable slice, hence a Hausdorff
σ-compact `n`-manifold; the smooth convergence on `ℛ` restricted to time `-a` is a
`SliceConvergence` (curvature-radius and kernel floors on compacta, since the limit kernel is
positive on `ℛ`); `∫ v dg = ν^∞(ℛ_{-a}) ≤ 1`. Row points with `r_Rm ≥ r₀` and `K ≥ δ₀` lie
at bounded distance and converge into the compact set
`{r_Rm ≥ r₀/2, v ≥ δ₀/2} ⊆ ℛ_{-a}` (noncollapsing gives total boundedness), eventually inside
the chart image of a compact `K' ⊇ K`; the chart images of `K' \ K` carry
`ν^∞(K' \ K) + o(1) ≤ ν^∞(Kᶜ) + o(1)` by the convergence of densities and volume forms. -/
def CodimTwoRegularSliceAtAgeStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, SingularNullAt R (-a) →
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) φ (-a) g) (v : N → ℝ≥0∞),
          (∫⁻ z, v z ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            (𝓡 n) N g) ≠ ⊤ ∧
          ∀ r₀ δ₀ : ℝ, 0 < r₀ → 0 < δ₀ → ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ i in atTop, (X (φ i)).sliceMeasure ((X (φ i)).T - a)
              ((X (φ i)).regularScaleSet r₀ δ₀ ((X (φ i)).T - a) \ L.chart i '' K) ≤
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  (𝓡 n) N g).withDensity v Kᶜ + ENNReal.ofReal ε

variable (E) in
/-- **Child (`Thm_limit_from_almost_cone` on one slice, `k = n - 1`, `Δ = 1`;
`eq_q_infty_idenitities`, line 5751, from `Prop_construction_almost_radial`).** Along an
`𝔽`-limit of bad rows with tolerances tending to zero, strong splitting maps `yⁱ`, and almost
staticity and selfsimilarity at `δᵢ → 0`, let `L` be a slice convergence at time `-a`,
`a ∈ (1, 2)`, onto an `n`-manifold `(N, g)` and `y∞` a coordinate limit of the `yⁱ` along `ψ`.
Then along a further subsequence `ψ'` the radial functions
`qᵢ = 4a(fᵢ - Wᵢ) - Σ (yⁱ_j)²` at time `Tᵢ - a` converge, composed with the charts, uniformly
on compacta to a smooth `q∞`, with `|∇q∞|² = 4q∞` and `∇²q∞ = 2g - 2 Σ dy∞_j ⊗ dy∞_j`.

Why true: `fᵢ → f∞` locally smoothly by the kernel bounds on chart images (density floor,
Gaussian upper bound) and interior parabolic estimates (curvature-radius floor), and
`Wᵢ → W∞` after a subsequence (`-Y ≤ Wᵢ ≤ 0`); the integral bounds
`eq_almost_radial_1` and `eq_almost_radial_3` of `Prop_construction_almost_radial` tend to
zero with `δᵢ, εᵢ`, are transferred to chart images by the density floor and to the slice
`-a` by time-Lipschitz interior estimates (as for the Hessian child of Theorem 15.50), and
pass to the smooth limit, giving the identities pointwise. All identities are local, so they
hold on any slice convergence target. -/
def CodimTwoAlmostConeSliceStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L : SliceConvergence (fun i => (X i).toLimitRow) φ (-a) g) (ψ : ℕ → ℕ),
        StrictMono ψ → ∀ yinf : Fin (codimTwoSplitDim n) → N → ℝ,
        L.CoordinateLimit y ψ yinf →
        ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ q : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q ∧
          (∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ K,
            |(X (φ (ψ (ψ' k)))).radial (y (φ (ψ (ψ' k)))) ((X (φ (ψ (ψ' k)))).T - a)
              (L.chart (ψ (ψ' k)) z) - q z| ≤ ε) ∧
          (∀ z, g.inner z (gradientFun g q z) (gradientFun g q z) = 4 * q z) ∧
          (∀ z (v w : TangentSpace (𝓡 n) z), hessTensorAt g q z (vec2 v w) =
            2 * g.inner z v w - 2 * ∑ j, g.inner z (gradientFun g (yinf j) z) v *
              g.inner z (gradientFun g (yinf j) z) w)

/-! ## Glue -/

/-- **`∇²q ≠ 0` from `∇²q = 2g - 2 Σ_{j < k} dy_j ⊗ dy_j` with `k < d`.** The `k` covectors
`dy_j` have a common nonzero kernel vector `w`, and `∇²q(w, w) = 2|w|² > 0`. -/
theorem hessTensorAt_ne_zero_of_eq {d k : ℕ} (hk : k < d) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (q : N → ℝ) (yy : Fin k → N → ℝ) (z : N)
    (h : ∀ v w : TangentSpace (𝓡 d) z, hessTensorAt g q z (vec2 v w) =
      2 * g.inner z v w - 2 * ∑ j, g.inner z (gradientFun g (yy j) z) v *
        g.inner z (gradientFun g (yy j) z) w) :
    hessTensorAt g q z ≠ 0 := by
  intro h0
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 d) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
  let Λ : TangentSpace (𝓡 d) z →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun j => (g.inner z (gradientFun g (yy j) z)).toLinearMap
  have hfin : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (TangentSpace (𝓡 d) z) := by
    rw [Module.finrank_fin_fun]
    change k < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
    rw [finrank_euclideanSpace_fin]
    exact hk
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  have hwj : ∀ j, g.inner z (gradientFun g (yy j) z) w = 0 := fun j =>
    congrFun (LinearMap.mem_ker (f := Λ).mp hw) j
  have h1 : hessTensorAt g q z (vec2 w w) = 2 * g.inner z w w := by
    rw [h w w]
    simp only [hwj, mul_zero, Finset.sum_const_zero, sub_zero]
  have h2 : hessTensorAt g q z (vec2 w w) = 0 := by
    rw [h0]
    rfl
  have h3 := g.pos z w hw0
  linarith

/-- **The radial slice limit over its children.** -/
theorem codimTwoRadialSliceLimit_of_children {n : ℕ}
    (hA : CodimTwoRegularSliceAtAgeStatement.{u} E n)
    (hC : StrongSplittingSliceCompactnessStatement.{u} E (codimTwoSplitDim n))
    (hB : CodimTwoAlmostConeSliceStatement.{u} E n) :
    CodimTwoRadialSliceLimitStatement.{u} E n := by
  intro hne hdim Y X y δ hlim hδ hsplit hstat hself φ R C hL a ha hnull
  obtain ⟨N, _, _, _, _, _, g, L, v, hv, hmass⟩ := hA hdim Y X hlim φ R C hL a ha hnull
  obtain ⟨ψ, hψ, yinf, hyinf⟩ := hC Y (fun i => (X i).toLimitRow) y hlim hsplit φ hL.1 (-a)
    (by linarith [ha.1]) n N g hdim.symm L
  obtain ⟨ψ', hψ', q, hq, hconv, hgrad, hhess⟩ :=
    hB hdim Y X y δ hlim hδ hsplit hstat hself φ R C hL a ha N g L ψ hψ yinf hyinf
  have hn : 0 < n := hdim ▸ Nat.pos_of_ne_zero hne.out
  have hk : codimTwoSplitDim n < n := by
    simp only [codimTwoSplitDim]
    omega
  let _ : MeasurableSpace N := borel N
  exact ⟨{
    subseq := fun k => ψ (ψ' k)
    strictMono := hψ.comp hψ'
    dim := n
    Carrier := N
    metric := g
    limitMeasure :=
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g).withDensity v
    limitMeasure_ne_top := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hv
    absolutelyContinuous := withDensity_absolutelyContinuous _ _
    chart := fun k => L.chart (ψ (ψ' k))
    q := q
    q_smooth := hq
    radial_converges := hconv
    mass := fun r₀ δ₀ hr₀ hδ₀ K hK ε hε =>
      (hψ.comp hψ').tendsto_atTop.eventually (hmass r₀ δ₀ hr₀ hδ₀ K hK ε hε)
    nonneg := fun z => by
      have h1 := metric_inner_self_nonneg g z (gradientFun g q z)
      rw [hgrad z] at h1
      linarith
    hess_ne_zero := fun z => hessTensorAt_ne_zero_of_eq hk g q yinf z (hhess z) }⟩

end RicciFlow.Bamler.Structure
