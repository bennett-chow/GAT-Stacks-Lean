/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatUnderFloorProof

/-! # Curvature interpolation over three children

`RowCurvatureInterpolationStatement` (child 3 of `CentredPastFlatUnderFloorProof.lean`) is
closed here over three generic children; the Landau–Kolmogorov route of its docstring is
split as follows.

* `ScalarLandauStatement` (pure real analysis): `|f| ≤ η`, `|f''| ≤ K` on `[0, τ]` give
  `|f'(0)| ≤ 2 √(η K) + 4 η / τ`.
* `CurvDerivGeodesicJetStatement` (Riemannian geometry, one metric on a closed manifold):
  for `g`-unit vectors `u₀, …, u_{j+4}` at `x`, the unit speed geodesic `γ` with
  `γ'(0) = u₀` and a parallel frame `E` along it with `E(0) = (u₁, …)` give
  `f(t) = ∇^j Rm(E(t))`, with `f'(0) = ∇^{j+1} Rm(u)`, `|f| ≤ |∇^j Rm|(γ t)`,
  `|f''| ≤ |∇^{j+2} Rm|(γ t)` and `d(x, γ t) ≤ t`.
* `CurvDerivNormLeOfUnitEvalStatement` (linear algebra in one fibre): a bound `B` on
  `|∇^k Rm(u)|` over `g`-unit tuples gives `|∇^k Rm| ≤ √(n^{k+4}) B`, `n = dim`.

Proved here: the one-step interpolation `curvDerivNorm_succ_le_of_ball` (over the three
children) and the parent `rowCurvatureInterpolation_of_children` by induction on `j ≤ m`,
on the balls `B(x, h - j h / (m + 1))`. The smallness threshold `η` depends only on `m`,
`C`, `h`, `ε` and `dim E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child I1a: the scalar Landau inequality on an interval** (pure real analysis). If
`f' = f₁`, `f₁' = f₂` on `[0, τ]` (two-sided derivatives), `|f| ≤ η` and `|f₂| ≤ K` there,
then `|f₁ 0| ≤ 2 √(η K) + 4 η / τ`.

*Why true (route).* For `σ ∈ (0, τ]`, Taylor with Lagrange remainder (or the mean value
inequality applied to `f₁ - f₁ 0`) gives `|f σ - f 0 - σ f₁ 0| ≤ K σ² / 2`, hence
`|f₁ 0| ≤ 2 η / σ + K σ / 2`. The hypotheses at `t = 0` give `η, K ≥ 0`. If `η = 0` then
`f = 0` on `[0, τ]` and `f₁ 0 = 0` (right derivative). If `K = 0` take `σ = τ`. Otherwise,
if `2 √(η / K) ≤ τ` take `σ = 2 √(η / K)`, giving `2 √(η K)`; else take `σ = τ`, where
`K τ / 2 < √(η K)`, giving `≤ √(η K) + 2 η / τ`. Mathlib: `taylor_mean_remainder_lagrange`
or `norm_image_sub_le_of_norm_deriv_le_segment'`. Size: 80–150 lines.

*Refute verdict.* Not vacuous (`f = η cos(√(K/η) t)` type examples are sharp up to the
constant). Junk: none; all objects are real functions with genuine derivatives on the
closed interval. The constant `4` (instead of `2`) leaves slack at the `σ = τ` branch. -/
def ScalarLandauStatement : Prop :=
  ∀ (f f₁ f₂ : ℝ → ℝ) (τ η K : ℝ), 0 < τ →
    (∀ t ∈ Icc 0 τ, HasDerivAt f (f₁ t) t) →
    (∀ t ∈ Icc 0 τ, HasDerivAt f₁ (f₂ t) t) →
    (∀ t ∈ Icc 0 τ, |f t| ≤ η) → (∀ t ∈ Icc 0 τ, |f₂ t| ≤ K) →
    |f₁ 0| ≤ 2 * Real.sqrt (η * K) + 4 * η / τ

/-- **Child I1b: the curvature jet along a geodesic with a parallel frame** (one smooth
metric on a closed manifold). For `g`-unit vectors `u : Fin (j + 1 + 4) → T_x M` there are a
curve `γ` from `x` and real functions `f, f₁, f₂` with `f' = f₁`, `f₁' = f₂` everywhere,
`f₁ 0 = ∇^{j+1} Rm (u)`, and for `t ≥ 0`: `d_g(x, γ t) ≤ t`, `|f t| ≤ |∇^j Rm|(γ t)` and
`|f₂ t| ≤ |∇^{j+2} Rm|(γ t)`.

*Why true (route).* `M` is closed, hence complete; let `γ(t) = exp_x(t u₀)`
(`intrinsicGeodesic`, unit speed, defined on `ℝ`; `intrinsicGeodesic_riemannianEDist_le`
gives `d(x, γ t) ≤ t`). Let `E₁, …, E_{j+4}` be parallel along `γ` with `E_a(0) = u_a`
(`IsMetricCompatible.exists_parallel_orthonormal_frame_on_interval` on `J = univ`; parallel
transport is isometric, so `|E_a| = 1`). Put `f(t) = ∇^j Rm(γ t)(E(t))`,
`f₁(t) = ∇^{j+1} Rm(γ t)(γ'(t), E(t))`, `f₂(t) = ∇^{j+2} Rm(γ t)(γ', γ', E)`.
`tensor_eval_deriv` (`TensorDerivativeAlong.lean`) differentiates `T(γ)(V)` as
`∇T(γ', V) + Σ T(…, ∇_{γ'} V_a, …)`; the correction terms vanish since `∇_{γ'} E_a = 0` and
`∇_{γ'} γ' = 0`. So `f₁ 0 = ∇^{j+1} Rm(x)(u)` (`Fin.cons_self_tail`), and `curv_apply_le`
with unit slots bounds `|f|`, `|f₂|`. If the library's `∇` slot convention is the last slot,
use `γ'(0) = u_last` instead; the statement does not depend on the convention.
Size: 250–400 lines (instance bridge for `intrinsicGeodesic`, frame smoothness for
`tensor_eval_deriv`, and the `curvCovDeriv (j + 1) = ∇ (curvCovDeriv j)` unfolding).

*Refute verdict.* Not vacuous (any closed manifold of positive dimension). Junk: if
`dim E = 0` there are no unit vectors and the statement is vacuous, harmlessly. Quantifiers:
`γ, f, f₁, f₂` depend on `u`, which is all the consumer needs. -/
def CurvDerivGeodesicJetStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (j : ℕ) (x : M)
    (u : Fin (j + 1 + 4) → TangentSpace 𝓘(ℝ, E) x),
    (∀ a, g.inner x (u a) (u a) = 1) →
    ∃ (γ : ℝ → M) (f f₁ f₂ : ℝ → ℝ), γ 0 = x ∧ f₁ 0 = curvCovDeriv g (j + 1) x u ∧
      (∀ t, HasDerivAt f (f₁ t) t) ∧ (∀ t, HasDerivAt f₁ (f₂ t) t) ∧
      ∀ t, 0 ≤ t → riemannianEDistOf g x (γ t) ≤ ENNReal.ofReal t ∧
        |f t| ≤ curvDerivNorm j g (γ t) ∧ |f₂ t| ≤ curvDerivNorm (j + 2) g (γ t)

/-- **Child I1c: the fibre norm from unit evaluations** (linear algebra at one point). If
`|∇^k Rm(u)| ≤ B` for every tuple of `g`-unit vectors `u`, then
`|∇^k Rm| ≤ √(n^{k+4}) B` with `n = dim E`.

*Why true (route).* Take a `g`-orthonormal basis `e` of `T_x M` (`exists_orthonormal_basis`
in `MetricComparison.lean`). `normSq0S` is the tensor-product inner product induced by `g`,
so `|T|² = Σ_{i : Fin (k+4) → Fin n} T(e_i)²` (compare
`normSq0S_two_eq_sum_sq_of_orthonormal`, `metricInverseInBasis_identity_of_orthonormal`);
each term is `≤ B²` and there are `n^{k+4}` terms; `B ≥ 0` because a unit tuple exists when
`n > 0`. If `n = 0`, every multilinear map with `k + 4 ≥ 1` slots on the zero space is `0`,
so both sides are `0`. Size: 100–200 lines.

*Refute verdict.* Not vacuous. Junk: the `n = 0` case is checked above. The factor
`√(n^{k+4})` is the Frobenius/operator comparison and is dimensional only. -/
def CurvDerivNormLeOfUnitEvalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (k : ℕ) (x : M)
    (B : ℝ),
    (∀ u : Fin (k + 4) → TangentSpace 𝓘(ℝ, E) x, (∀ a, g.inner x (u a) (u a) = 1) →
      |curvCovDeriv g k x u| ≤ B) →
    curvDerivNorm k g x ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (k + 4)) * B

/-! ## The one-step interpolation -/

/-- **One-step interpolation** (over children I1a–I1c). If `|∇^j Rm| ≤ η` and
`|∇^{j+2} Rm| ≤ K` on `B_g(x, ρ)`, then
`|∇^{j+1} Rm|(x) ≤ √(n^{j+5}) (2 √(η K) + 4 η / (ρ / 2))`. -/
theorem curvDerivNorm_succ_le_of_ball (hL : ScalarLandauStatement)
    (hJ : CurvDerivGeodesicJetStatement.{u} E) (hN : CurvDerivNormLeOfUnitEvalStatement.{u} E)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (j : ℕ) (x : M)
    {ρ η K : ℝ} (hρ : 0 < ρ)
    (hη : ∀ y, riemannianEDistOf g x y < ENNReal.ofReal ρ → curvDerivNorm j g y ≤ η)
    (hK : ∀ y, riemannianEDistOf g x y < ENNReal.ofReal ρ → curvDerivNorm (j + 2) g y ≤ K) :
    curvDerivNorm (j + 1) g x ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (j + 1 + 4)) *
        (2 * Real.sqrt (η * K) + 4 * η / (ρ / 2)) := by
  refine hN M g (j + 1) x _ fun u hu => ?_
  obtain ⟨γ, f, f₁, f₂, -, hf₁0, hf, hf₁, hγ⟩ := hJ M g j x u hu
  rw [← hf₁0]
  have hball : ∀ t ∈ Icc 0 (ρ / 2), riemannianEDistOf g x (γ t) < ENNReal.ofReal ρ :=
    fun t ht => (hγ t ht.1).1.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith [ht.2]))
  exact hL f f₁ f₂ (ρ / 2) η K (half_pos hρ) (fun t _ => hf t) (fun t _ => hf₁ t)
    (fun t ht => (hγ t ht.1).2.1.trans (hη _ (hball t ht)))
    (fun t ht => (hγ t ht.1).2.2.trans (hK _ (hball t ht)))

/-! ## The parent -/

/-- **`RowCurvatureInterpolationStatement` over its three children.** Induction on `j ≤ m`
on the balls `B(x, h - j ρ)`, `ρ = h / (m + 1)`: at `j = 0` the bound is the hypothesis
`|Rm| ≤ η`; the step applies `curvDerivNorm_succ_le_of_ball` at each point `y` of the
smaller ball on `B(y, ρ)`, with `K = C` (orders `j + 2 ≤ m + 1`), and chooses the previous
threshold so that `√(n^{j+5}) (2 √(δ C) + 8 δ / ρ) ≤ ε'` (continuity at `δ = 0`). -/
theorem rowCurvatureInterpolation_of_children (hL : ScalarLandauStatement)
    (hJ : CurvDerivGeodesicJetStatement.{u} E)
    (hN : CurvDerivNormLeOfUnitEvalStatement.{u} E) :
    RowCurvatureInterpolationStatement.{u} E := by
  intro m C h ε hh hε
  set ρ : ℝ := h / (m + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hhρ : h = (m + 1) * ρ := by rw [hρdef]; field_simp
  have hrad : ∀ j : ℕ, j ≤ m → ρ ≤ h - j * ρ := by
    intro j hj
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
    rw [hhρ]
    nlinarith
  have hsmall : ∀ j : ℕ, ∀ ε' : ℝ, 0 < ε' → ∃ δ : ℝ, 0 < δ ∧
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (j + 1 + 4)) *
        (2 * Real.sqrt (δ * C) + 4 * δ / (ρ / 2)) ≤ ε' := by
    intro j ε' hε'
    have hcont : Continuous fun δ : ℝ =>
        Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (j + 1 + 4)) *
          (2 * Real.sqrt (δ * C) + 4 * δ / (ρ / 2)) := by
      fun_prop
    have h0 : (fun δ : ℝ => Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (j + 1 + 4)) *
        (2 * Real.sqrt (δ * C) + 4 * δ / (ρ / 2))) 0 < ε' := by
      simpa using hε'
    have hev := ((hcont.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨δ, hδ, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδpos, hδ.le⟩
  have hstep : ∀ j : ℕ, j ≤ m → ∀ ε' : ℝ, 0 < ε' → ∃ η : ℝ, 0 < η ∧
      ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (x : X.data.M),
      (∀ y : X.data.M, riemannianEDistOf (X.data.S.base.metric s) x y < ENNReal.ofReal h →
        ∀ k ≤ m + 1, curvDerivNorm k (X.data.S.base.metric s) y ≤ C) →
      (∀ y : X.data.M, riemannianEDistOf (X.data.S.base.metric s) x y < ENNReal.ofReal h →
        Real.sqrt (normSq0S (X.data.S.base.metric s) y 4 (X.data.S.base.rm04 s y)) ≤ η) →
      ∀ y : X.data.M, riemannianEDistOf (X.data.S.base.metric s) x y <
        ENNReal.ofReal (h - j * ρ) → curvDerivNorm j (X.data.S.base.metric s) y ≤ ε' := by
    intro j
    induction j with
    | zero =>
      intro _ ε' hε'
      refine ⟨ε', hε', fun X s x _ hRm y hy => ?_⟩
      have hy' : riemannianEDistOf (X.data.S.base.metric s) x y < ENNReal.ofReal h := by
        simpa using hy
      exact hRm y hy'
    | succ j ih =>
      intro hj ε' hε'
      obtain ⟨δ, hδ, hδε⟩ := hsmall j ε' hε'
      obtain ⟨η, hη, hηP⟩ := ih (Nat.le_of_succ_le hj) δ hδ
      refine ⟨η, hη, fun X s x hC hRm y hy => ?_⟩
      have hjR : ρ ≤ h - ((j + 1 : ℕ) : ℝ) * ρ := hrad (j + 1) hj
      have hball : ∀ z, riemannianEDistOf (X.data.S.base.metric s) y z < ENNReal.ofReal ρ →
          riemannianEDistOf (X.data.S.base.metric s) x z < ENNReal.ofReal (h - j * ρ) := by
        intro z hz
        calc riemannianEDistOf (X.data.S.base.metric s) x z
            ≤ riemannianEDistOf (X.data.S.base.metric s) x y +
                riemannianEDistOf (X.data.S.base.metric s) y z :=
              riemannianEDistOf_triangle _ x y z
          _ < ENNReal.ofReal (h - ((j + 1 : ℕ) : ℝ) * ρ) + ENNReal.ofReal ρ :=
              ENNReal.add_lt_add hy hz
          _ = ENNReal.ofReal (h - j * ρ) := by
              rw [← ENNReal.ofReal_add (by linarith) hρ.le]
              congr 1
              push_cast
              ring
      have hhj : h - j * ρ ≤ h := by
        have : 0 ≤ (j : ℝ) * ρ := by positivity
        linarith
      exact (curvDerivNorm_succ_le_of_ball hL hJ hN (X.data.S.base.metric s) j y hρ
        (η := δ) (K := C) (fun z hz => hηP X s x hC hRm z (hball z hz))
        (fun z hz => hC z ((hball z hz).trans_le (ENNReal.ofReal_le_ofReal hhj)) (j + 2)
          (by omega))).trans hδε
  obtain ⟨η, hη, hP⟩ := hstep m le_rfl ε hε
  refine ⟨η, hη, fun X s x hC hRm => hP X s x hC hRm x ?_⟩
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.2 (hρ.trans_le (hrad m le_rfl))

end RicciFlow.Bamler.Structure
