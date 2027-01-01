/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeOfScalarZeroSplit

/-! # Box 2.18, child (R5) of `hrigid`: the potential is a squared distance, over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 ("`(X, d)` is either a
metric cone or `R > 0` on `ℛ_X`"), behind which `r = 2√(f' - c)` is the distance to the vertex.

`Box218ConeRadialPotentialStatement` (R5, `Box218ConeOfScalarZeroSplit.lean`, frozen; it has the
binder `Nonempty reg.R`) is closed here (`box218ConeRadialPotential_of_children`) over four
children, (C5-1) of which is proved (`hessHalfGradNorm`), so R5 rests on (C5-2), (C5-3), (C5-4)
(`box218ConeRadialPotential_of_openChildren`). Write `F = f' - c` and `r = 2√F`.

* (C5-1) `HessHalfGradNormStatement` (generic, connected manifold): `∇²f' = g / 2` gives a
  constant `c` with `|∇f'|² = f' - c`. In particular `F ≥ 0`.
* (C5-2) `GradNormSqrtLipschitzStatement` (generic manifold): `|∇f'|² = f' - c` makes
  `r = 2√(f' - c)` `1`-Lipschitz for the Riemannian distance `d_g` (eikonal: `|∇r| = 1` on
  `{F > 0}`).
* (C5-3) `Box218ConeRadialDescentStatement` (on the soliton model): from every `a ∈ ℛ_X` one
  reaches, within distance `r(a)`, a point `x ∈ X` of the zero set
  `Z = {x : ∀ ε > 0, ∃ b ∈ ℛ_X, d(x, b) < ε ∧ F(b) < ε}` of the extension of `r` to `X`.
* (C5-4) `Box218ConeRadialZeroUniqueStatement` (on the soliton model): `Z` has at most one
  point.

*Glue.* `ℛ_X` is preconnected (R3, proved), so (C5-1) gives `c`. Take `x₀ ∈ Z` from (C5-3) at
some `a₀` (`Nonempty reg.R`). For `a ∈ ℛ_X`, (C5-3) gives `x ∈ Z` with `d(x, a) ≤ r(a)`, and
(C5-4) gives `x = x₀`. Conversely, for `b ∈ ℛ_X` close to `x₀` with `F(b)` small, (C5-2) and
`d|_{ℛ_X} = d_g` (clause 3 of Definition 2.15) give
`r(a) ≤ r(b) + d(b, a) ≤ r(b) + d(b, x₀) + d(x₀, a)`, so `r(a) ≤ d(x₀, a)`. Hence
`d(x₀, a) = 2√(f'(a) - c)`, i.e. `f' = c + d(x₀, ·)² / 4`.

*Models checked (by hand).* `X = ℝⁿ/Γ`, `ℛ_X ⊇ (ℝⁿ ∖ 0)/Γ`, `f' = |x - p|²/4 + c` with `p`
fixed by `Γ`: `|∇f'|² = |x - p|²/4 = f' - c`, `r = |x - p|`, `Z = {[p]}`, descent along the
segment to `p`. The cone `C(S¹_α)` (`n = 2`, vertex singular): `f' = ρ²/4`, `c = 0`, `r = ρ`,
`Z = {vertex}`, descent along rays; the children hold there too (in the frozen setting the
singular set has dimension `≤ n - 4`, so this cone does not arise as a soliton model for `n = 2`).

*Why (C5-3), (C5-4) are stated on the soliton model and not for every singular space.* Both fail
for general singular spaces of Definition 2.15 carrying `∇²f' = g / 2`:
* `X = ℝ² ∖ B(0, 1)` with its length metric (`ℛ_X = {|x| > 1}`, boundary points are not regular,
  clauses 1–4 hold), `f' = |x|²/4`: then `c = 0`, `Z = ∅`, and R5's conclusion fails (no `x₀`).
  (C5-3) fails: the descent from `a` stops at the boundary with `r = 1`.
* `X` = completion of `ℝ² ∖ [-1, 1] × {0}` (the slit opens into two edges), `f' = |x|²/4`:
  `Z = {0⁺, 0⁻}` with `d(0⁺, 0⁻) = 2`, and R5's conclusion fails. (C5-4) fails.
The source excludes both through the soliton structure (`dim_𝓜 𝒮_X ≤ n - 4`, so minimising
paths and the descent can be pushed into `ℛ_X`); see the child docstrings.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (C5-1): `|∇f|² - f` is constant when `∇²f = g / 2`.** On a preconnected Riemannian
`n`-manifold (not assumed complete), `∇²f = g / 2` gives `c` with `|∇f|² = f - c`.
*Source:* behind l.770 (the soliton identity `|∇f|² + R = f - c` with `R = 0`; here only the
Hessian is used).
*Why true:* for a vector `v`, `v(|∇f|²) = 2 g(∇_v ∇f, ∇f) = 2 ∇²f(v, ∇f) = g(v, ∇f) = v(f)`
(metric compatibility of Levi-Civita and `∇²f(v, w) = g(∇_v ∇f, w)`), so `d(|∇f|² - f) = 0`, and
a locally constant function on a preconnected space is constant. If `M = ∅`, any `c` works.
Proved below (`hessHalfGradNorm`). -/
def HessHalfGradNormStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [PreconnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    (∀ (y : M) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) g f y v w = (1 / 2) * g.inner y v w) →
    ∃ c : ℝ, ∀ y : M,
      g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) = f y - c

/-- **Child (C5-2): the eikonal function `r = 2√(f - c)` is `1`-Lipschitz for `d_g`.** On a
Riemannian `n`-manifold, if `|∇f|² = f - c` everywhere, then
`2√(f(a) - c) ≤ 2√(f(b) - c) + d_g(a, b)`.
*Source:* behind l.770 (`|∇r| = 1`).
*Why true:* `F = f - c = |∇f|² ≥ 0` and `|∇F| = |∇f| = √F`. Along an admissible path `γ`
with `h = F ∘ γ`, `|h'| ≤ √h |γ'|`; for `ε > 0`, `(2√(h + ε))' = h' / √(h + ε)`, of absolute
value `≤ |γ'|`. Integrating, `2√(F(a) + ε) ≤ 2√(F(b) + ε) + L(γ)`; let `ε → 0` and take the
infimum over paths. *Model:* `ℝⁿ`, `f = |x|²/4`, `c = 0`: `r = |x|`.
*Size:* 120–200 lines (the path-length form of `riemannianEDistOf`, a chain rule along
paths, the `ε`-regularisation). -/
def GradNormSqrtLipschitzStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (c : ℝ),
    (∀ y : M,
      g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) = f y - c) →
    ∀ a b : M, ENNReal.ofReal (2 * Real.sqrt (f a - c)) ≤
      ENNReal.ofReal (2 * Real.sqrt (f b - c)) + riemannianEDistOf (I := 𝓡 n) g a b

/-- **Child (C5-3): descent to the zero set of `r`.** Under the hypothesis of Theorem 2.18, with
2.18(b), (c): if `∇²f' = g_X / 2` and `|∇f'|² = f' - c` on `ℛ_X`, then from every `a ∈ ℛ_X`
there is `x ∈ X` with `d(x, a) ≤ 2√(f'(a) - c)` lying in the zero set `Z` of `r` (points of
`ℛ_X` arbitrarily close to `x` with `f' - c` arbitrarily small).
*Source:* behind l.770; the codimension bound of 2.18 (`dim_𝓜 𝒮_X ≤ n - 4`, as in 2.16(d)).
*Why true:* the unit field `-∇r` on `{F > 0}` has integral curves along which `r` decreases at
unit rate (`∇²(r²/2) = g`, so they are geodesics: `r²/2` is `t ↦ (r(a) - t)²/2` along them);
an integral curve has length `r(a)`, so in the complete `X` it converges as long as it stays in
`ℛ_X`. Since the flow of `∇f' = r∇r/2` is a homothety of `g_X`, the set of starting points whose
curve meets `𝒮_X` is a cone over `𝒮_X ∩ {r ∈ [s, t]}`, of measure zero by the codimension bound;
for those `a` the curve converges to a point of `Z` at distance `≤ r(a)`. For the remaining `a`,
approximate by such points (`r` is `1`-Lipschitz, (C5-2)) and use completeness and that `Z` is
closed. In the true picture `x = x₀` for every `a`.
*Size:* 400–700 lines; split next (integral curves of `-∇r` on `ℛ_X`, the homothety of the
flow, the measure-zero exit set from the Minkowski bound, the closure argument). -/
def Box218ConeRadialDescentStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
        (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
      ∀ a : reg.R, ∃ x : X, dist x (reg.ι a) ≤ 2 * Real.sqrt (f a - c) ∧
        ∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε

/-- **Child (C5-4): the zero set of `r` is at most one point.** Under the hypothesis of
Theorem 2.18, with 2.18(b), (c): if `∇²f' = g_X / 2` and `|∇f'|² = f' - c` on `ℛ_X`, two points
`x, y ∈ X` of the zero set `Z` of `r` (each approximated by points of `ℛ_X` with `f' - c → 0`)
coincide.
*Source:* behind l.770 (uniqueness of the vertex); the codimension bound of 2.18.
*Why true:* `φ = r²/2 = 2(f' - c)` has `∇²φ = g_X`, so along a unit-speed `g_X`-geodesic `γ`,
`φ ∘ γ` has second derivative `1`. Take `a, b ∈ ℛ_X` near `x`, `y` with `φ(a), φ(b) < ε`, joined
(after a small perturbation, which the codimension-`4` singular set allows for almost every pair)
by an `ℛ_X`-geodesic of length `ℓ ≈ d(a, b)`. At its midpoint
`0 ≤ φ = (φ(a) + φ(b))/2 - ℓ²/8`, so `ℓ² ≤ 4(φ(a) + φ(b)) < 8ε`; letting `ε → 0`, `d(x, y) = 0`.
*Size:* 300–500 lines; split next (quadratic `φ` along geodesics, the a.e. minimising
`ℛ_X`-geodesics from the Minkowski bound, the limit). -/
def Box218ConeRadialZeroUniqueStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
        (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
      ∀ x y : X,
        (∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε) →
        (∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist y (reg.ι b) < ε ∧ f b - c < ε) → x = y

/-! ## Proved child (C5-1) -/

/-- **(C5-1)** `∇²f = g / 2` makes `|∇f|² - f` constant on a preconnected manifold (foundation's
`gradientRicciSoliton_hamilton_constant` with the scalar term dropped). -/
theorem hessHalfGradNorm : HessHalfGradNormStatement := by
  intro n M _ _ _ _ _ g f hhess
  let V : ∀ b : M, TangentSpace (𝓡 n) b := fun b => gradFun (I := 𝓡 n) g f b
  let Q : M → ℝ := fun b => g.inner b (V b) (V b) - f b
  have hV : ContMDiff (𝓡 n) ((𝓡 n).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))) ∞
      (T% V) :=
    Connection.gradFun_contMDiff_total_section (I := 𝓡 n) g f.contMDiff
  have hQ : ContMDiff (𝓡 n) (modelWithCornersSelf ℝ ℝ) ∞ Q :=
    (normGradSq_contMDiff (I := 𝓡 n) g f.contMDiff).sub f.contMDiff
  have hmdiff : MDifferentiable (𝓡 n) (modelWithCornersSelf ℝ ℝ) Q :=
    hQ.mdifferentiable (by simp)
  have hzero : ∀ x : M, mfderiv (𝓡 n) (modelWithCornersSelf ℝ ℝ) Q x = 0 := by
    intro x
    ext v
    apply (NormedSpace.fromTangentSpace (Q x)).injective
    simp only [zero_apply, map_zero]
    rw [← DifferentialGeometry.mvfderiv_real_eq_mfderiv]
    have hNorm := Connection.mvfderiv_inner_self (I := 𝓡 n) g hV x v
    have hH := hhess x v (V x)
    rw [Connection.hessFun_eq_cov_local (I := 𝓡 n) g isOpen_univ f.contMDiff.contMDiffOn
      (mem_univ x)] at hH
    rw [g.symm x v (V x)] at hH
    have hdf := inner_gradFun (I := 𝓡 n) g f x v
    have hdf' : mvfderiv (I := 𝓡 n) f x v = g.inner x (V x) v := by
      rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv, ← hdf]
      rfl
    have hNormDiff : MDifferentiableAt (𝓡 n) (modelWithCornersSelf ℝ ℝ)
        (fun b : M => g.inner b (V b) (V b)) x :=
      ((normGradSq_contMDiff (I := 𝓡 n) g f.contMDiff) x).mdifferentiableAt (by simp)
    have hfDiff : MDifferentiableAt (𝓡 n) (modelWithCornersSelf ℝ ℝ) f x :=
      (f.contMDiff x).mdifferentiableAt (by simp)
    change mvfderiv (I := 𝓡 n)
      ((fun b : M => g.inner b (V b) (V b)) - (fun b : M => f b)) x v = 0
    rw [_root_.mvfderiv_sub hNormDiff hfDiff]
    change mvfderiv (I := 𝓡 n) (fun b : M => g.inner b (V b) (V b)) x v -
      mvfderiv (I := 𝓡 n) f x v = 0
    dsimp only [V] at hNorm hH hdf' ⊢
    rw [hNorm, hdf']
    nlinarith [hH]
  have hloc : IsLocallyConstant Q :=
    DifferentialGeometry.isLocallyConstant_of_mfderiv_eq_zero (I := 𝓡 n) hmdiff hzero
  obtain ⟨C, hC⟩ := hloc.exists_eq_const
  refine ⟨-C, fun y => ?_⟩
  have hy : Q y = C := congrFun hC y
  change g.inner y (V y) (V y) = f y - -C
  change g.inner y (V y) (V y) - f y = C at hy
  linarith

/-! ## Glue -/

/-- **Lower bound from the Lipschitz eikonal function.** If `r = 2√(f - c)` is `1`-Lipschitz for
`d_g = d|_{ℛ_X}` and `x` lies in the zero set of `r`, then `r(a) ≤ d(x, a)`. -/
theorem box218ConeRadial_lower {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ)
    (hlip : ∀ a b : reg.R, ENNReal.ofReal (2 * Real.sqrt (f a - c)) ≤
      ENNReal.ofReal (2 * Real.sqrt (f b - c)) + riemannianEDistOf (I := 𝓡 n) reg.g a b)
    (x : X) (hx : ∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε)
    (a : reg.R) : 2 * Real.sqrt (f a - c) ≤ dist x (reg.ι a) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := min (ε / 3) ((ε / 3) ^ 2) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨b, hb1, hb2⟩ := hx δ hδpos
  have hab := hlip a b
  rw [← reg.singular.edist_eq a b, edist_dist,
    ← ENNReal.ofReal_add (by positivity) dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hab
  have hsq : Real.sqrt (f b - c) ≤ ε / 3 := by
    calc Real.sqrt (f b - c) ≤ Real.sqrt ((ε / 3) ^ 2) :=
          Real.sqrt_le_sqrt (hb2.le.trans (min_le_right _ _))
      _ = ε / 3 := Real.sqrt_sq (by positivity)
  have htri : dist (reg.ι a) (reg.ι b) ≤ dist x (reg.ι a) + dist x (reg.ι b) := by
    calc dist (reg.ι a) (reg.ι b) ≤ dist (reg.ι a) x + dist x (reg.ι b) := dist_triangle _ _ _
      _ = dist x (reg.ι a) + dist x (reg.ι b) := by rw [dist_comm (reg.ι a) x]
  have hb1' : dist x (reg.ι b) ≤ ε / 3 := hb1.le.trans (min_le_left _ _)
  linarith

/-- **(R5) `Box218ConeRadialPotentialStatement`** over (C5-1) the gradient identity, (C5-2) the
Lipschitz eikonal function, (C5-3) the descent to the zero set and (C5-4) its uniqueness; (R3)
is proved. -/
theorem box218ConeRadialPotential_of_children (hgrad : HessHalfGradNormStatement)
    (hlip : GradNormSqrtLipschitzStatement) (hdesc : Box218ConeRadialDescentStatement)
    (huniq : Box218ConeRadialZeroUniqueStatement) : Box218ConeRadialPotentialStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet hne f hhess
  have : PreconnectedSpace reg.R := singularSpaceRegularPreconnected X reg
  obtain ⟨c, hc⟩ := hgrad reg.R reg.g f hhess
  obtain ⟨a₀⟩ := hne
  obtain ⟨x₀, -, hx₀⟩ := hdesc L W hW hI X Sm reg hiff hmet f c hhess hc a₀
  refine ⟨x₀, c, fun a => ?_⟩
  obtain ⟨x, hxa, hx⟩ := hdesc L W hW hI X Sm reg hiff hmet f c hhess hc a
  obtain rfl : x = x₀ := huniq L W hW hI X Sm reg hiff hmet f c hhess hc x x₀ hx hx₀
  have hF : 0 ≤ f a - c := by
    rw [← hc a]
    exact metric_inner_self_nonneg reg.g a _
  have hlow := box218ConeRadial_lower reg f c (hlip reg.R reg.g f c hc) x hx a
  have heq : dist x (reg.ι a) = 2 * Real.sqrt (f a - c) := le_antisymm hxa hlow
  rw [heq, mul_pow, Real.sq_sqrt hF]
  ring

/-- **(R5) `Box218ConeRadialPotentialStatement`** over (C5-2), (C5-3), (C5-4); (C5-1) and (R3)
are proved. -/
theorem box218ConeRadialPotential_of_openChildren (hlip : GradNormSqrtLipschitzStatement)
    (hdesc : Box218ConeRadialDescentStatement) (huniq : Box218ConeRadialZeroUniqueStatement) :
    Box218ConeRadialPotentialStatement :=
  box218ConeRadialPotential_of_children hessHalfGradNorm hlip hdesc huniq

end RicciFlow.Bamler.Structure
