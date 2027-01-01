/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218SingularCodimCheck
import RicciFlow.Bamler.Structure.GradNormSqrtLipschitzProof

/-! # Box 2.18, (C5-4′): the zero set of `r = 2√(f' - c)` is one point, over a half-dilation child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 ("`(X, d)` is either a
metric cone or `R > 0` on `ℛ_X`"), with l.769 (2.16(d) for `X`: `dim_𝓜 𝒮_X ≤ n - 4`). The
source gives no proof of l.770 (proof of Thm 2.18, l.7648–7661); the route is ours.

`Box218ConeRadialZeroUniqueStatement'` (C5-4′, `Box218SingularCodimCheck.lean`, frozen) is closed
here (`box218ConeRadialZeroUnique'_of_halfDilation'`) over one child, (HD′)
`Box218ConeRadialHalfDilationStatement'`, with the binders of (C5-4′). Its generic form (HD)
`ConeRadialHalfDilationStatement` (any singular space of Definition 2.15 with
`dim_𝓜 𝒮_X ≤ d < n - 2`, no Ricci flow binders) implies it
(`box218ConeRadialHalfDilation'_of_generic`). Write `F = f - c`, `r = 2√F` (`F ≥ 0`).

* (HD′)/(HD), OPEN: near any `a, b ∈ ℛ_X` there are `a', b', a'', b'' ∈ ℛ_X` with
  `d(a', a'') ≤ r(a')/2`, `d(b', b'') ≤ r(b')/2`, `d(a'', b'') ≤ (d(a', b') + ε)/2` (the
  time-`log 2` homothety flow of `-2∇F` applied to a near-shortest curve whose sweep misses
  `𝒮_X`).
* Proved: the triangle inequality through the vertex `d(a, b) ≤ r(a) + r(b)` from (HD)'s
  conclusion and (C5-2) (`singularSpace_dist_le_two_sqrt_add_of_halfDilates`): with
  `D = d(a', b')`, `D ≤ (r(a') + r(b'))/2 + (D + ε)/2`, and `r(a') ≤ r(a) + ε`.
* Proved: the zero set is a point from the triangle inequality
  (`singularSpace_eq_of_zero_of_triangle`): `d(x, y) ≤ 2δ + r(a) + r(b) ≤ 2δ + 4√δ`.

*Truth of (HD′).* Given R5 and (R6a) (both behind l.770), `a' = a`, `a'' = δ_{1/2} a`:
`d(a, δ_{1/2} a) = d(x₀, a)/2 = r(a)/2` and `d(δ_{1/2} a, δ_{1/2} b) = d(a, b)/2`, and the
dilations preserve `ℛ_X`. So (HD′) is true if Theorem 2.18 is; it is not a new input.

*Why not the geodesic route (J434's sketch at (C5-4)).* Along an `ℛ_X`-geodesic `γ` of length
`ℓ`, `F ∘ γ = (s - s₀)²/4 + m` with `m ≥ 0` (from `|∇F|² = F`), so `ℓ ≤ r(a) + r(b)`; that
needs pairs near `x, y` joined by an `ℛ_X`-geodesic. As a generic child under
`dim_𝓜 𝒮_X ≤ n - 4` this is FALSE: the cone `C(Y)` over a smooth `3`-sphere `Y` of diameter
`> π` (`n = 4`, `𝒮_X` = vertex, dimension `0 = n - 4`; a singular space of Definition 2.15)
has an open set of pairs `(ρ₁, θ₁), (ρ₂, θ₂)` with `d_Y(θ₁, θ₂) > π` joined by no geodesic
avoiding the vertex (a regular cone geodesic projects to a `Y`-geodesic of length `< π`). With
the Ricci flow binders it is Bamler's "mild singularities" (Remark after Thm 2.16, l.737–740),
announced there for forthcoming work, not proved in the source. (HD) avoids geodesics: it holds
on every metric cone (`a'' = δ_{1/2} a'`), including that `C(Y)`.

*Models (by hand).* `ℝⁿ/Γ`, `F = |x|²/4`, `Z = {0}`: (HD) with `a' = a`, `a'' = a/2`
(`d([a/2], [b/2]) = d([a], [b])/2`); the triangle inequality is `d([a], [b]) ≤ |a| + |b|`.
`C(S¹_α)`, `n = 2`, any `α`: here `d < n - 2 = 0` forces `𝒮_X = ∅` (`HasMinkowskiDimLE` with
a negative exponent covers `𝒮_X ∩ {x}` by no ball), so the cone with singular vertex is excluded
by the binder, as by (C5-4′)'s `n - 4 = -2`; (HD), the triangle inequality and (C5-4′)'s
conclusion still hold on it (flow lines of `-2∇F` reach the vertex only as `t → ∞`), while the
geodesic child above fails for `α > 2π`. *Sharpness of `d < n - 2`:* the double cover of `ℝⁿ`
branched along an `(n - 2)`-plane `Σ` with `0 ∉ Σ` (cone angle `4π` along `Σ`; a singular space
with `dim 𝒮_X = n - 2`), `F = |π(x)|²/4`, has `Z = π⁻¹(0)` = two points at distance
`2 d(0, Σ)`: (C5-4)'s conclusion, the triangle inequality and (HD) all fail there.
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

/-- **Child (HD′): half-dilation of near-shortest connections, on the soliton model.** Under the
hypothesis of Theorem 2.18, with 2.18(b), (c) and `dim_𝓜 (X ∖ ℛ_X) ≤ n - 4` (the binders of
(C5-4′)): if `∇²f' = g_X / 2` and `|∇f'|² = f' - c` on `ℛ_X`, then for `a, b ∈ ℛ_X` and
`ε > 0` there are `a', b', a'', b'' ∈ ℛ_X` with `d(a, a'), d(b, b') < ε`,
`d(a', a'') ≤ √(f'(a') - c)`, `d(b', b'') ≤ √(f'(b') - c)` and
`d(a'', b'') ≤ (d(a', b') + ε) / 2`.
*Source:* behind l.770, with l.769 (2.16(d) for `X`).
*Why true:* the generic (HD) (`box218ConeRadialHalfDilation'_of_generic`); independently, R5 and
(R6a) give it with `a' = a`, `a'' = δ_{1/2} a` (module docstring).
*Size:* that of (HD); the Ricci flow binders are not used by the sketched proof. -/
def Box218ConeRadialHalfDilationStatement' : Prop :=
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
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
        (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
      ∀ (a b : reg.R) (ε : ℝ), 0 < ε → ∃ a' b' a'' b'' : reg.R,
        dist (reg.ι a) (reg.ι a') < ε ∧ dist (reg.ι b) (reg.ι b') < ε ∧
        dist (reg.ι a') (reg.ι a'') ≤ Real.sqrt (f a' - c) ∧
        dist (reg.ι b') (reg.ι b'') ≤ Real.sqrt (f b' - c) ∧
        dist (reg.ι a'') (reg.ι b'') ≤ (dist (reg.ι a') (reg.ι b') + ε) / 2

/-- **Generic form (HD): half-dilation on a singular space with small singular set.** Let
`(X, d)` be a singular space of dimension `n` (Definition 2.15) with
`dim_𝓜 (X ∖ ℛ_X) ≤ d < n - 2`, and `f` smooth on `ℛ_X` with `∇²f = g_X / 2` and
`|∇f|² = f - c`. Then the conclusion of (HD′) holds. Implies (HD′)
(`box218ConeRadialHalfDilation'_of_generic`).
*Source:* behind l.770 (Theorem 2.18; the bound is 2.16(d), l.726, for `X`, l.769).
*Why true:* `W = -2∇F` (`F = f - c`) has `𝓛_W g_X = -4∇²F = -2 g_X`, so its local flow `Φ_t`
has `Φ_t^* g_X = e^{-2t} g_X` and `F ∘ Φ_t = e^{-2t} F`; a flow line from `p` has speed
`2√F(Φ_t p) = 2e^{-t}√F(p)`, so length `≤ √F(p)` on `[0, log 2]`. Take a curve `σ` in `ℛ_X`
from `a` to `b` of length `≤ d(a, b) + ε/3` (clause 3, `d|_{ℛ_X} = d_g`). If the sweep
`(s, t) ↦ Φ_t(σ(s))`, `t ∈ [0, log 2]`, stays in `ℛ_X`, then `a' = σ(0)`, `a'' = Φ_{log 2}(a')`
etc. work: `Φ_{log 2} ∘ σ` has length `L(σ)/2`. Perturb `σ` in charts by `v ∈ B(0, η) ⊂ ℝⁿ`:
for fixed `(s, t)`, `v ↦ Φ_t(σ_v(s))` has Jacobian `≳ e^{-nt}`, so the `v` with
`Φ_t(σ_v(s)) ∈ B(𝒮_X, ρ)` have measure `≲ |B(𝒮_X, ρ) ∩ K| ≲ ρ^{n-d'}` (Minkowski bound on a
compact `K` containing the closure of the sweeps, and clause 4's upper volume bound); a sweep
that leaves `ℛ_X` comes `ρ`-close to `𝒮_X` at a point of a `ρ`-grid in `(s, t)` (the exit time
is lower semicontinuous in `s`; `Φ_t` is `e^{-t}`-Lipschitz along `σ`; flow lines have bounded
speed), so the bad `v` have measure `≲ ρ^{-2} ρ^{n-d'} → 0` when `d' < n - 2`.
*Caveat:* the sketch needs the closure of the sweeps to be compact; Definition 2.15 does not
assert that `X` is locally compact, so check this first (else prove (HD′) using properness of
the soliton model). *Models:* module docstring (`ℝⁿ/Γ`, every metric cone; fails at
`dim 𝒮_X = n - 2`).
*Size:* 400–600 lines; split next: (HD-1) the homothetic local flow of `-2∇F` (generic
Riemannian: `Φ_t^* g = e^{-2t} g`, `F ∘ Φ_t = e^{-2t} F`, flow-line length), (HD-2)
sweep avoidance (a curve in `ℛ_X` is approximated by curves whose `[0, log 2]`-sweep stays in
`ℛ_X`, from `d < n - 2`, clause 4 and the Jacobian bound), (HD-3) glue. -/
def ConeRadialHalfDilationStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (d : ℝ),
    d < (n : ℝ) - 2 → HasMinkowskiDimLE (range reg.ι)ᶜ d →
    ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ (a b : reg.R) (ε : ℝ), 0 < ε → ∃ a' b' a'' b'' : reg.R,
      dist (reg.ι a) (reg.ι a') < ε ∧ dist (reg.ι b) (reg.ι b') < ε ∧
      dist (reg.ι a') (reg.ι a'') ≤ Real.sqrt (f a' - c) ∧
      dist (reg.ι b') (reg.ι b'') ≤ Real.sqrt (f b' - c) ∧
      dist (reg.ι a'') (reg.ι b'') ≤ (dist (reg.ι a') (reg.ι b') + ε) / 2

/-! ## Proved pieces -/

/-- **(C5-2) in the distance of `X`**: `2√(f(a) - c) ≤ 2√(f(b) - c) + d(a, b)` on `ℛ_X`
(clause 3, `d|_{ℛ_X} = d_g`). -/
theorem singularSpace_two_sqrt_le_add_dist {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ)
    (hgrad : ∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) (a b : reg.R) :
    2 * Real.sqrt (f a - c) ≤ 2 * Real.sqrt (f b - c) + dist (reg.ι a) (reg.ι b) := by
  have hab := gradNormSqrtLipschitz reg.R reg.g f c hgrad a b
  rw [← reg.singular.edist_eq a b, edist_dist,
    ← ENNReal.ofReal_add (by positivity) dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hab
  exact hab

/-- **The triangle inequality through the vertex** from the conclusion of (HD) and (C5-2):
`d(a, b) ≤ 2√(f(a) - c) + 2√(f(b) - c)` on `ℛ_X`. -/
theorem singularSpace_dist_le_two_sqrt_add_of_halfDilates {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ)
    (hgrad : ∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c)
    (hHD : ∀ (a b : reg.R) (ε : ℝ), 0 < ε → ∃ a' b' a'' b'' : reg.R,
      dist (reg.ι a) (reg.ι a') < ε ∧ dist (reg.ι b) (reg.ι b') < ε ∧
      dist (reg.ι a') (reg.ι a'') ≤ Real.sqrt (f a' - c) ∧
      dist (reg.ι b') (reg.ι b'') ≤ Real.sqrt (f b' - c) ∧
      dist (reg.ι a'') (reg.ι b'') ≤ (dist (reg.ι a') (reg.ι b') + ε) / 2)
    (a b : reg.R) :
    dist (reg.ι a) (reg.ι b) ≤ 2 * Real.sqrt (f a - c) + 2 * Real.sqrt (f b - c) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨a', b', a'', b'', h1, h2, h3, h4, h5⟩ := hHD a b (η / 5) (by positivity)
  have hla := singularSpace_two_sqrt_le_add_dist reg f c hgrad a' a
  have hlb := singularSpace_two_sqrt_le_add_dist reg f c hgrad b' b
  rw [dist_comm] at hla hlb
  have hD : dist (reg.ι a') (reg.ι b') ≤
      dist (reg.ι a') (reg.ι a'') + dist (reg.ι a'') (reg.ι b'') +
        dist (reg.ι b') (reg.ι b'') := by
    calc dist (reg.ι a') (reg.ι b') ≤
          dist (reg.ι a') (reg.ι a'') + dist (reg.ι a'') (reg.ι b') := dist_triangle _ _ _
      _ ≤ dist (reg.ι a') (reg.ι a'') + (dist (reg.ι a'') (reg.ι b'') +
            dist (reg.ι b'') (reg.ι b')) := by gcongr; exact dist_triangle _ _ _
      _ = _ := by rw [dist_comm (reg.ι b'') (reg.ι b')]; ring
  have hab : dist (reg.ι a) (reg.ι b) ≤
      dist (reg.ι a) (reg.ι a') + dist (reg.ι a') (reg.ι b') + dist (reg.ι b) (reg.ι b') := by
    calc dist (reg.ι a) (reg.ι b) ≤
          dist (reg.ι a) (reg.ι a') + dist (reg.ι a') (reg.ι b) := dist_triangle _ _ _
      _ ≤ dist (reg.ι a) (reg.ι a') + (dist (reg.ι a') (reg.ι b') +
            dist (reg.ι b') (reg.ι b)) := by gcongr; exact dist_triangle _ _ _
      _ = _ := by rw [dist_comm (reg.ι b') (reg.ι b)]; ring
  linarith

/-- **The zero set of `r` is at most one point**, given the triangle inequality through the
vertex: `d(x, y) ≤ 2δ + 4√δ` for every `δ > 0`. -/
theorem singularSpace_eq_of_zero_of_triangle {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ)
    (hT : ∀ a b : reg.R,
      dist (reg.ι a) (reg.ι b) ≤ 2 * Real.sqrt (f a - c) + 2 * Real.sqrt (f b - c))
    (x y : X) (hx : ∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist y (reg.ι b) < ε ∧ f b - c < ε) : x = y := by
  refine eq_of_forall_dist_le fun η hη => ?_
  set δ : ℝ := min (η / 4) ((η / 8) ^ 2) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨a, ha1, ha2⟩ := hx δ hδpos
  obtain ⟨b, hb1, hb2⟩ := hy δ hδpos
  have hab := hT a b
  have hsq : ∀ z : reg.R, f z - c < δ → Real.sqrt (f z - c) ≤ η / 8 := fun z hz =>
    calc Real.sqrt (f z - c) ≤ Real.sqrt ((η / 8) ^ 2) :=
          Real.sqrt_le_sqrt (hz.le.trans (min_le_right _ _))
      _ = η / 8 := Real.sqrt_sq (by positivity)
  have hsa := hsq a ha2
  have hsb := hsq b hb2
  have hδ4 : δ ≤ η / 4 := min_le_left _ _
  have htri : dist x y ≤ dist x (reg.ι a) + dist (reg.ι a) (reg.ι b) + dist y (reg.ι b) := by
    calc dist x y ≤ dist x (reg.ι a) + dist (reg.ι a) y := dist_triangle _ _ _
      _ ≤ dist x (reg.ι a) + (dist (reg.ι a) (reg.ι b) + dist (reg.ι b) y) := by
          gcongr; exact dist_triangle _ _ _
      _ = _ := by rw [dist_comm (reg.ι b) y]; ring
  linarith

/-! ## Glue -/

/-- **(C5-4′) `Box218ConeRadialZeroUniqueStatement'`** over (HD′). -/
theorem box218ConeRadialZeroUnique'_of_halfDilation'
    (hHD : Box218ConeRadialHalfDilationStatement') : Box218ConeRadialZeroUniqueStatement' := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet hmink f c hhess hgrad x y hx hy
  exact singularSpace_eq_of_zero_of_triangle reg f c
    (singularSpace_dist_le_two_sqrt_add_of_halfDilates reg f c hgrad
      (hHD L W hW hI X Sm reg hiff hmet hmink f c hhess hgrad)) x y hx hy

/-- **(HD′)** from the generic (HD), with `d = n - 4 < n - 2`. -/
theorem box218ConeRadialHalfDilation'_of_generic (hHD : ConeRadialHalfDilationStatement) :
    Box218ConeRadialHalfDilationStatement' := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet hmink f c hhess hgrad
  exact hHD reg ((n : ℝ) - 4) (by linarith) hmink f c hhess hgrad

/-- **(C5-4′) `Box218ConeRadialZeroUniqueStatement'`** over the generic (HD). -/
theorem box218ConeRadialZeroUnique'_of_halfDilation (hHD : ConeRadialHalfDilationStatement) :
    Box218ConeRadialZeroUniqueStatement' :=
  box218ConeRadialZeroUnique'_of_halfDilation' (box218ConeRadialHalfDilation'_of_generic hHD)

/-- **(R5) `Box218ConeRadialPotentialStatement`** over (C5-3′), (HD′) and the 2.18 child
`Box218MinkowskiStatement`; (C5-1), (C5-2) are proved. -/
theorem box218ConeRadialPotential_of_halfDilation' (hdesc : Box218ConeRadialDescentStatement')
    (hHD : Box218ConeRadialHalfDilationStatement') (hmink : Box218MinkowskiStatement) :
    Box218ConeRadialPotentialStatement :=
  box218ConeRadialPotential_of_codimChildren gradNormSqrtLipschitz hdesc
    (box218ConeRadialZeroUnique'_of_halfDilation' hHD) hmink

/-- **`Box218ConeOrPositiveStatement`** over (R1), (R2), (C5-3′), (HD′), (R6a), (R6b) and
`Box218MinkowskiStatement`; (C5-2) is proved. -/
theorem box218ConeOrPositive_of_halfDilation' (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hdesc : Box218ConeRadialDescentStatement')
    (hHD : Box218ConeRadialHalfDilationStatement') (hdil : Box218ConeDilationStatement)
    (hcone : Box218ConeOfDilationStatement) (hmink : Box218MinkowskiStatement) :
    Box218ConeOrPositiveStatement :=
  box218ConeOrPositive_of_codimChildren hnonneg hpot gradNormSqrtLipschitz hdesc
    (box218ConeRadialZeroUnique'_of_halfDilation' hHD) hdil hcone hmink

end RicciFlow.Bamler.Structure
