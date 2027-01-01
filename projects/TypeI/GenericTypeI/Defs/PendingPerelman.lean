module

public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Analysis.TimeInterval.Genuine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import DifferentialGeometry.Analysis.Integration.Measure.NormalizedHausdorffMeasure
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Verbatim `Prop` previews for Perelman's Harnack inequality and pseudolocality theorem

This file records, as `def ... : Prop` (never as an assumed constant), the statements of §9
and §10 of G. Perelman, *The entropy formula for the Ricci flow and its geometric applications*,
arXiv:math/0211159v1 (`sources/P/src-math_0211159v1/main.tex`), that are listed in
`the project notes` and `the project notes` §3.2:

* Proposition 9.1 (the differential Harnack identity (9.1)) — `PerelmanProp9_1Statement`;
* Corollary 9.3 (`v ≤ 0` for the terminal fundamental solution) — `PerelmanCor9_3Statement`;
* Corollary 9.4, inequality (9.2) — `PerelmanCor9_4Statement`;
* the path-integrated consequence of (9.2) used at manuscript lines 1212–1217 —
  `PerelmanHarnackEq9_2Statement`;
* Theorem 10.1 (pseudolocality) — `PerelmanThm10_1Statement`.

The file only states the results.  It proves no theorem of Perelman and contains no unproved
placeholder.

## Numbering (checked against `sources/P/math_0211159v1.pdf`, pages 22–23)

Perelman numbers statements inside sections: Proposition **9.1**, Corollaries **9.2**, **9.3**,
**9.4**, **9.5**, and Theorem **10.1**.  The LaTeX source `main.tex` uses unnumbered
`\begin{prop}`/`\begin{cor}`/`\begin{thm}` environments; the numbers below are the printed ones.
The packet's name `PerelmanHarnackEq9_2Statement` refers to **equation (9.2)** in Corollary 9.4,
which is stated below as the integrated form used in the manuscript; the pointwise form is
`PerelmanCor9_4Statement`.

## Faithfulness notes

* The fundamental solution is written `u = (4π(T-t))^{-n/2} e^{-f}`; `perelmanU` and `perelmanV`
  implement the two displays of Proposition 9.1 verbatim.
* The squared norm in (9.1) is read as `normSq0S` of
  `Ric + ∇²f - (1/(2(T-t))) g`.  The Hessian is DG's `hessianSec`; a smoothness proof for `f`
  is passed explicitly because DGExt does not yet expose the lemma that the potential of a
  positive smooth heat kernel is smooth.  This is a regularity witness, not an extra geometric
  hypothesis; it is recorded in `the project notes`.
* `HasMFDerivAt` supplies the velocity `γ̇(t)` of the smooth curve in Corollary 9.4.  The
  inequality is the printed (9.2).
* The isoperimetric hypothesis of Theorem 10.1 is expressed with the `(n-1)`-dimensional
  Hausdorff measure of the topological boundary and the sharp Euclidean constant
  `n^n ω_n`; `euclideanIsoperimetricConstant` is that constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open MeasureTheory
open Filter
open DifferentialGeometry
open scoped ENNReal Manifold ContDiff

universe u uE uH

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [T3Space M]

local instance instMeasurableSpacePerelman : MeasurableSpace M := borel M
local instance instBorelSpacePerelman : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [T3Space M] in
/-- Spatial slices of a jointly smooth function are smooth at interior times.  This is used to
derive the slice smoothness required by `hessianSec` from the source's joint `C∞` assumption. -/
theorem contMDiffOn_slice_of_mem_nhds {J : Set ℝ} {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) (J ×ˢ Set.univ))
    {t : ℝ} (ht : J ∈ nhds t) : ContMDiff I 𝓘(Real, Real) ∞ (f t) := by
  intro y
  have hreg : J ×ˢ (Set.univ : Set M) ∈ nhds (t, y) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ht Filter.univ_mem
  have hF : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) (t, y) := hf.contMDiffAt hreg
  have hg : ContMDiffAt I (𝓘(Real, Real).prod I) ∞ (fun y : M => (t, y)) y :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h := hF.comp y hg
  simpa [Function.comp_def] using h

/-- Perelman's fundamental solution `u = (4π (T - t))^{-n/2} e^{-f}` of the conjugate heat
equation (arXiv:math/0211159v1, Proposition 9.1, `main.tex` lines 991–996). -/
def perelmanU (n : ℕ) (T : ℝ) (f : ℝ → M → ℝ) (t : ℝ) (y : M) : ℝ :=
  Real.rpow (4 * Real.pi * (T - t)) (-(n : ℝ) / 2) * Real.exp (-(f t y))

/-- Perelman's `v = [(T-t)(2Δf - |∇f|² + R) + f - n] u` from Proposition 9.1
(arXiv:math/0211159v1, `main.tex` lines 993–996). -/
def perelmanV {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (n : ℕ) (T : ℝ) (f : ℝ → M → ℝ)
    (t : ℝ) (y : M) : ℝ :=
  let g := S.base.metric t
  ((T - t) * (2 * laplacianAt (I := I) (flowG (I := I) S) t (f t) y -
      g.inner y (gradientFun (I := I) g (f t) y) (gradientFun (I := I) g (f t) y) +
      S.scalar t y) + f t y - (n : ℝ)) * perelmanU (M := M) n T f t y

/-- The integrand `|Ric + ∇²f - (1/(2(T-t))) g|²` of Perelman's identity (9.1), evaluated at `y`.
The Hessian is DG's `hessianSec` of `f t`; `hf` is the smoothness proof of that time slice. -/
def perelmanHarnackNormSq {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (f : ℝ → M → ℝ)
    (t : ℝ) (hf : ContMDiff I 𝓘(Real, Real) ∞ (f t)) (y : M) : ℝ :=
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  let g := S.base.metric t
  let Hess := hessianSec (I := I) (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) (f t) hf
  normSq0S (I := I) g y 2
    (metricRicciAt (I := I) g y + Hess y -
      (1 / (2 * (T - t))) • (metricTensorField (I := I) g y))

/-- Proposition 9.1 of arXiv:math/0211159v1 (`main.tex` lines 991–997) with the standard
Kleiner–Lott correction (`sources/KL/src-math_0605667v5/main.tex` lines 4356–4363, Proposition
`localized`, cf. Proposition I.9.1: "We note that the right-hand side of I.(9.1) should be
multiplied by `u`"): if `g_ij(t)` is a Ricci flow on `0 ≤ t ≤ T` and
`u = (4π(T-t))^{-n/2} e^{-f}` satisfies the conjugate heat equation `□* u = -u_t - Δu + Ru = 0`,
then `v = [(T-t)(2Δf - |∇f|² + R) + f - n] u` satisfies
`□* v = -2(T-t) |Ric + ∇²f - (1/(2(T-t))) g|² u`.

Note: Perelman's original preprint (`sources/P/src-math_0211159v1/main.tex:997`) has a typographical
omission of the factor `u` on the right-hand side; the corrected identity matches Kleiner–Lott
(arXiv:math/0605667v5, line 4363).  Joint smoothness `_hfjoint` is required only on the preterminal
domain `(D.carrier ∩ Set.Iio T) ×ˢ Set.univ`, never at the pole time `T`. -/
def PerelmanProp9_1Statement : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (T : ℝ), (∀ t ∈ D.carrier, t ≤ T) → (∀ t ∈ D.carrier, 0 ≤ t) →
  ∀ (f : ℝ → M → ℝ),
    ∀ (_hfjoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ)),
    ∀ (_hu : ∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S (perelmanU (M := M) (Module.finrank ℝ E) T f) t y = 0),
    ∀ (t : ℝ), ∀ (ht : t ∈ D.regular), ∀ (_htT : t < T), ∀ y : M,
      conjHeatOp (I := I) S (perelmanV (I := I) S (Module.finrank ℝ E) T f) t y =
        -2 * (T - t) *
          perelmanHarnackNormSq (I := I) S T f t
            (contMDiffOn_slice_of_mem_nhds (I := I) (M := M) _hfjoint
              (Filter.inter_mem (D.regular_mem_nhds ht) (isOpen_Iio.mem_nhds _htT))) y *
          perelmanU (M := M) (Module.finrank ℝ E) T f t y


/-- Corollary 9.3 of arXiv:math/0211159v1 (`main.tex` lines 1005–1007): under the assumptions of
Proposition 9.1, if `u` tends to a `δ`-function as `t → T`, then `v ≤ 0` for all `t < T`.

Joint smoothness `_hfjoint` is required only on the preterminal domain
`(D.carrier ∩ Set.Iio T) ×ˢ Set.univ`, since the fundamental solution has a pole at `t = T`. -/
def PerelmanCor9_3Statement [CompactSpace M] [BoundarylessManifold I M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (x : M), ∀ (T : ℝ), ∀ (_hT : T ∈ D.carrier),
  ∀ (_hT0 : ∀ t ∈ D.carrier, 0 ≤ t), ∀ (_hTT : ∀ t ∈ D.carrier, t ≤ T),
  ∀ (f : ℝ → M → ℝ),
    ∀ (_hfjoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ)),
    (∀ t ∈ D.regular, t < T → ∀ y : M,
      conjHeatOp (I := I) S
        (perelmanU (M := M) (Module.finrank ℝ E) T f) t y = 0) →
    (∀ φ : M → ℝ, Continuous φ →
      Tendsto
        (fun t : ℝ => ∫ y, φ y * perelmanU (M := M) (Module.finrank ℝ E) T f t y
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))
        (nhdsWithin T (D.carrier ∩ Set.Iio T))
        (nhds (φ x))) →
    ∀ (t : ℝ), ∀ (_ht : t ∈ D.carrier), ∀ (_htT : t < T), ∀ y : M,
      perelmanV (I := I) S (Module.finrank ℝ E) T f t y ≤ 0

/-- Corollary 9.4 of arXiv:math/0211159v1 (`main.tex` lines 1017–1021), inequality (9.2):
under the assumptions of Corollary 9.3, for any smooth curve `γ(t)` in `M`,
`- d/dt f(γ(t),t) ≤ 1/2 (R(γ(t),t) + |γ̇(t)|²) - f(γ(t),t) / (2(T-t))`.

Joint smoothness `_hfjoint` is required only on the preterminal domain
`(D.carrier ∩ Set.Iio T) ×ˢ Set.univ`, and `derivWithin ... (D.carrier ∩ Set.Iio T) t` gives the
appropriate one-sided derivative at an included initial endpoint and the ordinary derivative at
interior times. -/
def PerelmanCor9_4Statement [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (_hpos : IsHeatKernelPositive D K),
  ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x : M), ∀ (T : ℝ), ∀ (_hT : T ∈ D.carrier),
  ∀ (_hT0 : ∀ t ∈ D.carrier, 0 ≤ t), ∀ (_hTT : ∀ t ∈ D.carrier, t ≤ T),
  ∀ (f : ℝ → M → ℝ),
    ∀ (_hfjoint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : ℝ × M => f q.1 q.2) ((D.carrier ∩ Set.Iio T) ×ˢ Set.univ)),
    ∀ (_hu : ∀ t ∈ D.carrier, t < T → ∀ y : M,
      perelmanU (M := M) (Module.finrank ℝ E) T f t y = K x T y t),
    ∀ (t : ℝ), ∀ (_ht : t ∈ D.carrier), ∀ (_htT : t < T),
    ∀ (γ : ℝ → M), ∀ (_hγ : ContMDiff 𝓘(Real, Real) I ∞ γ),
      -derivWithin (fun s : ℝ => f s (γ s)) (D.carrier ∩ Set.Iio T) t ≤
        1 / 2 * (S.scalar t (γ t) +
          (S.base.metric t).inner (γ t)
            ((mfderiv 𝓘(Real, Real) I γ t) 1) ((mfderiv 𝓘(Real, Real) I γ t) 1)) -
          f t (γ t) / (2 * (T - t))



/-- The path-integrated consequence of Corollary 9.4, inequality (9.2), used at manuscript
lines 1212–1217: in backward time `v = T - t`, with `f_v(y) = f(y, T - v)`,
`f_b(y) ≤ √(a/b) f_a(y) + (1/(2√b)) ∫_a^b √v R_v(y) dv` for `0 < a ≤ b`.

This is the exact integrated inequality displayed in the manuscript; it is obtained by applying
(9.2) to the constant spatial path through `y` in backward time and integrating.  The statement
does not carry a separate joint-smoothness hypothesis. -/
def PerelmanHarnackEq9_2Statement [CompactSpace M] [BoundarylessManifold I M]
    [ConnectedSpace M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (_hpos : IsHeatKernelPositive D K),
  ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x : M), ∀ (T : ℝ), ∀ (_hT : T ∈ D.carrier),
  ∀ (_hT0 : ∀ t ∈ D.carrier, 0 ≤ t), ∀ (_hTT : ∀ t ∈ D.carrier, t ≤ T),
  ∀ (f : ℝ → M → ℝ),
    ∀ (_hu : ∀ t ∈ D.carrier, t < T → ∀ y : M,
      perelmanU (M := M) (Module.finrank ℝ E) T f t y = K x T y t),
    ∀ (a b : ℝ), 0 < a → a ≤ b →
    ∀ (_ha : T - a ∈ D.regular), ∀ (_hb : T - b ∈ D.regular),
    ∀ y : M,
      f (T - b) y ≤ Real.sqrt (a / b) * f (T - a) y +
        (1 / (2 * Real.sqrt b)) *
          ∫ v in a..b, Real.sqrt v * S.scalar (T - v) y

/-! ## The pseudolocality theorem (Theorem 10.1) -/

/-- The Riemannian norm `|Rm|(x,t)`. -/
def perelmanRmNormAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
    (metricRm04At (I := I) (M := M) (S.base.metric t) x))

/-- The sharp Euclidean isoperimetric constant `c_n = n^n ω_n`, where `ω_n` is the volume of the
unit ball in `ℝ^n`.  It is the constant in `|∂Ω|^n ≥ c_n |Ω|^{n-1}`. -/
def euclideanIsoperimetricConstant (n : ℕ) : ℝ :=
  (n : ℝ) ^ n *
    ((volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 1)).toReal

/-- The normalized `d`-dimensional Riemannian Hausdorff measure of a set, computed with the
metric induced by `g`.  The normalization is the one that makes it equal to Lebesgue measure on
Euclidean space, so it is the Riemannian `d`-volume (surface area for `d = n - 1`). -/
def riemannianHausdorffMeasure {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (d : ℕ) : Measure M :=
  letI : EMetricSpace M := inducedEMetricSpace (I := I) (S.base.metric t)
  MeasureTheory.normalizedHausdorffMeasure d

/-- The boundary volume `Vol(∂Ω)` at time `t`, i.e. the `(n-1)`-dimensional Hausdorff measure of
the topological boundary. -/
def boundaryVolume {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (Ω : Set M) : ℝ≥0∞ :=
  riemannianHausdorffMeasure (I := I) S t (Module.finrank ℝ E - 1) (frontier Ω)

/-- The isoperimetric hypothesis of Theorem 10.1 at time zero:
`Vol(∂Ω)^n ≥ (1-δ) c_n Vol(Ω)^{n-1}` for every `Ω ⊂ B(x₀, r₀)` at `t = 0`. -/
def isoperimetricConditionAtZero {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (x₀ : M) (r₀ δ c : ℝ) : Prop :=
  ∀ Ω : Set M, Ω ⊆ riemannianBallOf (I := I) (S.base.metric 0) x₀ r₀ →
    (boundaryVolume (I := I) S 0 Ω) ^ (Module.finrank ℝ E) ≥
      ENNReal.ofReal (1 - δ) * ENNReal.ofReal c *
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric 0) Ω) ^
          (Module.finrank ℝ E - 1)

end FixedManifold

/-- Theorem 10.1 of arXiv:math/0211159v1 (`main.tex` lines 1055–1070): pseudolocality.

For every dimension `n` and `α > 0` there exist dimensional constants `δ > 0` and `ε > 0`
(uniform across all `n`-dimensional closed manifolds and Ricci flows) such that for a smooth
Ricci flow on the full closed slab `0 ≤ t ≤ (ε r₀)²`, if at `t = 0` one has `R(x) ≥ -r₀^{-2}`
and the isoperimetric inequality `Vol(∂Ω)^n ≥ (1-δ) c_n Vol(Ω)^{n-1}` for all `x, Ω ⊂ B(x₀, r₀)`,
then `|Rm|(x,t) ≤ α t^{-1} + (ε r₀)^{-2}` whenever `0 < t ≤ (ε r₀)²` and `dist_t(x, x₀) < ε r₀`.

The time domain is pinned to the full closed slab `D.carrier = Set.Icc 0 ((ε * r₀) ^ 2)` and the
scalar-curvature bound is local on `B(x₀, r₀)`
(`sources/P/src-math_0211159v1/main.tex:1058–1062`). -/
def PerelmanThm10_1Statement (n : ℕ) : Prop :=
  2 ≤ n →
  ∀ (α : ℝ), 0 < α →
  ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [T3Space M]
    [CompactSpace M] [BoundarylessManifold I M],
    Module.finrank ℝ E = n →
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (x₀ : M), ∀ (r₀ : ℝ), 0 < r₀ →
  ∀ (_hcarrier : D.carrier = Set.Icc 0 ((ε * r₀) ^ 2)),
  ∀ (_hiso : isoperimetricConditionAtZero (I := I) S x₀ r₀ δ
      (euclideanIsoperimetricConstant (Module.finrank ℝ E))),
  ∀ (_hR : ∀ x ∈ riemannianBallOf (I := I) (S.base.metric 0) x₀ r₀,
      -((r₀ ^ 2)⁻¹) ≤ S.scalar 0 x),
  ∀ (x : M), ∀ (t : ℝ), 0 < t → t ≤ (ε * r₀) ^ 2 →
    riemannianEDistOf (I := I) (S.base.metric t) x x₀ < ENNReal.ofReal (ε * r₀) →
    perelmanRmNormAt (I := I) S t x ≤ α * t⁻¹ + ((ε * r₀) ^ 2)⁻¹


end GenericTypeI.PendingPreview
