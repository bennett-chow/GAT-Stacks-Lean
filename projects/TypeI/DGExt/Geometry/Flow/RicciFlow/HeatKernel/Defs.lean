module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Equation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DGExt.Analysis.TimeInterval.Genuine

/-!
# Conjugate heat kernels, their measures, and conjugate heat flows on a Ricci flow

This file formalizes the time-dependent heat kernel `K(x, t; y, s)`, the conjugate heat kernel
measure `ν_{x, t; s}`, its potential `f` with `dν_{x, t; s} = (4πτ)^{-n/2} e^{-f} dg_s`,
conjugate heat propagation `P*_{s, t}` of measures, compatible families of probability measures
(conjugate heat flows), the statement of existence and uniqueness of the heat kernel on a closed
(compact, boundaryless) manifold, and the positivity statements: strict positivity on a closed
**connected** manifold, and, on an arbitrary closed manifold, positivity within the connected
component of the base point and vanishing outside it (the kernel of a disjoint union is the kernel
of each component). Bamler's standing assumption "M will always denote a compact, smooth manifold"
(§2.2) is read with his positivity `K > 0` (§2.3), which needs connectedness; the manuscript works
on one connected component (Section 5, line 661). The statements quantify over genuine time
intervals (`RealTimeInterval.IsGenuine`: an interval carrier with nonempty interior whose regular
times are its interior points) and over smooth heat kernels (`IsHeatKernelSmooth`); DG's
`RealTimeInterval` alone admits carriers such as `{0, 1}` with no regular time, on which `K ≡ 0`
satisfies `IsHeatKernel` (see `HeatKernel/Examples.lean`).

## Sources
* R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
  arXiv:2008.07093v3 (`HK08-arxiv-3.tex`), §2.3 "Heat operators and heat kernels", lines 323–375.
* Manuscript (`paper/generic-type-i.tex`), Section 5, lines 659–711.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- The forward heat operator `□ u (x, t) = (∂_t - Δ_{g(t)}) u (x, t)` coupled to a Ricci flow `S`.
Formalizes `□ := ∂_t - Δ_{g_t}` from Bamler, arXiv:2008.07093v3, §2.3, lines 325–328. -/
def heatOp
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (u : Real → M → Real) (t : Real) (x : M) : Real :=
  deriv (fun t' : Real => u t' x) t -
    laplacianAt (I := I) (flowG (I := I) S) t (u t) x

/-- The conjugate heat operator `□* v (y, s) = (-∂_s - Δ_{g(s)} + R(y, s)) v (y, s)` coupled to a
Ricci flow `S`. Formalizes `□* := -∂_t - Δ_{g_t} + R` from Bamler, arXiv:2008.07093v3, §2.3,
lines 330–334. -/
def conjHeatOp
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (v : Real → M → Real) (s : Real) (y : M) : Real :=
  -deriv (fun s' : Real => v s' y) s -
    laplacianAt (I := I) (flowG (I := I) S) s (v s) y +
    S.scalar s y * v s y

/-- A two-point spacetime function `K(x, t; y, s)` (represented as `K x t y s`) is a heat kernel
for the Ricci flow `S` on the time interval `D` if:
1. For each fixed `(y, s)` with `s ∈ D.carrier`, `(x, t) ↦ K(x, t; y, s)` is smooth on spatial
   slices `t ∈ D.carrier` with `s < t`, solves the forward heat equation `□ K(·, ·; y, s) = 0`
   for `t ∈ D.carrier` with `s < t`, and satisfies `lim_{t ↘ s} K(·, t; y, s) dg_t = δ_y` in the
   weak-* topology against continuous test functions `φ : M → ℝ` (on compact `M`, the weak
   topology on Radon/finite measures).
2. By duality, for each fixed `(x, t)` with `t ∈ D.carrier`, `(y, s) ↦ K(x, t; y, s)` is smooth
   on spatial slices `s ∈ D.carrier` with `s < t`, solves the conjugate heat equation
   `□* K(x, t; ·, ·) = 0` for `s ∈ D.carrier` with `s < t`, and satisfies
   `lim_{s ↗ t} K(x, t; ·, s) dg_s = δ_x` in the weak-* topology against continuous test
   functions `φ : M → ℝ`.

Positivity (`IsHeatKernelPositive`) and unit mass (`IsHeatKernelUnitMass`) are stated by Bamler
as consequences (lines 354–355) and are therefore defined as separate predicates below.
Formalizes Bamler, arXiv:2008.07093v3, §2.3, lines 349–353. -/
structure IsHeatKernel
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) : Prop where
  sliceSmooth_left :
    ∀ y : M, ∀ s ∈ D.carrier, ∀ t ∈ D.carrier, s < t →
      ContMDiff I 𝓘(Real, Real) ∞ (fun x => K x t y s)
  sliceSmooth_right :
    ∀ x : M, ∀ t ∈ D.carrier, ∀ s ∈ D.carrier, s < t →
      ContMDiff I 𝓘(Real, Real) ∞ (fun y => K x t y s)
  heat_eq :
    ∀ y : M, ∀ s ∈ D.carrier, ∀ t ∈ D.carrier, s < t → ∀ x : M,
      HasDerivWithinAt (fun t' : Real => K x t' y s)
        (laplacianAt (I := I) (flowG (I := I) S) t (fun x' => K x' t y s) x)
        D.carrier t
  heat_initial :
    ∀ y : M, ∀ s ∈ D.carrier, ∀ φ : M → Real, Continuous φ →
      Tendsto
        (fun t => ∫ x, φ x * K x t y s
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))
        (𝓝[D.carrier ∩ Set.Ioi s] s)
        (𝓝 (φ y))
  conj_heat_eq :
    ∀ x : M, ∀ t ∈ D.carrier, ∀ s ∈ D.carrier, s < t → ∀ y : M,
      HasDerivWithinAt (fun s' : Real => K x t y s')
        (-laplacianAt (I := I) (flowG (I := I) S) s (fun y' => K x t y' s) y +
          S.scalar s y * K x t y s)
        D.carrier s
  conj_heat_terminal :
    ∀ x : M, ∀ t ∈ D.carrier, ∀ φ : M → Real, Continuous φ →
      Tendsto
        (fun s => ∫ y, φ y * K x t y s
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
        (𝓝[D.carrier ∩ Set.Iio t] t)
        (𝓝 (φ x))

namespace IsHeatKernel

/-- At an interior (regular) time `t ∈ D.regular` with `s < t`, a heat kernel `K` satisfies the
two-sided time derivative forward heat equation `∂_t K(x, t; y, s) = Δ_{g(t)} K(·, t; y, s)(x)`. -/
theorem heat_eq_regular
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K)
    (y : M) {s : Real} (hs : s ∈ D.carrier)
    {t : Real} (ht : t ∈ D.regular) (hst : s < t) (x : M) :
    HasDerivAt (fun t' : Real => K x t' y s)
      (laplacianAt (I := I) (flowG (I := I) S) t (fun x' => K x' t y s) x) t :=
  (hK.heat_eq y s hs t (D.regular_subset ht) hst x).hasDerivAt (D.regular_mem_nhds ht)

/-- At an interior (regular) time `s ∈ D.regular` with `s < t`, a heat kernel `K` satisfies the
two-sided time derivative conjugate heat equation
`∂_s K(x, t; y, s) = -Δ_{g(s)} K(x, t; ·, s)(y) + R(y, s) K(x, t; y, s)`. -/
theorem conj_heat_eq_regular
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K)
    (x : M) {t : Real} (ht : t ∈ D.carrier)
    {s : Real} (hs : s ∈ D.regular) (hst : s < t) (y : M) :
    HasDerivAt (fun s' : Real => K x t y s')
      (-laplacianAt (I := I) (flowG (I := I) S) s (fun y' => K x t y' s) y +
        S.scalar s y * K x t y s) s :=
  (hK.conj_heat_eq x t ht s (D.regular_subset hs) hst y).hasDerivAt (D.regular_mem_nhds hs)

/-- Pointwise vanishing of `□ K(·, ·; y, s)` at regular times `t ∈ D.regular` with `s < t`.
Formalizes `□ K(·, ·; y, s) = 0` from Bamler, arXiv:2008.07093v3, §2.3, line 351. -/
theorem heatOp_eq_zero
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K)
    (y : M) {s : Real} (hs : s ∈ D.carrier)
    {t : Real} (ht : t ∈ D.regular) (hst : s < t) (x : M) :
    heatOp (I := I) S (fun t' x' => K x' t' y s) t x = 0 := by
  unfold heatOp
  rw [(hK.heat_eq_regular y hs ht hst x).deriv, sub_self]

/-- Pointwise vanishing of `□* K(x, t; ·, ·)` at regular times `s ∈ D.regular` with `s < t`.
Formalizes `□* K(x, t; ·, ·) = 0` from Bamler, arXiv:2008.07093v3, §2.3, line 353. -/
theorem conjHeatOp_eq_zero
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K)
    (x : M) {t : Real} (ht : t ∈ D.carrier)
    {s : Real} (hs : s ∈ D.regular) (hst : s < t) (y : M) :
    conjHeatOp (I := I) S (fun s' y' => K x t y' s') s y = 0 := by
  unfold conjHeatOp
  rw [(hK.conj_heat_eq_regular x ht hs hst y).deriv]
  ring

end IsHeatKernel

/-- Joint spacetime smoothness of a heat kernel `K(x, t; y, s)` on `D`:
for fixed `(y, s)`, `(t, x) ↦ K(x, t; y, s)` is smooth on `(D.regular ∩ (s, ∞)) × M` and
continuous on `(D.carrier ∩ (s, ∞)) × M`; for fixed `(x, t)`, `(s, y) ↦ K(x, t; y, s)` is
smooth on `(D.regular ∩ (-∞, t)) × M` and continuous on `(D.carrier ∩ (-∞, t)) × M`; and
`((t, x), (s, y)) ↦ K(x, t; y, s)` is jointly smooth on
`{((t, x), (s, y)) | s ∈ D.regular ∧ t ∈ D.regular ∧ s < t}`.
Formalizes the smoothness of `K` used in Bamler, arXiv:2008.07093v3, §2.3, lines 349–366, and
Manuscript (`paper/generic-type-i.tex`), Section 5, lines 678–680. -/
structure IsHeatKernelSmooth
    (D : RealTimeInterval)
    (K : M → Real → M → Real → Real) : Prop where
  jointSmooth_left :
    ∀ y : M, ∀ s ∈ D.carrier,
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q : Real × M => K q.2 q.1 y s)
        ((D.regular ∩ Set.Ioi s) ×ˢ Set.univ)
  jointCont_left :
    ∀ y : M, ∀ s ∈ D.carrier,
      ContinuousOn (fun q : Real × M => K q.2 q.1 y s)
        ((D.carrier ∩ Set.Ioi s) ×ˢ Set.univ)
  jointSmooth_right :
    ∀ x : M, ∀ t ∈ D.carrier,
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q : Real × M => K x t q.2 q.1)
        ((D.regular ∩ Set.Iio t) ×ˢ Set.univ)
  jointCont_right :
    ∀ x : M, ∀ t ∈ D.carrier,
      ContinuousOn (fun q : Real × M => K x t q.2 q.1)
        ((D.carrier ∩ Set.Iio t) ×ˢ Set.univ)
  jointSmooth_all :
    ContMDiffOn ((𝓘(Real, Real).prod I).prod (𝓘(Real, Real).prod I)) 𝓘(Real, Real) ∞
      (fun p : (Real × M) × (Real × M) => K p.1.2 p.1.1 p.2.2 p.2.1)
      {p : (Real × M) × (Real × M) |
        p.2.1 ∈ D.regular ∧ p.1.1 ∈ D.regular ∧ p.2.1 < p.1.1}

namespace IsHeatKernel

/-- A smooth heat kernel `K(·, ·; y, s)` restricts on any subinterval `D'` of `D ∩ (s, ∞)` to a
solution of DG's forward heat equation `DifferentialGeometry.Analysis.Parabolic.IsHeatOn`. -/
theorem isHeatOn
    {D D' : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (y : M) {s : Real} (hs : s ∈ D.carrier)
    (hcar : D'.carrier ⊆ D.carrier ∩ Set.Ioi s)
    (hreg : D'.regular ⊆ D.regular ∩ Set.Ioi s) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatOn D'
      (flowG (I := I) S) (fun t x => K x t y s) where
  jointSmooth := (hsm.jointSmooth_left y s hs).mono (Set.prod_mono hreg Set.Subset.rfl)
  jointCont := (hsm.jointCont_left y s hs).mono (Set.prod_mono hcar Set.Subset.rfl)
  sliceSmooth t ht := hK.sliceSmooth_left y s hs t (hcar ht).1 (hcar ht).2
  equation t ht x := by
    simpa only [zero_mul, add_zero] using
      hK.heat_eq_regular y hs (hreg ht).1 (hreg ht).2 x

/-- A smooth heat kernel `K(x, t; ·, ·)` restricts on any reverse subinterval `D_rev` (in backward
time `τ = t - s > 0`) to a solution of DG's conjugate heat equation
`DifferentialGeometry.RicciFlow.Entropy.IsConjHeatOn`. -/
theorem isConjHeatOn
    {D D_rev : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real}
    (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (x : M) {t : Real} (ht : t ∈ D.carrier)
    (hcar : ∀ τ ∈ D_rev.carrier, t - τ ∈ D.carrier ∧ 0 < τ)
    (hreg : ∀ τ ∈ D_rev.regular, t - τ ∈ D.regular ∧ 0 < τ) :
    IsConjHeatOn D_rev (flowG (I := I) S) S.scalar (fun s y => K x t y s) t where
  jointSmooth := by
    have hrev : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
        (fun q : Real × M => (t - q.1, q.2)) :=
      (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
    have hmaps : Set.MapsTo (fun q : Real × M => (t - q.1, q.2))
        (D_rev.regular ×ˢ Set.univ) ((D.regular ∩ Set.Iio t) ×ˢ Set.univ) := by
      intro q hq
      refine ⟨⟨(hreg q.1 hq.1).1, ?_⟩, Set.mem_univ _⟩
      change t - q.1 < t
      linarith [(hreg q.1 hq.1).2]
    exact (hsm.jointSmooth_right x t ht).comp hrev.contMDiffOn hmaps
  jointCont := by
    have hrev : Continuous (fun q : Real × M => (t - q.1, q.2)) :=
      (continuous_const.sub continuous_fst).prodMk continuous_snd
    have hmaps : Set.MapsTo (fun q : Real × M => (t - q.1, q.2))
        (D_rev.carrier ×ˢ Set.univ) ((D.carrier ∩ Set.Iio t) ×ˢ Set.univ) := by
      intro q hq
      refine ⟨⟨(hcar q.1 hq.1).1, ?_⟩, Set.mem_univ _⟩
      change t - q.1 < t
      linarith [(hcar q.1 hq.1).2]
    exact (hsm.jointCont_right x t ht).comp hrev.continuousOn hmaps
  sliceSmooth τ hτ := by
    have h1 : t - τ ∈ D.carrier := (hcar τ hτ).1
    have h2 : t - τ < t := by linarith [(hcar τ hτ).2]
    exact hK.sliceSmooth_right x t ht (t - τ) h1 h2
  equation τ hτ y := by
    have h1 : t - τ ∈ D.regular := (hreg τ hτ).1
    have h2 : t - τ < t := by linarith [(hreg τ hτ).2]
    have hsub : HasDerivAt (fun r : Real => t - r) (-1) τ := by
      have hsubRaw :=
        (hasDerivAt_const (x := τ) (c := t)).sub (hasDerivAt_id (x := τ))
      convert hsubRaw using 1 <;> first | rfl | norm_num
    have hcomp := (hK.conj_heat_eq_regular x ht h1 h2 y).comp τ hsub
    have hrev_eq :
        reverseHeat t (fun s y' => K x t y' s) τ = fun y' => K x t y' (t - τ) :=
      funext (fun y' => reverse_heat_apply t (fun s y' => K x t y' s) τ y')
    refine hcomp.congr_deriv ?_
    dsimp only [reverseFamily, laplacianAt]
    rw [hrev_eq]
    ring

end IsHeatKernel

/-- Strict positivity of a heat kernel: `K(x, t; y, s) > 0` for all `x, y ∈ M` and
`s, t ∈ D.carrier` with `s < t`.
Formalizes `K(x, t; y, s) > 0` from Bamler, arXiv:2008.07093v3, §2.3, line 354. This holds on a
connected closed manifold (`HeatKernelPositiveStatement`); on a disconnected one the kernel
vanishes between different components (`HeatKernelComponentStatement`). -/
def IsHeatKernelPositive
    (D : RealTimeInterval)
    (K : M → Real → M → Real → Real) : Prop :=
  ∀ x : M, ∀ t ∈ D.carrier, ∀ y : M, ∀ s ∈ D.carrier, s < t → 0 < K x t y s

/-- Unit-mass normalization of a conjugate heat kernel:
`∫_M K(x, t; y, s) dg_s(y) = 1` for all `x ∈ M` and `s, t ∈ D.carrier` with `s < t`.
Formalizes `∫_M K(x, t; ·, s) dg_s = 1` from Bamler, arXiv:2008.07093v3, §2.3, line 355. -/
def IsHeatKernelUnitMass
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) : Prop :=
  ∀ x : M, ∀ t ∈ D.carrier, ∀ s ∈ D.carrier, s < t →
    (∫ y, K x t y s
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) = 1

/-- The reproduction (Chapman–Kolmogorov / semigroup) identity for a heat kernel:
`K(x, t; z, r) = ∫_M K(x, t; y, s) K(y, s; z, r) dg_s(y)` for `r < s < t` in `D.carrier`.
Formalizes the semigroup identity from Bamler, arXiv:2008.07093v3, §2.3, line 374 (applied to
`u = K(·, ·; z, r)`) and Manuscript (`paper/generic-type-i.tex`), Section 5, lines 682, 695. -/
def IsHeatKernelSemigroup
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) : Prop :=
  ∀ x : M, ∀ t ∈ D.carrier, ∀ z : M, ∀ r ∈ D.carrier, ∀ s ∈ D.carrier,
    r < s → s < t →
      K x t z r =
        ∫ y, K x t y s * K y s z r
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)

/-- The conjugate heat kernel measure `ν_{x, t; s} = ν_{x, t}(s)` on `M` based at `(x, t)` and
evaluated at time `s`:
for `s < t`, `dν_{x, t; s}(y) := K(x, t; y, s) dg_s(y)`, and for `s = t` (or `t ≤ s`),
`ν_{x, t; t} := δ_x`.
Formalizes the Definition in Bamler, arXiv:2008.07093v3, §2.3, lines 358–361, and
Manuscript (`paper/generic-type-i.tex`), Section 5, lines 661–662. -/
def conjHeatKernelMeasure
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) (t s : Real) : Measure M :=
  if s < t then
    (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
      (fun y => ENNReal.ofReal (K x t y s))
  else
    Measure.dirac x

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- For `s < t`, `conjHeatKernelMeasure S K x t s` has density `K(x, t; ·, s)` with respect to
the Riemannian volume measure `dg_s`.
Formalizes `dν_{x, t; s} := K(x, t; ·, s) dg_s` from Bamler, arXiv:2008.07093v3, §2.3,
line 360. -/
theorem conjHeatKernelMeasure_of_lt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) {t s : Real} (hst : s < t) :
    conjHeatKernelMeasure (I := I) S K x t s =
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
        (fun y => ENNReal.ofReal (K x t y s)) := by
  simp [conjHeatKernelMeasure, hst]

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- At `s = t`, the conjugate heat kernel measure is the Dirac measure `ν_{x, t; t} = δ_x`.
Formalizes `ν_{x, t; t} := δ_x` from Bamler, arXiv:2008.07093v3, §2.3, line 360. -/
@[simp] theorem conjHeatKernelMeasure_self
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) (t : Real) :
    conjHeatKernelMeasure (I := I) S K x t t = Measure.dirac x := by
  simp [conjHeatKernelMeasure]

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- At `s = t`, `ν_{x, t; t} = δ_x` is a probability measure. -/
instance isProbabilityMeasure_conjHeatKernelMeasure_self
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) (t : Real) :
    IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t t) := by
  rw [conjHeatKernelMeasure_self]
  infer_instance

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Integration of a function `φ : M → ℝ` against `ν_{x, t; s}` for `s < t` when `K(x, t; ·, s)`
is continuous and nonnegative reduces to `∫ y, φ y * K x t y s ∂dg_s`. -/
theorem integral_conjHeatKernelMeasure_of_lt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    {x : M} {t s : Real} (hst : s < t)
    (hKcont : Continuous (fun y => K x t y s))
    (hKnonneg : ∀ y : M, 0 ≤ K x t y s)
    (φ : M → Real) :
    (∫ y, φ y ∂conjHeatKernelMeasure (I := I) S K x t s) =
      ∫ y, φ y * K x t y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) := by
  rw [conjHeatKernelMeasure_of_lt S K x hst]
  have hmeas : AEMeasurable (fun y : M => ENNReal.ofReal (K x t y s))
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    (ENNReal.measurable_ofReal.comp hKcont.measurable).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (hKnonneg y), smul_eq_mul, mul_comm]

/-- Whenever `K` is a heat kernel with nonnegative density and unit mass (`IsHeatKernelUnitMass`),
the conjugate heat kernel measure `ν_{x, t; s}` is a probability measure for all `s, t ∈ D.carrier`
with `s ≤ t`. -/
theorem isProbabilityMeasure_conjHeatKernelMeasure
    [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K)
    (hnonneg : ∀ x : M, ∀ t ∈ D.carrier, ∀ y : M, ∀ s ∈ D.carrier, s < t → 0 ≤ K x t y s)
    (hmass : IsHeatKernelUnitMass (I := I) S K)
    {x : M} {t s : Real} (ht : t ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s ≤ t) :
    IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t s) := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  · refine ⟨?_⟩
    rw [conjHeatKernelMeasure_of_lt S K x hlt,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcont : Continuous (fun y => K x t y s) :=
      (hK.sliceSmooth_right x t ht s hs hlt).continuous
    have hint : Integrable (fun y => K x t y s)
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        (S.base.metric s) hcont (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)]
        fun y => K x t y s :=
      Filter.Eventually.of_forall (fun y => hnonneg x t ht y s hs hlt)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hmass x t ht s hs hlt,
      ENNReal.ofReal_one]
  · infer_instance

/-- Statement that for any Ricci flow `S` on a closed (compact, boundaryless) manifold over a
genuine time interval and any smooth heat kernel `K`, the conjugate heat kernel measure
`ν_{x, t; s}` is a probability measure for all `s, t ∈ D.carrier` with `s ≤ t` (without assuming
positivity and unit mass as separate hypotheses). Its proof combines mass conservation for
`□* v = 0` with the terminal limit `δ_x` and the parabolic maximum principle (`K ≥ 0`). -/
def ConjHeatKernelMeasureIsProbabilityStatement
    [CompactSpace M] [BoundarylessManifold I M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine → ∀ (S : SolutionOn (I := I) (M := M) D),
    IsSolutionOn (I := I) S →
    ∀ K : M → Real → M → Real → Real,
      IsHeatKernel (I := I) S K → IsHeatKernelSmooth (I := I) D K →
      ∀ x : M, ∀ t ∈ D.carrier, ∀ s ∈ D.carrier, s ≤ t →
        IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t s)

/-- The conjugate heat kernel measure `ν_{x, t; s}` bundled as a
`MeasureTheory.ProbabilityMeasure M` given `IsProbabilityMeasure (conjHeatKernelMeasure S K x t s)`.
Formalizes Bamler, arXiv:2008.07093v3, §2.3, lines 358–361. -/
def conjHeatKernelProbMeasure
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) (t s : Real)
    (h : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t s) := by infer_instance) :
    ProbabilityMeasure M :=
  ⟨conjHeatKernelMeasure (I := I) S K x t s, h⟩

omit [CompleteSpace E] [IsManifold I 1 M] in
@[simp] theorem conjHeatKernelProbMeasure_toMeasure
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) (t s : Real)
    (h : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t s)) :
    (conjHeatKernelProbMeasure (I := I) S K x t s h : Measure M) =
      conjHeatKernelMeasure (I := I) S K x t s :=
  rfl

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- At `s = t`, the bundled probability measure `conjHeatKernelProbMeasure S K x t t` is
`MeasureTheory.diracProba x`. -/
@[simp] theorem conjHeatKernelProbMeasure_self
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) (t : Real) :
    conjHeatKernelProbMeasure (I := I) S K x t t = diracProba x := by
  ext A hA
  simp [conjHeatKernelProbMeasure, diracProba]

/-- Weak convergence of `ν_{x, t; s}` to `δ_x` as `s ↗ t` in Mathlib's weak convergence topology on
`ProbabilityMeasure M` (induced from `WeakDual ℝ≥0 (M →ᵇ ℝ≥0)`). -/
theorem tendsto_conjHeatKernelProbMeasure_nhdsLT
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (hK : IsHeatKernel (I := I) S K)
    (hnonneg : ∀ x : M, ∀ t ∈ D.carrier, ∀ y : M, ∀ s ∈ D.carrier, s < t → 0 ≤ K x t y s)
    (x : M) {t : Real} (ht : t ∈ D.carrier)
    (hprob : ∀ s : Real, IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t s)) :
    Tendsto
      (fun s => conjHeatKernelProbMeasure (I := I) S K x t s (hprob s))
      (𝓝[D.carrier ∩ Set.Iio t] t)
      (𝓝 (diracProba x)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have hlim := hK.conj_heat_terminal x t ht φ φ.continuous
  have hdirac : (∫ y, φ y ∂(diracProba x : Measure M)) = φ x :=
    integral_dirac' (fun y => φ y) x φ.continuous.stronglyMeasurable
  rw [hdirac]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (integral_conjHeatKernelMeasure_of_lt S K hs.2
    (hK.sliceSmooth_right x t ht s hs.1 hs.2).continuous
    (fun y => hnonneg x t ht y s hs.1 hs.2) φ).symm

/-- The conjugate heat kernel potential `f` defined by
`dν_{x, t; s}(y) = (4π(t - s))^{-n/2} e^{-f(y, s)} dg_s(y)` for `s < t`, reusing DG's
`DifferentialGeometry.RicciFlow.Entropy.perelmanPotential`.
Formalizes Bamler, arXiv:2008.07093v3, §2.3, lines 364–366, and
Manuscript (`paper/generic-type-i.tex`), Section 5, lines 9–10, 1062. -/
def conjHeatKernelPotential
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    (K : M → Real → M → Real → Real)
    (x : M) (t : Real) (y : M) (s : Real) : Real :=
  perelmanPotential (Module.finrank Real E) (t - s) (fun y' => K x t y' s) y

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
/-- For `s < t` and positive heat kernel `K(x, t; ·, s) > 0`, the Perelman density of
`conjHeatKernelPotential` at backward time `τ = t - s` recovers `K(x, t; y, s)`:
`(4π(t - s))^{-n/2} e^{-f(y, s)} = K(x, t; y, s)`.
Formalizes Bamler, arXiv:2008.07093v3, §2.3, line 365. -/
theorem perelmanDensity_conjHeatKernelPotential
    (K : M → Real → M → Real → Real)
    (x : M) {t s : Real} (hst : s < t)
    (hpos : ∀ y : M, 0 < K x t y s) :
    perelmanDensity (Module.finrank Real E) (t - s)
        (fun y => conjHeatKernelPotential E K x t y s) =
      fun y => K x t y s :=
  density_potential (Module.finrank Real E) (fun y => K x t y s) (sub_pos.mpr hst) hpos

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- For `s < t` and positive heat kernel `K(x, t; ·, s) > 0`, the Perelman weighted measure
`(4π(t - s))^{-n/2} e^{-f} dg_s` associated to `conjHeatKernelPotential` equals the conjugate
heat kernel measure `ν_{x, t; s}`.
Formalizes `dν_{x, t; s} = (4πτ)^{-n/2} e^{-f} dg_s` from Bamler, arXiv:2008.07093v3, §2.3,
line 365. -/
theorem perelmanWeightedMeasure_conjHeatKernelPotential_eq_conjHeatKernelMeasure
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) {t s : Real} (hst : s < t)
    (hpos : ∀ y : M, 0 < K x t y s) :
    perelmanWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
        (Module.finrank Real E) (t - s)
        (fun y => conjHeatKernelPotential E K x t y s) =
      conjHeatKernelMeasure (I := I) S K x t s := by
  rw [conjHeatKernelMeasure_of_lt S K x hst]
  exact weighted_potential
    (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
    (Module.finrank Real E) (fun y => K x t y s) (sub_pos.mpr hst) hpos

/-- The Euclidean heat kernel formula
`K_Euc(x, t; y, s) = (4π(t - s))^{-n/2} exp(-d(x, y)^2 / (4(t - s)))` on the model space `E` of
dimension `n = Module.finrank Real E`.
Formalizes Bamler, arXiv:2008.07093v3, §2.3, line 367. -/
def euclideanSpaceHeatKernel
    (E : Type uE) [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    (x : E) (t : Real) (y : E) (s : Real) : Real :=
  perelmanDensityPrefactor (Module.finrank Real E) (t - s) *
    Real.exp (-dist x y ^ 2 / (4 * (t - s)))

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
/-- For `s < t`, the Euclidean heat kernel on `E` is strictly positive. -/
theorem euclideanSpaceHeatKernel_pos
    (x : E) {t s : Real} (hst : s < t) (y : E) :
    0 < euclideanSpaceHeatKernel E x t y s :=
  mul_pos (prefactor_pos (Module.finrank Real E) (sub_pos.mpr hst)) (Real.exp_pos _)

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
/-- Sanity check (Bamler, arXiv:2008.07093v3, §2.3, line 367): for the Euclidean heat kernel on
`E` and `s < t` (`τ = t - s > 0`), the conjugate heat kernel potential reduces to
`f(y, s) = d(x, y)^2 / (4(t - s))`. -/
theorem conjHeatKernelPotential_euclideanSpaceHeatKernel
    (x : E) {t s : Real} (hst : s < t) (y : E) :
    conjHeatKernelPotential (M := E) E (euclideanSpaceHeatKernel E) x t y s =
      dist x y ^ 2 / (4 * (t - s)) := by
  unfold conjHeatKernelPotential perelmanPotential euclideanSpaceHeatKernel
  have hpref : perelmanDensityPrefactor (Module.finrank Real E) (t - s) ≠ 0 :=
    (prefactor_pos (Module.finrank Real E) (sub_pos.mpr hst)).ne'
  rw [mul_div_cancel_left₀ _ hpref, Real.log_exp, neg_div, neg_neg]

/-- Forward scalar heat propagation `P_{s, t} u (x) = ∫_M u(y) dν_{x, t; s}(y)` from time `s` to
time `t` (`s ≤ t`).
Formalizes Bamler, arXiv:2008.07093v3, §2.3, lines 368–375, and Manuscript
(`paper/generic-type-i.tex`), Section 5, line 726 (`P^g_{v, u}`). -/
def heatPropagate
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (s t : Real) (u : M → Real) (x : M) : Real :=
  ∫ y, u y ∂conjHeatKernelMeasure (I := I) S K x t s

/-- Conjugate heat propagation `P*_{s, t} μ = ∫_M ν_{y, t; s} dμ(y)` of a measure `μ` on `M`
backward from time `t` to time `s` (`s ≤ t`), defined via the Giry monad `Measure.bind`.
Formalizes `P*_{s, t}` and `μ_{s'} = ∫ ν_{y, s; s'} dμ_s(y)` from Manuscript
(`paper/generic-type-i.tex`), Section 5, lines 661–674. -/
def conjHeatPropagate
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (s t : Real) (μ : Measure M) : Measure M :=
  μ.bind (fun y => conjHeatKernelMeasure (I := I) S K y t s)

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- At `s = t`, conjugate heat propagation `P*_{t, t}` is the identity on measures. -/
@[simp] theorem conjHeatPropagate_self
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (t : Real) (μ : Measure M) :
    conjHeatPropagate (I := I) S K t t μ = μ := by
  simp [conjHeatPropagate]

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- When `(y, z) ↦ K(y, t; z, s)` is jointly measurable, `y ↦ conjHeatKernelMeasure S K y t s`
is a measurable map `M → Measure M`. -/
theorem measurable_conjHeatKernelMeasure
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (t s : Real)
    (hmeas : Measurable (fun p : M × M => K p.1 t p.2 s)) :
    Measurable (fun y : M => conjHeatKernelMeasure (I := I) S K y t s) := by
  by_cases hst : s < t
  · have : IsFiniteMeasureOnCompacts
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) (S.base.metric s)
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp_rw [conjHeatKernelMeasure_of_lt S K _ hst, withDensity_apply _ hA]
    exact (ENNReal.measurable_ofReal.comp hmeas).lintegral_prod_right'
  · have heq : (fun y : M => conjHeatKernelMeasure (I := I) S K y t s) = Measure.dirac := by
      funext y
      simp [conjHeatKernelMeasure, hst]
    rw [heq]
    exact Measure.measurable_dirac

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Propagating a Dirac measure `δ_x` from `t` to `s` by `P*_{s, t}` yields `ν_{x, t; s}`. -/
theorem conjHeatPropagate_dirac
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x : M) (s t : Real)
    (hmeas : Measurable (fun p : M × M => K p.1 t p.2 s)) :
    conjHeatPropagate (I := I) S K s t (Measure.dirac x) =
      conjHeatKernelMeasure (I := I) S K x t s :=
  Measure.dirac_bind (measurable_conjHeatKernelMeasure S K t s hmeas) x

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- For `s < t` and an `SFinite` measure `μ` (in particular any probability or finite measure),
`P*_{s, t} μ = conjHeatPropagate S K s t μ` has density `z ↦ ∫⁻ y, K(y, t; z, s) dμ(y)` with
respect to the Riemannian volume measure `dg_s`. -/
theorem conjHeatPropagate_eq_withDensity_of_lt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    {s t : Real} (hst : s < t)
    (hmeas : Measurable (fun p : M × M => K p.1 t p.2 s))
    (μ : Measure M) [SFinite μ] :
    conjHeatPropagate (I := I) S K s t μ =
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).withDensity
        (fun z => ∫⁻ y, ENNReal.ofReal (K y t z s) ∂μ) := by
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) (S.base.metric s)
  ext A hA
  rw [conjHeatPropagate,
    Measure.bind_apply hA (measurable_conjHeatKernelMeasure S K t s hmeas).aemeasurable,
    withDensity_apply _ hA]
  simp_rw [conjHeatKernelMeasure_of_lt S K _ hst, withDensity_apply _ hA]
  exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hmeas).aemeasurable

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- If `μ` is a probability measure and each `ν_{y, t; s}` is a probability measure, then
`P*_{s, t} μ = conjHeatPropagate S K s t μ` is a probability measure. -/
theorem isProbabilityMeasure_conjHeatPropagate
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (s t : Real) (μ : Measure M) [IsProbabilityMeasure μ]
    (hmeas : Measurable (fun p : M × M => K p.1 t p.2 s))
    (hprob : ∀ y : M, IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K y t s)) :
    IsProbabilityMeasure (conjHeatPropagate (I := I) S K s t μ) :=
  isProbabilityMeasure_bind
    (measurable_conjHeatKernelMeasure S K t s hmeas).aemeasurable
    (Filter.Eventually.of_forall hprob)

/-- A family of measures `(μ_s)_{s ∈ J}` on a time subset `J ⊆ D.carrier` is a conjugate heat flow
of probability measures (compatible under `P*`) if each `μ_s` (`s ∈ J`) is a probability measure
and `μ_{s'} = P*_{s', s} μ_s = ∫_M ν_{y, s; s'} dμ_s(y)` for all `s, s' ∈ J` with `s' < s`.
Formalizes compatible families of probability measures under `P*` from Manuscript
(`paper/generic-type-i.tex`), Section 5, lines 661–674. -/
structure IsConjHeatFlowOn
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (J : Set Real)
    (μ : Real → Measure M) : Prop where
  subset_carrier : J ⊆ D.carrier
  isProbability : ∀ s ∈ J, IsProbabilityMeasure (μ s)
  compatible : ∀ s ∈ J, ∀ s' ∈ J, s' < s →
    μ s' = conjHeatPropagate (I := I) S K s' s (μ s)

/-- A family of probability measures `(μ_s)` on the entire time interval `D.carrier` compatible
under `P*`. -/
abbrev IsConjHeatFlow
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (μ : Real → Measure M) : Prop :=
  IsConjHeatFlowOn (I := I) S K D.carrier μ

/-- A family of bundled `ProbabilityMeasure M` on `J ⊆ D.carrier` compatible under `P*`. -/
def IsConjHeatProbFlowOn
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (J : Set Real)
    (μ : Real → ProbabilityMeasure M) : Prop :=
  IsConjHeatFlowOn (I := I) S K J (fun s => (μ s : Measure M))

/-- A family of bundled `ProbabilityMeasure M` on `D.carrier` compatible under `P*`. -/
abbrev IsConjHeatProbFlow
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (μ : Real → ProbabilityMeasure M) : Prop :=
  IsConjHeatProbFlowOn (I := I) S K D.carrier μ

namespace IsConjHeatFlowOn

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- Compatibility under `P*_{s', s}` holds for all `s' ≤ s` in `J` (including `s' = s`). -/
theorem compatible_le
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {K : M → Real → M → Real → Real}
    {J : Set Real} {μ : Real → Measure M}
    (hμ : IsConjHeatFlowOn (I := I) S K J μ)
    {s s' : Real} (hs : s ∈ J) (hs' : s' ∈ J) (hle : s' ≤ s) :
    μ s' = conjHeatPropagate (I := I) S K s' s (μ s) := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact hμ.compatible s hs s' hs' hlt
  · exact (conjHeatPropagate_self S K s' (μ s')).symm

end IsConjHeatFlowOn

/-- Existence and uniqueness of a smooth heat kernel with unit mass and the semigroup property for a
given Ricci flow `S` on `D`; uniqueness among smooth heat kernels. Positivity is not part of this
predicate: it holds on connected manifolds only (`HeatKernelPositiveStatement`,
`HeatKernelComponentStatement`). -/
def HasUniqueHeatKernel
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∃ K : M → Real → M → Real → Real,
    IsHeatKernel (I := I) S K ∧
    IsHeatKernelSmooth (I := I) D K ∧
    IsHeatKernelUnitMass (I := I) S K ∧
    IsHeatKernelSemigroup (I := I) S K ∧
    ∀ K' : M → Real → M → Real → Real,
      IsHeatKernel (I := I) S K' → IsHeatKernelSmooth (I := I) D K' →
      ∀ x : M, ∀ t ∈ D.carrier, ∀ y : M, ∀ s ∈ D.carrier,
        s < t → K' x t y s = K x t y s

/-- Statement (to be proved in Phase 4) that on a closed (compact, boundaryless) manifold `M`,
every Ricci flow `S` on a genuine time interval `D` admits a unique smooth heat kernel `K`, which
has unit mass on every earlier time slice and satisfies the reproduction/semigroup property. `M`
need not be connected. Formalizes Bamler, arXiv:2008.07093v3, §2.3, lines 349–375, and Manuscript
(`paper/generic-type-i.tex`), Section 5, lines 661–696. -/
def HeatKernelExistsUniqueStatement
    [CompactSpace M] [BoundarylessManifold I M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine → ∀ (S : SolutionOn (I := I) (M := M) D),
    IsSolutionOn (I := I) S → HasUniqueHeatKernel (I := I) S

/-- Statement (to be proved in Phase 4) that on a closed **connected** manifold every smooth heat
kernel of a Ricci flow on a genuine time interval is strictly positive: `K(x, t; y, s) > 0` for all
`x, y` and `s < t` in `D.carrier`. Formalizes `K(x, t; y, s) > 0` from Bamler, arXiv:2008.07093v3,
§2.3, line 354, on one connected component as in the manuscript (`paper/generic-type-i.tex`,
Section 5, line 661: "Let g(t) be a Ricci flow on a closed connected three-manifold M"). -/
def HeatKernelPositiveStatement
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine → ∀ (S : SolutionOn (I := I) (M := M) D),
    IsSolutionOn (I := I) S →
    ∀ K : M → Real → M → Real → Real,
      IsHeatKernel (I := I) S K → IsHeatKernelSmooth (I := I) D K → IsHeatKernelPositive D K

/-- Statement (to be proved in Phase 4) of the component reduction on an arbitrary closed manifold:
over a genuine time interval, a smooth heat kernel `K(x, t; y, s)` (`s < t` in `D.carrier`) is
strictly positive when `y` lies in the connected component of `x`, and vanishes otherwise. The
manuscript's convention "On a disconnected manifold a terminal kernel always means a terminal kernel
of one component" (line 661) and the reduction of the headline to connected manifolds (Section 1,
lines 109-116) rest on this. -/
def HeatKernelComponentStatement
    [CompactSpace M] [BoundarylessManifold I M] : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine → ∀ (S : SolutionOn (I := I) (M := M) D),
    IsSolutionOn (I := I) S →
    ∀ K : M → Real → M → Real → Real,
      IsHeatKernel (I := I) S K → IsHeatKernelSmooth (I := I) D K →
      ∀ x : M, ∀ t ∈ D.carrier, ∀ y : M, ∀ s ∈ D.carrier, s < t →
        (y ∈ connectedComponent x → 0 < K x t y s) ∧
          (y ∉ connectedComponent x → K x t y s = 0)

end DifferentialGeometry.RicciFlow

end
