module

public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional

/-!
# Pointed Nash entropy and Bamler's `N` and `W` functionals

This file formalizes Bamler's Nash entropy functional `N[g, f, τ]` and Perelman `W`-functional
`W[g, f, τ]` for a probability density `dν = (4πτ)^{-n/2} e^{-f} dg` on a Riemannian manifold
`(M, g)`, proves the identification of `W[g, f, τ]` with DG's
`DifferentialGeometry.RicciFlow.Entropy.wFunctional`, and defines the pointed Nash entropy
`N_{x_0, t_0}(τ)` (with `N_{x_0, t_0}(0) := 0`) and `N*_s(x_0, t_0) := N_{x_0, t_0}(t_0 - s)`
along a Ricci flow with heat kernel `K`.

## Sources
* R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
  arXiv:2008.07093v3 (`HK08-arxiv-3.tex`), §5.1 "Statement of the results", lines 966–985.
* Manuscript (`paper/generic-type-i.tex`), Section 5, line 1062.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- Measure-level Nash entropy functional `∫_M f dν - n / 2` where
`dν = (4πτ)^{-n/2} e^{-f} dμ = perelmanWeightedMeasure μ n τ f`, paralleling DG's
`DifferentialGeometry.RicciFlow.Entropy.wFunctional`.
Formalizes `N[g, f, τ] = ∫_M f dν - n/2` from Bamler, arXiv:2008.07093v3, §5.1, line 972. -/
def nashFunctional
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (n : Nat) (tau : Real) (potential : Ω → Real) : Real :=
  (∫ x, potential x ∂perelmanWeightedMeasure mu n tau potential) - (n : Real) / 2

/-- Bamler's Nash entropy functional `N[g, f, τ] = ∫_M f dν - n / 2` on a Riemannian manifold
`(M, g)` with `dν = (4πτ)^{-n/2} e^{-f} dg` and `n = dim M`.
Formalizes `N[g, f, τ]` from Bamler, arXiv:2008.07093v3, §5.1, lines 971–972, and
Manuscript (`paper/generic-type-i.tex`), Section 5, line 1062. -/
def bamlerNashFunctional
    (g : SmoothRiemannianMetric I M) (f : M → Real) (tau : Real) : Real :=
  nashFunctional
    (riemannianVolumeMeasure (I := I) (M := M) g)
    (Module.finrank Real E) tau f

/-- Explicit integral formula for `bamlerNashFunctional`:
`N[g, f, τ] = ∫_M f dν - n / 2` with `dν = (4πτ)^{-n/2} e^{-f} dg`. -/
theorem bamlerNashFunctional_eq_integral
    (g : SmoothRiemannianMetric I M) (f : M → Real) (tau : Real) :
    bamlerNashFunctional (I := I) g f tau =
      (∫ x, f x
        ∂perelmanWeightedMeasure (riemannianVolumeMeasure (I := I) (M := M) g)
          (Module.finrank Real E) tau f) -
      (Module.finrank Real E : Real) / 2 :=
  rfl

/-- Bamler's Perelman `W`-functional
`W[g, f, τ] = ∫_M (τ (|∇f|² + R) + f - n) dν` on a Riemannian manifold `(M, g)` with
`dν = (4πτ)^{-n/2} e^{-f} dg`, defined by reusing DG's
`DifferentialGeometry.RicciFlow.Entropy.wFunctional`.
Formalizes `W[g, f, τ]` from Bamler, arXiv:2008.07093v3, §5.1, lines 971–973. -/
def bamlerWFunctional
    (g : SmoothRiemannianMetric I M) (f : M → Real) (tau : Real) : Real :=
  wFunctional
    (riemannianVolumeMeasure (I := I) (M := M) g)
    (Module.finrank Real E) tau
    (metricScalarAt (I := I) (M := M) g)
    (fun x => g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x))
    f

/-- Identification of `bamlerWFunctional` with DG's `wFunctional`. -/
theorem bamlerWFunctional_eq_wFunctional
    (g : SmoothRiemannianMetric I M) (f : M → Real) (tau : Real) :
    bamlerWFunctional (I := I) g f tau =
      wFunctional
        (riemannianVolumeMeasure (I := I) (M := M) g)
        (Module.finrank Real E) tau
        (metricScalarAt (I := I) (M := M) g)
        (fun x => g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x))
        f :=
  rfl

/-- Identification lemma showing that `bamlerWFunctional` (defined via DG's `wFunctional`, whose
bracket is `τ (R + |∇f|²) + f - n`) equals Bamler's literal display
`∫_M (τ (|∇f|² + R) + f - n) dν` (Bamler, arXiv:2008.07093v3, §5.1, line 973). -/
theorem bamlerWFunctional_eq_bamler_integral
    (g : SmoothRiemannianMetric I M) (f : M → Real) (tau : Real) :
    bamlerWFunctional (I := I) g f tau =
      ∫ x, (tau * (g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) +
          metricScalarAt (I := I) (M := M) g x) + f x - (Module.finrank Real E : Real))
        ∂perelmanWeightedMeasure (riemannianVolumeMeasure (I := I) (M := M) g)
          (Module.finrank Real E) tau f := by
  unfold bamlerWFunctional wFunctional wEntropyBracket
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- The pointed Nash entropy `N_{x_0, t_0}(τ)` at `(x_0, t_0) ∈ M × I` and scale `τ`:
for `τ > 0`, `N_{x_0, t_0}(τ) := N[g_{t_0 - τ}, f_{t_0 - τ}, τ]` where `f` is the conjugate heat
kernel potential `dν_{x_0, t_0; t_0 - τ} = (4πτ)^{-n/2} e^{-f} dg_{t_0 - τ}`; and for `τ = 0`
(or `τ ≤ 0`), `N_{x_0, t_0}(0) := 0`.
Formalizes the Definition in Bamler, arXiv:2008.07093v3, §5.1, lines 977–980. -/
def pointedNashEntropy
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x₀ : M) (t₀ tau : Real) : Real :=
  if 0 < tau then
    bamlerNashFunctional (I := I) (S.base.metric (t₀ - tau))
      (fun y => conjHeatKernelPotential E K x₀ t₀ y (t₀ - tau)) tau
  else
    0

/-- At `τ = 0`, the pointed Nash entropy is `N_{x_0, t_0}(0) = 0`.
Formalizes `N_{x_0, t_0}(0) := 0` from Bamler, arXiv:2008.07093v3, §5.1, line 980, and
Proposition 5.2 (5.1), line 990. -/
@[simp] theorem pointedNashEntropy_zero
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x₀ : M) (t₀ : Real) :
    pointedNashEntropy (I := I) S K x₀ t₀ 0 = 0 := by
  simp [pointedNashEntropy]

/-- For `τ > 0`, `N_{x_0, t_0}(τ) = N[g_{t_0 - τ}, f_{t_0 - τ}, τ]`.
Formalizes `N_{x_0, t_0}(τ) := N[g_{t_0 - τ}, f_{t_0 - τ}, τ]` from Bamler,
arXiv:2008.07093v3, §5.1, line 979. -/
theorem pointedNashEntropy_of_pos
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x₀ : M) (t₀ : Real) {tau : Real} (htau : 0 < tau) :
    pointedNashEntropy (I := I) S K x₀ t₀ tau =
      bamlerNashFunctional (I := I) (S.base.metric (t₀ - tau))
        (fun y => conjHeatKernelPotential E K x₀ t₀ y (t₀ - tau)) tau := by
  simp [pointedNashEntropy, htau]

/-- When `τ > 0` and `K(x_0, t_0; ·, t_0 - τ) > 0`, the pointed Nash entropy equals
`∫_M f_{t_0 - τ} dν_{x_0, t_0; t_0 - τ} - n / 2` integrated directly against
`conjHeatKernelMeasure S K x₀ t₀ (t₀ - τ)`.
Formalizes Bamler, arXiv:2008.07093v3, §5.1, lines 972–979, and Manuscript
(`paper/generic-type-i.tex`), Section 5, line 1062. -/
theorem pointedNashEntropy_eq_integral_conjHeatKernelMeasure
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x₀ : M) (t₀ : Real) {tau : Real} (htau : 0 < tau)
    (hpos : ∀ y : M, 0 < K x₀ t₀ y (t₀ - tau)) :
    pointedNashEntropy (I := I) S K x₀ t₀ tau =
      (∫ y, conjHeatKernelPotential E K x₀ t₀ y (t₀ - tau)
        ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - tau)) -
      (Module.finrank Real E : Real) / 2 := by
  rw [pointedNashEntropy_of_pos S K x₀ t₀ htau, bamlerNashFunctional_eq_integral]
  have hlt : t₀ - tau < t₀ := sub_lt_self t₀ htau
  have hmeas :=
    perelmanWeightedMeasure_conjHeatKernelPotential_eq_conjHeatKernelMeasure
      (E := E) (I := I) S K x₀ hlt (by simpa only [sub_sub_cancel] using hpos)
  simp only [sub_sub_cancel] at hmeas
  rw [hmeas]

/-- The time-indexed pointed Nash entropy `N*_s(x_0, t_0) := N_{x_0, t_0}(t_0 - s)` for fixed
earlier time `s < t_0` and free basepoint `(x_0, t_0)`.
Formalizes `N*_s(x_0, t_0) := N_{x_0, t_0}(t_0 - s)` from Bamler, arXiv:2008.07093v3, §5.1,
lines 981–982 and 1020. -/
def pointedNashEntropyStar
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (s : Real) (x₀ : M) (t₀ : Real) : Real :=
  pointedNashEntropy (I := I) S K x₀ t₀ (t₀ - s)

@[simp] theorem pointedNashEntropyStar_self
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (t₀ : Real) (x₀ : M) :
    pointedNashEntropyStar (I := I) S K t₀ x₀ t₀ = 0 := by
  simp [pointedNashEntropyStar]

/-- For `s < t_0`, `N*_s(x_0, t_0) = N[g_s, f_s, t_0 - s]`. -/
theorem pointedNashEntropyStar_of_lt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    {s t₀ : Real} (hst : s < t₀) (x₀ : M) :
    pointedNashEntropyStar (I := I) S K s x₀ t₀ =
      bamlerNashFunctional (I := I) (S.base.metric s)
        (fun y => conjHeatKernelPotential E K x₀ t₀ y s) (t₀ - s) := by
  unfold pointedNashEntropyStar
  rw [pointedNashEntropy_of_pos S K x₀ t₀ (sub_pos.mpr hst), sub_sub_cancel]

/-- The pointed Perelman `W`-entropy `W[g_{t_0 - τ}, f_{t_0 - τ}, τ]` associated to the conjugate
heat kernel based at `(x_0, t_0)` at backward scale `τ > 0`.
Formalizes `W[g_{t_0 - τ}, f_{t_0 - τ}, τ]` appearing in Bamler, arXiv:2008.07093v3, §5.1,
Proposition 5.2 (5.2), line 993. -/
def pointedWEntropy
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real)
    (x₀ : M) (t₀ tau : Real) : Real :=
  bamlerWFunctional (I := I) (S.base.metric (t₀ - tau))
    (fun y => conjHeatKernelPotential E K x₀ t₀ y (t₀ - tau)) tau

end DifferentialGeometry.RicciFlow

end
