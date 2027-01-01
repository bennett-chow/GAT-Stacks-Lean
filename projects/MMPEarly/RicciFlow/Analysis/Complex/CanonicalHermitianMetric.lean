/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalRealTangentJ
import RicciFlow.Analysis.Complex.PositiveReal11Metric
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Fundamental forms of smooth Hermitian metrics

Construct the smooth alternating form on the original real tangent bundle.
Compatibility with the same complex structure identifies its ordered evaluation
with `g(Jv,w)`, and the positive-form metric constructor recovers the original metric.
-/

set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."

noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance dualNorm : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance dualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance bilinNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance bilinSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private def antisymmetrizeTwo :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E [⋀^Fin 1]→L[ℝ] ℝ)
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem antisymmetrizeTwo_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    antisymmetrizeTwo B ![v, w] = (B v w - B w v) / 2 := by
  simp [antisymmetrizeTwo, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, ContinuousAlternatingMap.ofSubsingletonLIE,
    ContinuousAlternatingMap.ofSubsingleton, Fin.removeNth]
  ring

private def firstTwist (g : SmoothRiemannianMetric I M)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g.inner x).comp (J x)

private theorem contMDiff_firstTwist (g : SmoothRiemannianMetric I M)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (firstTwist g J x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have hg := (contMDiffAt_section x₀).mp (g.contMDiff x₀)
  have hJ := (contMDiffAt_section x₀).mp (J.contMDiff_toFun x₀)
  have h := hg.clm_comp hJ
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  ext v w
  rw [BilinearForm.trivializationAt_apply x₀ hx]
  change g.inner x (J x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v))
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) =
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
      ⟨x, g.inner x⟩).2
        (((trivializationAt (E →L[ℝ] E)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y) x₀) ⟨x, J x⟩).2 v) w
  rw [BilinearForm.trivializationAt_apply x₀ hx,
    hom_trivializationAt_apply (RingHom.id ℝ)]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt _ hx]

private theorem contMDiff_fundamentalForm (g : SmoothRiemannianMetric I M)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin 2) E
          (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x
        (antisymmetrizeTwo (firstTwist g J x))) := by
  intro x₀
  erw [contMDiffAt_section]
  have hB := (contMDiffAt_section x₀).mp (contMDiff_firstTwist g J x₀)
  have h := (antisymmetrizeTwo (E := E)).contMDiffAt.comp x₀ hB
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  ext vs
  have heq : vs = ![vs 0, vs 1] := by ext i; fin_cases i <;> rfl
  erw [heq, continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hcomp : (⇑((trivializationAt E (TangentSpace I) x₀).symmL ℝ x) ∘
      ![vs 0, vs 1]) =
      ![(trivializationAt E (TangentSpace I) x₀).symmL ℝ x (vs 0),
        (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (vs 1)] := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp]
  dsimp only [Function.comp_apply]
  erw [antisymmetrizeTwo_apply, antisymmetrizeTwo_apply,
    BilinearForm.trivializationAt_apply x₀ hx, BilinearForm.trivializationAt_apply x₀ hx]
  rfl

/-- The smooth alternating part of `g(Jv,w)`. For a compatible complex structure
this is the fundamental form, with no choice of local frames. -/
def SmoothRiemannianMetric.fundamentalForm (g : SmoothRiemannianMetric I M)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) : DifferentialForm I M 2 :=
  ⟨fun x => antisymmetrizeTwo (firstTwist g J x), contMDiff_fundamentalForm g J⟩

variable (g : SmoothRiemannianMetric I M)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v)
    (hg : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x (J x v) (J x w) = g.inner x v w)

include hJ hg

/-- Compatibility makes the alternating part exactly the original ordered form. -/
theorem SmoothRiemannianMetric.fundamentalForm_apply
    (x : M) (v w : TangentSpace I x) :
    g.fundamentalForm J x ![v, w] = g.inner x (J x v) w := by
  change antisymmetrizeTwo (firstTwist g J x) ![v, w] = _
  erw [antisymmetrizeTwo_apply]
  change (g.inner x (J x v) w - g.inner x (J x w) v) / 2 = _
  have h := hg x w (J x v)
  simp only [hJ, map_neg] at h
  rw [g.symm x w (J x v)] at h
  linarith

/-- The fundamental form is invariant under the original complex structure. -/
theorem SmoothRiemannianMetric.fundamentalForm_invariant
    (x : M) (v w : TangentSpace I x) :
    g.fundamentalForm J x ![J x v, J x w] = g.fundamentalForm J x ![v, w] := by
  rw [g.fundamentalForm_apply J hJ hg, g.fundamentalForm_apply J hJ hg]
  exact hg x (J x v) w

/-- Strict positivity is inherited from the original metric. -/
theorem SmoothRiemannianMetric.fundamentalForm_positive
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < g.fundamentalForm J x ![v, J x v] := by
  rw [g.fundamentalForm_apply J hJ hg, hg]
  exact g.pos x v hv

/-- Ordered evaluation characterizes the fundamental form as a whole section. -/
theorem SmoothRiemannianMetric.fundamentalForm_unique
    (omega : DifferentialForm I M 2)
    (homega : ∀ (x : M) (v w : TangentSpace I x),
      omega x ![v, w] = g.inner x (J x v) w) :
    omega = g.fundamentalForm J := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro vs
  have heq : vs = ![vs 0, vs 1] := by ext i; fin_cases i <;> rfl
  rw [heq, homega, g.fundamentalForm_apply J hJ hg]

variable [FiniteDimensional ℝ E]

/-- The reverse positive-form constructor recovers the same metric for every
proof of the form's positivity and invariance. -/
theorem SmoothRiemannianMetric.metricOf_fundamentalForm
    (hinv : ∀ (x : M) (v w : TangentSpace I x),
      g.fundamentalForm J x ![J x v, J x w] = g.fundamentalForm J x ![v, w])
    (hpos : ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < g.fundamentalForm J x ![v, J x v]) :
    metricOfPositiveReal11Form J (g.fundamentalForm J) hJ hinv hpos = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [metricOfPositiveReal11Form_inner, g.fundamentalForm_apply J hJ hg, hg]

/-- The full positive, invariant fundamental form exists uniquely and recovers
its original metric; no geometric hypothesis supplies the form. -/
theorem SmoothRiemannianMetric.existsUnique_fundamentalForm :
    ∃! omega : DifferentialForm I M 2,
      (∀ (x : M) (v w : TangentSpace I x), omega x ![v, w] = g.inner x (J x v) w) ∧
      (∀ (x : M) (v w : TangentSpace I x),
        omega x ![J x v, J x w] = omega x ![v, w]) ∧
      (∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < omega x ![v, J x v]) ∧
      (∀ (hinv : ∀ (x : M) (v w : TangentSpace I x),
          omega x ![J x v, J x w] = omega x ![v, w])
        (hpos : ∀ (x : M) (v : TangentSpace I x),
          v ≠ 0 → 0 < omega x ![v, J x v]),
        metricOfPositiveReal11Form J omega hJ hinv hpos = g) := by
  refine ⟨g.fundamentalForm J, ⟨g.fundamentalForm_apply J hJ hg,
    g.fundamentalForm_invariant J hJ hg, g.fundamentalForm_positive J hJ hg,
    g.metricOf_fundamentalForm J hJ hg⟩, ?_⟩
  intro omega homega
  exact g.fundamentalForm_unique J hJ hg omega homega.1

end DifferentialGeometry

namespace ComplexManifold

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private local instance realNormedSpace : NormedSpace ℝ E :=
  NormedSpace.restrictScalars ℝ ℂ E
private local instance realSmooth : IsManifold 𝓘(ℝ, E) ∞ M := realIsManifold

/-- The fundamental form on the original complex manifold, using its canonical
real tangent complex structure and the actual supplied smooth metric. -/
def canonicalFundamentalForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    DifferentialForm 𝓘(ℝ, E) M 2 :=
  g.fundamentalForm canonicalRealTangentJ

/-- For a Hermitian metric the canonical form has the exact ordered evaluation. -/
theorem canonicalFundamentalForm_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      g.inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) = g.inner x v w)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    canonicalFundamentalForm g x ![v, w] = g.inner x (canonicalRealTangentJ x v) w :=
  g.fundamentalForm_apply canonicalRealTangentJ canonicalRealTangentJ_sq hg x v w

/-- The canonical evaluation law determines the whole smooth form. -/
theorem canonicalFundamentalForm_unique (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      g.inner x (canonicalRealTangentJ x v) (canonicalRealTangentJ x w) = g.inner x v w)
    (omega : DifferentialForm 𝓘(ℝ, E) M 2)
    (homega : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      omega x ![v, w] = g.inner x (canonicalRealTangentJ x v) w) :
    omega = canonicalFundamentalForm g :=
  g.fundamentalForm_unique canonicalRealTangentJ canonicalRealTangentJ_sq hg omega homega

end ComplexManifold
