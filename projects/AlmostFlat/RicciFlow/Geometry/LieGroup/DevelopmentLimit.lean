/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoordinateDifferential
import RicciFlow.Topology.UniformSpace.LocallyUniformComposition
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Actual C¹ limits of logarithmic differentials

Convergence of coordinate values and of the actual logarithmic differentials
produces the derivative of the limit. The limit differential is not an input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Manifold Set
open scoped Topology Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} {l : Filter ι} [NeBot l]

/-- Locally uniform convergence of coordinate values and of the actual
logarithmic differentials yields the actual derivative of the coordinate limit. -/
theorem hasFDerivAt_coordinates_limit
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) {f : ι → P → G} {u : P → Q}
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U)
    (hf : ∀ n, MDifferentiableOn 𝓘(ℝ, P) I (f n) U)
    (hu : TendstoLocallyUniformlyOn (fun n x => c.symm (f n x)) u l U)
    (hA : TendstoLocallyUniformlyOn
      (fun n x => (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) (f n) x)) omega l U)
    (homega : ContinuousOn omega U) {x : P} (hx : x ∈ U) :
    HasFDerivAt u ((coordinateInvariantFrame c (u x)).comp (omega x)) x := by
  have hd (n : ι) (y : P) (hy : y ∈ U) :=
    hasFDerivAt_coordinates c ((hf n y hy).mdifferentiableAt (hU.mem_nhds hy))
  have huc : ContinuousOn u U := hu.continuousOn (Eventually.frequently
    (Eventually.of_forall fun n y hy => (hd n y hy).continuousAt.continuousWithinAt))
  have hpair := hu.prodMk hA
  have hcont : Continuous (fun p : Q × (P →L[ℝ] E) =>
      (coordinateInvariantFrame c p.1).comp p.2) :=
    ((contDiff_coordinateInvariantFrame c).continuous.comp continuous_fst).clm_comp continuous_snd
  have hder := hpair.continuous_comp (huc.prodMk homega) hcont
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn hU hder hd (fun y hy => hu.tendsto_at hy) hx

/-- The coordinate limit is genuinely C¹ when the limiting logarithmic
coefficient is continuous. -/
theorem contDiffOn_coordinates_limit
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) {f : ι → P → G} {u : P → Q}
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U)
    (hf : ∀ n, MDifferentiableOn 𝓘(ℝ, P) I (f n) U)
    (hu : TendstoLocallyUniformlyOn (fun n x => c.symm (f n x)) u l U)
    (hA : TendstoLocallyUniformlyOn
      (fun n x => (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) (f n) x)) omega l U)
    (homega : ContinuousOn omega U) : ContDiffOn ℝ 1 u U := by
  have hd (x : P) (hx : x ∈ U) := hasFDerivAt_coordinates_limit c hU hf hu hA homega hx
  have huc : ContinuousOn u U := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
  refine ⟨by simp, (fun x => (coordinateInvariantFrame c (u x)).comp (omega x)), ?_,
    fun x hx => (hd x hx).hasFDerivWithinAt⟩
  exact contDiffOn_zero.mpr
    (((contDiff_coordinateInvariantFrame c).continuous.comp_continuousOn huc).clm_comp homega)

/-- The actual group-valued limit has exactly the limiting logarithmic
differential, and is C¹ on the original open domain. -/
theorem development_of_coordinate_limit
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) {f : ι → P → G} {u : P → Q}
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U)
    (hf : ∀ n, MDifferentiableOn 𝓘(ℝ, P) I (f n) U)
    (hu : TendstoLocallyUniformlyOn (fun n x => c.symm (f n x)) u l U)
    (hA : TendstoLocallyUniformlyOn
      (fun n x => (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) (f n) x)) omega l U)
    (homega : ContinuousOn omega U) :
    ContMDiffOn 𝓘(ℝ, P) I 1 (fun x => c (u x)) U ∧
      ∀ x ∈ U, (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) (fun y => c (u y)) x) = omega x := by
  refine ⟨(c.contMDiff.of_le (by simp)).comp_contMDiffOn
    (contDiffOn_coordinates_limit c hU hf hu hA homega).contMDiffOn, ?_⟩
  intro x hx
  have hd := hasFDerivAt_coordinates_limit c hU hf hu hA homega hx
  have hc := (c.contMDiff.mdifferentiableAt (by simp) (x := u x)).hasMFDerivAt.comp x
    hd.hasMFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  apply (leftTranslateTangentEquiv (I := I) (c (u x))).injective
  change mulInvariantVectorField (I := I)
    (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) (fun y => c (u y)) x v)
    (c (u x)) = _
  rw [leftTranslate_leftTrivializedDifferential]
  change mfderiv 𝓘(ℝ, P) I (c ∘ u) x (show TangentSpace 𝓘(ℝ, P) x from v) = _
  rw [hc.mfderiv]
  exact mfderiv_coordinateInvariantFrame c (u x) (omega x v)

end LieGroup
