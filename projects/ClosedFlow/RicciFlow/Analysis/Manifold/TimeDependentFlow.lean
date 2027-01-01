/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Local integral curves of time-dependent vector fields

A time-dependent vector field `V : ℝ → (x : M) → T_x M` that is jointly `C^1` as a map
`ℝ × M → TM` has, through every point `p` at every time `σ`, a local solution of
`β'(s) = V s (β s)`. The proof is by suspension: the autonomous field `(1, V s x)` on `ℝ × M`
is `C^1` (`contMDiff_equivTangentBundleProd_symm`), Mathlib's
`exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless` gives an integral curve `Γ` through
`(σ, p)`, its first component is `s ↦ s` (derivative `1`, value `σ` at `σ`), and `β = Γ.2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

/-- The suspension `(s, x) ↦ (1, V s x)` of a time-dependent vector field, as an autonomous
vector field on `ℝ × M`. -/
def timeDependentSuspension (V : ℝ → (x : M) → TangentSpace I x) :
    (z : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) z :=
  fun z => ((1 : ℝ), V z.1 z.2)

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- The suspension of a jointly `C^1` time-dependent field is a `C^1` vector field on `ℝ × M`. -/
theorem contMDiffAt_timeDependentSuspension {V : ℝ → (x : M) → TangentSpace I x} {z₀ : ℝ × M}
    (hV : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) 1
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) z₀) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent 1
      (fun z : ℝ × M => (⟨z, timeDependentSuspension V z⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) z₀ := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent 1
      (fun z : ℝ × M => (⟨z.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) z₀ := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_fst, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  have h2 := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := M) (n := 1)).contMDiffAt.comp z₀ (h1.prodMk hV)
  exact h2

/-- **Local integral curves of a time-dependent vector field.** If `(s, x) ↦ V s x` is jointly
`C^1` at `(σ, p)` as a map `ℝ × M → TM`, then there are `ε > 0` and `β` with `β σ = p` and
`β'(s) = V s (β s)` for `s ∈ (σ - ε, σ + ε)`. -/
theorem exists_timeDependent_integralCurve {V : ℝ → (x : M) → TangentSpace I x} {σ : ℝ}
    {p : M}
    (hV : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) 1
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) (σ, p)) :
    ∃ ε > 0, ∃ β : ℝ → M, β σ = p ∧ ∀ s ∈ Ioo (σ - ε) (σ + ε),
      HasMFDerivAt 𝓘(ℝ, ℝ) I β s ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (β s))) := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless σ
    (contMDiffAt_timeDependentSuspension hV)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hΓ
  have hΓs : ∀ t ∈ Ioo (σ - ε) (σ + ε), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) Γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (timeDependentSuspension V (Γ t))) := fun t ht =>
    hball t (by rwa [Real.ball_eq_Ioo])
  have hfst : ∀ t ∈ Ioo (σ - ε) (σ + ε), HasDerivAt (fun t => (Γ t).1) 1 t := by
    intro t ht
    have h := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (Γ t)).comp t (hΓs t ht)).hasFDerivAt
    refine h.congr_fderiv ?_
    ext
    simp only [timeDependentSuspension]
    rfl
  have hmem : σ ∈ Ioo (σ - ε) (σ + ε) := ⟨by linarith, by linarith⟩
  have heq : EqOn (fun t => (Γ t).1) id (Ioo (σ - ε) (σ + ε)) :=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun t ht => (hfst t ht).differentiableAt.differentiableWithinAt) differentiableOn_id
      (fun t ht => by simp [(hfst t ht).deriv]) hmem (by simp [hΓ0])
  refine ⟨ε, hε, fun t => (Γ t).2, by simp [hΓ0], fun s hs => ?_⟩
  have h := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (Γ s)).comp s (hΓs s hs)
  have hs1 : (Γ s).1 = s := heq hs
  refine h.congr_mfderiv ?_
  ext
  simp only [timeDependentSuspension, hs1]
  rfl

end RicciFlow.Analysis.Manifold
