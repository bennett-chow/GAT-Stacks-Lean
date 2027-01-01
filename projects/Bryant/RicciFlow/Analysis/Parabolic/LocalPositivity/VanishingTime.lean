/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.BackwardPotential

/-!
# The vanishing time of a nonnegative conjugate heat solution

Lane B5 of Theorem 9.24 (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, `Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`), planned by scout
S-924B (§2, B5; probe l.381). In the proof of Theorem 9.24 (l.6264–6265) the strong maximum
principle gives a time `T*` such that the limit density `v'` is positive before `T*` and vanishes
from `T*` on. This file extracts that time for an arbitrary nonnegative smooth solution of the
conjugate heat equation on `(α, β) × U`, `U` open and preconnected, from
`conjugateHeat_zero_on_of_zero` (zeros propagate forward). That `T*` lies strictly after the time
of `x_∞` is not claimed here: it needs `v'(x') > 0` (lane B6).

## Main results

- `conjugateHeat_exists_vanishingTime`: there is `Ts ∈ [α, β]` with `w > 0` on `(α, Ts) × U` and
  `w = 0` on `[Ts, β) × U`. Label P.
-/

open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Parabolic.BackwardPositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **The vanishing time of a nonnegative conjugate heat solution** (Theorem 9.24, the
strong-maximum-principle step of its proof that defines `T*`, TeX l.6264–6265; scout S-924B's
lane B5, probe statement verbatim). Let `g` be a jointly smooth metric family on `(α, β) × M`,
`U ⊆ M` open and preconnected with the scalar curvature continuous on `(α, β) × U`, and `w ≥ 0`
smooth on `(α, β) × U` solving `∂_σ w = -(Δ_{g(σ)} w - R_{g(σ)} w)` there. Then there is
`Ts ∈ [α, β]` such that `w > 0` on `(α, Ts) × U` and `w = 0` on `[Ts, β) × U`. Here `Ts` is the
infimum of the times of the zeros of `w` in `(α, β) × U` (and `β` if there are none); zeros
propagate forward by `conjugateHeat_zero_on_of_zero`, and `w(Ts, ·) = 0` by continuity in time.
V-9's corrections of Theorem 9.24 (the hypothesis `t(x_∞) < sup I^∞`, the time shifts and the
integrand of part (b)) do not change this step; that the vanishing time lies after `t(x_∞)` is
lane B6. Label P. -/
theorem conjugateHeat_exists_vanishingTime
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {α β : ℝ} (hαβ : α < β)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo α β ×ˢ univ))
    {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hR : ContinuousOn (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (Ioo α β ×ˢ U))
    (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo α β ×ˢ U))
    (hw0 : ∀ σ ∈ Ioo α β, ∀ x ∈ U, 0 ≤ w σ x)
    (hPDE : ∀ σ ∈ Ioo α β, ∀ x ∈ U, HasDerivAt (fun σ' => w σ' x)
      (-(laplacian (LeviCivita (g σ)) (g σ) (w σ) x - metricScalarAt (g σ) x * w σ x)) σ) :
    ∃ Ts ∈ Icc α β, (∀ σ ∈ Ioo α Ts, ∀ x ∈ U, 0 < w σ x) ∧
      ∀ σ ∈ Ioo α β, Ts ≤ σ → ∀ x ∈ U, w σ x = 0 := by
  set Z : Set ℝ := insert β {σ | σ ∈ Ioo α β ∧ ∃ x ∈ U, w σ x = 0} with hZ
  have hZne : Z.Nonempty := ⟨β, mem_insert β _⟩
  have hZα : ∀ z ∈ Z, α ≤ z := by
    rintro z (rfl | ⟨hz, -⟩)
    exacts [hαβ.le, hz.1.le]
  have hZbdd : BddBelow Z := ⟨α, hZα⟩
  set Ts := sInf Z
  have hTsβ : Ts ≤ β := csInf_le hZbdd (mem_insert β _)
  -- strictly after `Ts`, `w` vanishes (zeros propagate forward)
  have hafter : ∀ σ ∈ Ioo α β, Ts < σ → ∀ x ∈ U, w σ x = 0 := by
    intro σ hσ hTsσ x hx
    obtain ⟨z, hzZ, hzσ⟩ := exists_lt_of_csInf_lt hZne hTsσ
    rcases hzZ with rfl | ⟨hz, x₀, hx₀, hzero⟩
    · exact absurd hσ.2 (not_lt.2 hzσ.le)
    · exact conjugateHeat_zero_on_of_zero g hg hU hUc hR w hw hw0 hPDE hz hx₀ hzero σ
        ⟨hzσ.le, hσ.2⟩ x hx
  refine ⟨Ts, ⟨le_csInf hZne hZα, hTsβ⟩, fun σ hσ x hx => ?_, fun σ hσ hTsσ x hx => ?_⟩
  · have hσJ : σ ∈ Ioo α β := ⟨hσ.1, hσ.2.trans_le hTsβ⟩
    refine (hw0 σ hσJ x hx).lt_of_ne fun h => ?_
    exact absurd (csInf_le hZbdd (mem_insert_of_mem β ⟨hσJ, x, hx, h.symm⟩)) (not_le.2 hσ.2)
  · rcases hTsσ.lt_or_eq with h | rfl
    · exact hafter σ hσ h x hx
    -- at `Ts` itself, by continuity in time from the right
    have hc := (hPDE Ts hσ x hx).continuousAt
    have hev : (fun σ' => w σ' x) =ᶠ[𝓝[>] Ts] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hσ.1 hσ.2),
        self_mem_nhdsWithin] with σ' hσ' hgt using hafter σ' hσ' hgt x hx
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hev.symm)

end RicciFlow.Analysis.Parabolic.BackwardPositivity

end
