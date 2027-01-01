/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusBackwardChartProof
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed
import RicciFlow.Bamler.Structure.Thm1569SurvivorMeasureTransportSplit
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-! # Theorem 15.69, child (r1a): the backward chart realization (J657)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm` (a), (g),
TeX l.4741–4760; proof of (g) l.4830–4844 via Bamler II Theorem 9.24).

`Thm1569SlabBackwardChartRealizationStatement'` (`Thm1569SlabRadiusBackwardChartProof.lean`) is
proved here (`thm1569SlabBackwardChartRealization'`):

1. At the radius `r' = 7r/8 < r ≤ r̃(z)`, the proved `thm1560SlabRadiusFiniteUnscathed`
   (Bamler II Theorem 9.24 through `lem1516g_finite` and `lem1516gRowGeometry`, transported to
   `ℛ`) gives an unscathed `P°(z; r', -r'², T)`, `T > 0`. Only two of its clauses are read: the
   compactness of the slice balls `B(z, a)`, `a < r'`, and survival at the times
   `(𝔱(z) - r'², 𝔱(z)]`. No forward survival, no death clause, no `T*`.
2. These give the (closed-window, backward) unscathed `P(z; 3r/4, -5r²/8, 0)`
   (`isUnscathed_backward_of_isOpenUnscathed`).
3. The proved `unscathedChartRealizationK` realizes a regular chart `c` over it: `c(p, 𝔱(z)) = z`,
   `c.times` a neighbourhood of `𝔱(z)` in `I = (-∞, 0]` containing `(𝔱(z) - 5r²/8, 𝔱(z)) ∩ I`,
   and chart balls of radius `< 3r/4` with compact closure; so
   `(𝔱(z) - r²/2, 𝔱(z)] ⊆ int c.times` (`𝔱(z) < 0`) and `B_{g_{𝔱(z)}}(p, r/2)` has compact
   closure.
4. `c.dim = n` by the proved `thm1569_regularChart_dim_eq` (`limitRowStarDim`).

No forward survival clause of `Lem_tdrrm` (g), `T*`, `Thm1560SlabRadiusUnscathedStatement`,
`Thm1569Statement`, `Thm1569TensorStatement`, box 2.18 hypothesis, `NashTransferCore`,
`NashRowStarCover`, `NashRowOriginalRadius*` or `hessTensorAt` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The backward closed-window unscathed neighbourhood inside an open one**: if
`P°(x; D, -T⁻', T⁺')` is unscathed with `T⁺' > 0`, then `P(x; A, -T⁻, 0)` is unscathed for
`A < D` and `T⁻ < T⁻'`. Only the compactness clause at radius `A` and the survival of `B(x, A)`
at the times `[𝔱(x) - T⁻, 𝔱(x)]` are read. -/
theorem isUnscathed_backward_of_isOpenUnscathed {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) {x : 𝓜} {D Tm' Tp' A Tm : ℝ}
    (h : 𝓢.IsOpenUnscathed x D Tm' Tp') (hA : A < D) (hTm : Tm < Tm') (hTp : 0 < Tp') :
    𝓢.IsUnscathed x A Tm 0 := by
  refine ⟨h.1 A hA, fun y hy s hs => ?_⟩
  have hyD : y ∈ 𝓢.sliceBall x D :=
    ⟨hy.1, hy.2.trans_le (ENNReal.ofReal_le_ofReal hA.le)⟩
  exact h.2 y hyD ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2⟩

/-- **(r1a) proved**: the backward unscathed chart (Bamler III, `Lem_tdrrm` (a) and the backward
half of (g), TeX l.4743–4755). See the module docstring. -/
theorem thm1569SlabBackwardChartRealization' {n Δ : ℕ} :
    Thm1569SlabBackwardChartRealizationStatement'.{u} E n Δ := by
  intro _ hn _ _ Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr z hz hz0 hzr
  set t : ℝ := (z.time : ℝ) with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- Step 1: Theorem 9.24 at `r' = 7r/8 < r ≤ r̃(z)`
  set x : R.flow.regularPart := ⟨z, hz⟩ with hx_def
  have hr' : 0 < 7 * r / 8 := by positivity
  have hr'L : ENNReal.ofReal (7 * r / 8) < Rad x.val :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)).trans_le hzr
  obtain ⟨T, hT0, -, hU, -⟩ := thm1560SlabRadiusFiniteUnscathed (E := E) Y Z hlim φ R C hZ hI
    hIn hcompat ψ Rad hRad x hz0 (7 * r / 8) hr' hr'L
  -- Step 2: the backward unscathed `P(z; 3r/4, -5r²/8, 0)`
  have hU' : (R.flow.regularPartSpacetime hI hIn hcompat).IsUnscathed x (3 * r / 4)
      (5 * r ^ 2 / 8) 0 :=
    isUnscathed_backward_of_isOpenUnscathed _ hU (by linarith) (by nlinarith) hT0
  -- Step 3: the chart over it
  obtain ⟨c, p, hc⟩ := MetricFlow.unscathedChartRealizationK R.flow hI hIn hcompat x
    (3 * r / 4) (5 * r ^ 2 / 8) 0 (by positivity) hU'
  have hxt : ((x : R.flow.SpaceTime).time : ℝ) = t := rfl
  have hRt : R.times = Iic 0 := hZ.2.1
  -- Step 4: the dimension
  have hdim : c.dim = n := by
    rw [← hn]
    refine thm1569_regularChart_dim_eq hlim hZ hWS c (p, ⟨_, hc.time_mem⟩) ?_ ?_
    · rw [hc.apply_eq]; exact hz
    · rw [hc.apply_eq]; exact hz0
  refine ⟨c, p, hdim, ?_, fun h => hc.apply_eq, hc.isCompact_closure _ (by linarith)⟩
  -- the times `(t - r²/2, t]` are interior chart times
  intro s hs
  rcases eq_or_lt_of_le hs.2 with hst | hst
  · rw [hst, mem_interior_iff_mem_nhds]
    have hnhds : R.times ∈ 𝓝 t := by rw [hRt]; exact Iic_mem_nhds hz0
    have h1 := hc.nhdsWithin_time
    rwa [hxt, nhdsWithin_eq_nhds.2 hnhds] at h1
  · have hsub : Ioo (t - 5 * r ^ 2 / 8) t ⊆ c.times := fun u hu =>
      hc.window ⟨⟨hu.1, by rw [hxt]; linarith [hu.2]⟩, by rw [hRt]; exact (hu.2.trans hz0).le⟩
    exact interior_mono hsub (by rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith [hs.1], hst⟩)

end RicciFlow.Bamler.Structure
