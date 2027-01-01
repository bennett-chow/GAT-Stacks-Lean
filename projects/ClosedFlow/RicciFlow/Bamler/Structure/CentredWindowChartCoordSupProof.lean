/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowLocalLimitChildren
import RicciFlow.Bamler.Structure.CentredWindowHEControl

/-! # The window-`a` coordinate sup bound, over the window-`a` `P*`-radius child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(lines 6454–6488) and line 7129 (`Lem_conv_P_star`); the `P*` neighbourhoods of
`subsec_parabo_nbhd` (line 1769).

`centredWindowChartCoordSup_of_pstarRadius` proves the frozen
`CentredWindowChartCoordSupStatement` (`CentredPastWindowLocalLimitChildren.lean`) over:

* (α) `CentredWindowChartPStarRadiusStatement` (**open**): for a compact `S ⊆ ℛ*` of the window
  `(a, 0)` there is one `Λ` with `(Dg.map i x, Tᵢ + t(x)) ∈ P*(pᵢ, zᵢ; Λ, 1/2 - a, 1/2)` (supplied
  kernel of `X_{φ i}`, base time `zᵢ - 1/2 + a`), eventually and for all `x ∈ S`;
* (β) `ClosedUnitRicciSource.abs_centredCoord_le_winHE` (**proved**,
  `CentredWindowHEControl.lean`): the HE control on `P*(p, T; Λ, W, 1/2)`.

The assembly is that of the window-`-1` case `centredChartFamilyCoordSup_of_pstarRadius`, with
`W = 1/2 - a`.

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`prop161_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, `hBoot`, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay` or `Thm1550Compactness/TimeInvariant/Product`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (α): a uniform `P*`-radius for compacta of `ℛ*` on the window `(a, 0)`.**
Bamler III, `RF-30-arxiv-2.tex` line 7129 ("locally uniformly bounded on `P*`-parabolic
neighborhoods … due to `Lem_conv_P_star`"), with the `P*` neighbourhoods of line 1769. In the
setting of `CentredWindowChartCoordSupStatement`, for a compact `S ⊆ ℛ*` there is one `Λ` with
`(Dg.map i x, Tᵢ + t(x)) ∈ P*(pᵢ, zᵢ; Λ, 1/2 - a, 1/2)` (supplied kernel of `X_{φ i}`, base
time `zᵢ - 1/2 + a`) for all `x ∈ S`, eventually. Here `Tᵢ = zᵢ + 1/2` and `t(x) ∈ (a, 0)`,
so the row time lies in `(zᵢ + 1/2 + a, zᵢ + 1/2)`.

*Route.* As the proved window-`-1` case `centredChartFamilyPStarRadius` (the case `a = -1`
differs from it only in the base time `zᵢ - 3/2` instead of `zᵢ - 1/2`). Time clauses:
`t(x) ∈ (a, 0)` (`limitRowStar`), and the base time `zᵢ - 1/2 + a ≥ zᵢ - δᵢ⁻¹ ≥ kernelStartᵢ`
once `δᵢ⁻¹ ≥ 1/2 - a`, i.e. eventually. Distance clause: the triangle inequality at the base time
between the pole shift `d_{W₁}(ν_{pᵢ, zᵢ}, ν_{pᵢ, zᵢ + 1/2}) ≤ C₀` (contract from `zᵢ - 1/2` back to
`zᵢ - 1/2 + a`, then `centredPoleHalfShift_wasserstein_le`) and the row bound
`d_{W₁}(ν_{pᵢ, Tᵢ}, ν_{Dg.map i x, Tᵢ + t(x)}) ≤ Λ₁ + 1`, obtained from the limit-side bound of
`centredLimitPoleKernelBound` (with `-1` replaced by `a`) through Theorem 9.31(c)
(`Dg.point_tendsto`) and the generic `limitToRowKernelWasserstein_le`, uniformly on `S` by
`limitRowMapLocalDistance` (generic in `a`) and `IsCompact.induction_on`. Size: as the window
`-1` chain (α1, α2a, α2b, about 1100 lines), beyond 400; next split as there.

*Refute note.* Not vacuous (flat static rows, identity maps). Junk: before `S ⊆ Dg.domain i`
the point `Dg.map i x` is arbitrary, but only an eventual statement is made. Whole sequence,
through `Dg.point_tendsto`. `Λ` depends on `S`, `a` and the data, not on `i` or `x`. The base
time is in the kernel slab only eventually, which the eventual conclusion allows. Caveat for the
split: `limitRowMapLocalDistance` asks `shiftStart < a` for every row of the tail, and here
`shiftStart_{φ (k + M)} = -(1/2 + δ⁻¹) ≤ -100.5`; for `a < -100.5` finitely many rows may fail
it, so that step must be redone with an eventual hypothesis or a tail shift. -/
def CentredWindowChartPStarRadiusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    Setting (limitRowWindow (h.limitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M a hI hIn hcompat id)
      (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat →
    ∃ Λ : ℝ≥0, ∀ᶠ i in atTop, ∀ x ∈ S,
      ((Dg.map i x : (X (φ i)).data.M), (h.limitRow Y hent (φ i)).T + (x.time : ℝ)) ∈
        kernelParabolicNeighborhood (X (φ i)).isKernel (p (φ i), (z (φ i)).time) Λ
          (Real.toNNReal (1 / 2 - a)) (1 / 2)

/-- **`CentredWindowChartCoordSupStatement` over (α) and the proved (β).** Take `Λ` from (α);
eventually `δ_{φ i} < (2 (4 κ (1 + Λ)² (W + 1) + W + 2))⁻¹`, `W = 1/2 - a` (`StrictMono φ`,
`δ → 0`), and (β) on the row `X (φ i)` gives `Cb = C(A, W) (1 + Λ)`. -/
theorem centredWindowChartCoordSup_of_pstarRadius
    (hrad : CentredWindowChartPStarRadiusStatement.{u} E) :
    CentredWindowChartCoordSupStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a M ha hSet hI hIn hcompat Dg j S
    hSc hSsub
  obtain ⟨Λ, hΛ⟩ := hrad hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a M ha hSet hI hIn
    hcompat Dg S hSc hSsub
  set W : ℝ≥0 := Real.toNNReal (1 / 2 - a) with hW
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
      ((W : ℝ) + 1) + W + 2)) := by
    have : 0 ≤ pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ 4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) *
        ((W : ℝ) + 1) := by positivity
    exact div_pos one_pos (by linarith [W.coe_nonneg])
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := h.tendsto.comp hlim.1.tendsto_atTop
  refine ⟨winHEConstant (Module.finrank ℝ E) A W * (1 + Λ), ?_⟩
  filter_upwards [hΛ, (tendsto_order.1 hδφ).2 _ hc] with i hi hd x hx
  have hinv := (inv_lt_inv₀ hc (h.pos (φ i))).2 hd
  rw [one_div, inv_inv] at hinv
  exact (X (φ i)).abs_centredCoord_le_winHE (h.pos _) (h.le _) hinv.le (h.regular _)
    (h.kernelStart _) (h.time _) (h.smooth _) (h.heat _) (h.entropy _) (h.split _) j (hi x hx)

end RicciFlow.Bamler.Structure
