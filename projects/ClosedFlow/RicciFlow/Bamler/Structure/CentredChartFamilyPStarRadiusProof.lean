/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupChildren
import RicciFlow.Bamler.Transport.UniformWorldline
import RicciFlow.Bamler.Regularity.CurvatureRadiusNorm
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.MeasureTheory.WassersteinOne.Primal

/-! # Child (α), the uniform `P*`-radius, over a limit-side and a convergence child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`), the `P*`
neighbourhoods of `subsec_parabo_nbhd` (line 1769); Bamler I, arXiv:2008.07093, Proposition 9.5
(the uniform worldline bound); Bamler II, arXiv:2008.09298v2, Theorem 9.31(c).

`centredChartFamilyPStarRadius_of_children` proves the frozen
`CentredChartFamilyPStarRadiusStatement` (`CentredChartFamilyCoordSupChildren.lean`) over:

* (α1) `CentredLimitPoleKernelBoundStatement` (**open**, limit side): a time `r ∈ (-1, t(S))` and
  a bound `Λ₁` on `d_{W₁}^{r}(ν_{o; r}, ν_{x; r})`, `x ∈ S`, `o` the point of the time-`0` slice;
* (α2) `CentredRowPoleKernelBoundStatement` (**open**, convergence): that bound passes to the
  rows, `d_{W₁}^{zᵢ - 1/2}(ν_{pᵢ, zᵢ + 1/2}, ν_{Dg.map i x, Tᵢ + t(x)}) ≤ Λ₁ + 1` eventually,
  uniformly on `S`;
* (α3) `centredPoleHalfShift_wasserstein_le` (**proved here**, row level):
  `d_{W₁}^{T - 1/2}(ν_{p, T}, ν_{p, T + 1/2}) ≤ C` once `r_Rm(p, T) ≥ 1` (two-sided).

The assembly is the triangle inequality at the base time `zᵢ - 1/2` and the time clauses of
`P*(pᵢ, zᵢ; Λ, -1/2, 1/2)` from `t(x) ∈ (-1, 0)` (`limitRowStar`) and the row fields
`CentredPastRows.{kernelStart, start_add, time}`.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, 15.80 Gen file, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section

universe u uE

section PoleShift

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Child (α3), proved: the pole kernel moves boundedly over half a unit of time.**
Bamler I, Proposition 9.5 (`kernel_worldline_moment_le_uniform`) and the backward `W₁`
contraction of conjugate kernels. On one closed Ricci flow, regular on `[T - δ⁻¹, T + 100]`
with the supplied kernel slab starting before `T - δ⁻¹`, if the two-sided `r_Rm(p, T) ≥ 1`, then
`d_{W₁}^{T - 1/2}(ν_{p, T}, ν_{p, T + 1/2}) ≤ C`, `C` universal (`dim = 4`).

*Route.* Contraction from `T - 1/2` to `T` gives `≤ d_{W₁}^{T}(δ_p, ν_{p, T + 1/2; T})`; the
two-sided radius bounds `|Ric| ≤ 256/9` on `B_T(p, 3/4) × [T, T + 1/2]`, and the uniform
worldline estimate bounds that term. Size: about 90 lines (this proof).

*Refute note.* Not vacuous (static flat rows: both kernels are heat kernels of `ℝ⁴`-quotients,
`W₁ ≲ 1`). Without the two-sided radius it fails (a singularity forming just after `T` can
move the kernel far). `W₁` is finite (compact rows), so `toReal` is no junk. -/
theorem centredPoleHalfShift_wasserstein_le [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) :
    ∃ C₀ : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (T δ : ℝ), 0 < δ →
      δ ≤ 1 / 100 → Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular →
      X.kernelStart ≤ splittingStart T δ 1 → T + 100 ≤ X.time →
      ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
      ∀ (s t : ℝ), s = T - 1 / 2 → t = T + 1 / 2 →
      ∀ (has : X.kernelStart ≤ s) (h₁ : s ≤ T) (h₂ : T ≤ X.time) (h₃ : s ≤ t)
        (h₄ : t ≤ X.time),
      (riemannianWassersteinOne (X.data.S.base.metric s)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₁ h₂ p)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₃ h₄
          p)).toReal ≤ C₀ := by
  refine ⟨Transport.localWorldlineUniformConstant 4 (3 / 4) (256 / 9) (1 / 2) * 1, ?_⟩
  intro X p T δ hδ hδ1 hreg hks htime hcurv s t hs ht has h₁ h₂ h₃ h₄
  subst hs ht
  have hn4 : (Module.finrank ℝ E : ℝ) = 4 := by rw [hdim]; norm_num
  have hδinv : 100 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hab : splittingStart T δ 1 < T + 100 := by rw [hae]; linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (splittingStart T δ 1) (T + 100)
      X.kernel := X.isKernel_restrict hks hab htime hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (splittingStart T δ 1) (T + 100) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have has' : splittingStart T δ 1 ≤ T - 1 / 2 := by rw [hae]; linarith
  have haT : splittingStart T δ 1 ≤ T := by rw [hae]; linarith
  -- the Ricci flow inequality on `(T - 1/2, T)`
  have hSR : ∀ q ∈ Ioo (T - 1 / 2) T, ∀ (x : X.data.M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric q) x ξ ξ ≤
        deriv (fun u => (X.data.S.base.metric u).inner x ξ ξ) q := by
    intro q hq x ξ
    have hqreg : q ∈ X.domain.regular := hreg ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hh := (metricDerivAt X.data.S X.data.isSolution ⟨q, hqreg⟩ x ξ ξ).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  -- contraction from `T - 1/2` to `T`
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg has' (by linarith : T - 1 / 2 ≤ T)
    le_rfl (by linarith : T ≤ T + 100) (by linarith : T ≤ T + 1 / 2)
    (by linarith : T + 1 / 2 ≤ T + 100) hSR p p
  rw [conjugateKernelProbability_self] at hmono
  -- the uniform worldline estimate on `[T, T + 1/2]`, curvature ball at time `T`
  have hRic : ∀ t ∈ Icc T (T + 1 / 2), ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric T) p y < ENNReal.ofReal (3 / 4 * 1) →
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y)) ≤
          256 / 9 / 1 ^ 2 := by
    intro t ht y hy
    have hRm := RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound
      X.data.S one_pos hcurv (show (3 / 4 : ℝ) ∈ Ioo 0 1 by norm_num)
      (hcar ⟨haT.trans ht.1, by linarith [ht.2]⟩) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (y := y) (by rw [mul_one] at hy; exact hy)
    have hRc := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain t y
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at hRc
    have hfin : ((Module.finrank ℝ E : ℝ)) ^ 2 = 16 := by rw [hn4]; norm_num
    rw [hfin] at hRc
    calc Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y))
        ≤ 16 * Real.sqrt (normSq0S (X.data.S.base.metric t) y 4
          (metricRm04At (X.data.S.base.metric t) y)) := hRc
      _ ≤ 16 * (3 / 4 : ℝ)⁻¹ ^ 2 := by gcongr
      _ = 256 / 9 / 1 ^ 2 := by norm_num
  have hW := Transport.kernel_worldline_moment_le_uniform X.data.S X.data.isSolution
    (a₀ := splittingStart T δ 1) (b₀ := T + 100) (a := T) (b := T + 1 / 2) (t₀ := T) one_pos
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) ≤ 256 / 9)
    (by norm_num : (0 : ℝ) < 1 / 2) hcar hflow hg haT (by linarith)
    ⟨le_rfl, by linarith⟩ (by norm_num) p hRic X.kernel hK (T + 1 / 2)
    ⟨by linarith, le_rfl⟩
  rw [hdim] at hW
  rw [riemannianWassersteinOne_comm] at hW
  exact hmono.trans hW

end RicciFlow.Bamler.Structure

end PoleShift

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (α1), open: a limit-side bound of the kernels of `S` against the pole.**
Bamler II, Definition 3.30 and Lemma 3.36 (`H_n`-concentration, parabolic neighbourhoods), in the
setting of `CentredChartFamilyPStarRadiusStatement`. For a compact `S ⊆ ℛ*` there are a time
`r ∈ (-1, 0]` before every time of `S`, and `Λ₁`, with `d_{W₁}^{r}(ν_{o; r}, ν_{x; r}) ≤ Λ₁` for
every `x ∈ S` and every point `o` of the time-`0` slice.

*Route.* `t` is continuous and `> -1` on the compact `S`, so `r = (min t(S) - 1)/2` works. Each
`d_{W₁}^{r}(ν_{o; r}, ν_{x; r})` is finite (both kernels are `H_n`-concentrated, so have finite
variance, `CompactnessBounds` of `IsLimitRowSlabLimit`). Parabolic balls `P(x; ρ)` with
`t(x) - ρ² ≥ r` are neighbourhoods (`mem_nhds_iff_exists_parabolicBall`); on one,
`d_{W₁}^{r}(ν_{o}, ν_{x'}) ≤ d_{W₁}^{r}(ν_{o}, ν_{x}) + ρ` (monotonicity,
`wassersteinOnePrimal_kernel_mono`); finitely many cover `S`. Size: about 150 lines.

*Refute note.* Not vacuous (a static flat limit). The bound is in `ℝ≥0∞` against a finite
`Λ₁`, so an infinite `W₁` is not hidden by `toReal`. `r` precedes the times of `S`, so both
kernels exist; `R.HasSingletonSlice 0` makes `o` unique. -/
def CentredLimitPoleKernelBoundStatement : Prop :=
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
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat →
    ∃ r : R.times, -1 < (r : ℝ) ∧ (∀ x ∈ S, r < x.time) ∧ ∃ Λ₁ : ℝ≥0,
      ∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
        ∀ (h₁ : r ≤ o.time) (h₂ : r ≤ x.time),
          wassersteinOnePrimal (R.flow.kernelProbability r o.time h₁ o.point)
            (R.flow.kernelProbability r x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞)

variable (E) in
/-- **Child (α2), open: the limit-side bound passes to the rows, uniformly on `S`.**
Bamler II, Definition 6.10 and Theorem 9.31(c) (convergence of points within `C`, of the glued
maps, `Dg.point_tendsto`), in the setting of `CentredChartFamilyPStarRadiusStatement`. If
`r ∈ (-1, t(S))` and `d_{W₁}^{r}(ν_{o; r}, ν_{x; r}) ≤ Λ₁` on `S` (`o` at time `0`), then
eventually, for all `x ∈ S`, the supplied kernels of `X_{φ i}` satisfy
`d_{W₁}^{zᵢ - 1/2}(ν_{pᵢ, zᵢ + 1/2}, ν_{Dg.map i x, Tᵢ + t(x)}) ≤ Λ₁ + 1`.

*Route.* Row contraction from `zᵢ - 1/2 = Tᵢ - 1` up to `Tᵢ + r'`, `r' ∈ (-1, r]`; at a good
`r'` (off the exceptional sets of `PointConvergesWithin`), the row kernels of the pole (which
converges within `C` to `o`: `HasSingletonSlice 0` and the pair measures) and of
`Dg.map i x` (`Dg.point_tendsto`), embedded by `C`, are `W₁`-close to the limit kernels, and
`d_{W₁}^{r'} ≤ d_{W₁}^{r} ≤ Λ₁` on the limit (`limitKernelWasserstein_le_of_pointConvergesWithin`
is the converse direction). The supplied kernel agrees with the slab kernel
(`atRegularPole_kernel_eq`). Uniformity on `S`: locally uniform convergence of the glued maps
(`joint_metric`, `radius_lower`) and a subsequence argument
(`centredLimitPointsConverge_of_forall_subseq`). Size: beyond 400 lines; next split: (α2a)
pointwise, one `x`; (α2b) local uniformity near one `x`; (α2c) the pole within `C`.

*Refute note.* Not vacuous (flat static rows, identity maps). The slack `+ 1` absorbs the
approximation, so no exact `W₁` continuity is claimed. Junk: before `S ⊆ Dg.domain i` the
point `Dg.map i x` is arbitrary, but only an eventual statement is made. If no `o` existed the
hypothesis would be empty and the child false; `R.HasSingletonSlice 0` supplies `o`. -/
def CentredRowPoleKernelBoundStatement : Prop :=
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
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat →
    ∀ (r : R.times) (Λ₁ : ℝ≥0), -1 < (r : ℝ) → (∀ x ∈ S, r < x.time) →
    (∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
      ∀ (h₁ : r ≤ o.time) (h₂ : r ≤ x.time),
        wassersteinOnePrimal (R.flow.kernelProbability r o.time h₁ o.point)
          (R.flow.kernelProbability r x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞)) →
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ (s t : ℝ), s = (z (φ i)).time - 1 / 2 →
      t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ (z (φ i)).time + 1 / 2)
        (h₂ : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time) (h₃ : s ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (p (φ i)))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x))).toReal ≤ (Λ₁ : ℝ) + 1

/-- **`CentredChartFamilyPStarRadiusStatement` (α) over (α1), (α2) and the proved (α3).**
Take `r, Λ₁` from (α1), the eventual row bound from (α2) and `C₀` from (α3); then
`Λ = |C₀| + Λ₁ + 2` by the triangle inequality at the base time `zᵢ - 1/2`. -/
theorem centredChartFamilyPStarRadius_of_children
    (h1 : CentredLimitPoleKernelBoundStatement.{u} E)
    (h2 : CentredRowPoleKernelBoundStatement.{u} E) :
    CentredChartFamilyPStarRadiusStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg S hSc
    hSsub
  obtain ⟨r, hr1, hrS, Λ₁, hΛ₁⟩ := h1 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M
    hSet hI hIn hcompat S hSc hSsub
  have hev := h2 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg S
    hSc hSsub r Λ₁ hr1 hrS hΛ₁
  obtain ⟨C₀, hC₀⟩ := centredPoleHalfShift_wasserstein_le (E := E) hdim
  refine ⟨⟨|C₀| + (Λ₁ : ℝ) + 2, by positivity⟩, ?_⟩
  filter_upwards [hev] with i hi x hx
  obtain ⟨hsw, -⟩ := hSsub hx
  have hT : (h.limitRow Y hent (φ i)).T = (z (φ i)).time + 1 / 2 := rfl
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hks := h.kernelStart (φ i)
  have hsa := h.start_add (φ i)
  have htm := h.time (φ i)
  have hbase : (X (φ i)).kernelStart ≤ (z (φ i)).time - ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [e2]; linarith
  have hxb : (z (φ i)).time ≤ (X (φ i)).time := by linarith
  have hy : (z (φ i)).time - ((1 / 2 : ℝ≥0) : ℝ) ≤ (h.limitRow Y hent (φ i)).T + (x.time : ℝ) := by
    rw [e2, hT]; linarith [hsw.1]
  have hyb : (h.limitRow Y hent (φ i)).T + (x.time : ℝ) ≤ (X (φ i)).time := by
    rw [hT]; linarith [hsw.2]
  have hu : (h.limitRow Y hent (φ i)).T + (x.time : ℝ) ≤
      (z (φ i)).time + ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [e2, hT]; linarith [hsw.2]
  refine ⟨hbase, hxb, hy, hyb, hu, ?_⟩
  have hm1 : (z (φ i)).time - ((1 / 2 : ℝ≥0) : ℝ) ≤ (z (φ i)).time + 1 / 2 := by
    rw [e2]; linarith
  have hm2 : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time := by linarith
  refine (riemannianWassersteinOne_toReal_triangle _ _
    (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
      (X (φ i)).isKernel hbase hm1 hm2 (p (φ i))) _).trans_lt ?_
  refine (add_le_add
    (hC₀ (X (φ i)) (p (φ i)) (z (φ i)).time (δ (φ i)) (h.pos _) (h.le _) (h.regular _) hks htm
      (h.radius _) _ _ (by rw [e2]) rfl hbase _ hxb hm1 hm2)
    (hi x hx _ _ (by rw [e2]) rfl hbase hm1 hm2 hy hyb)).trans_lt ?_
  change C₀ + ((Λ₁ : ℝ) + 1) < |C₀| + (Λ₁ : ℝ) + 2
  linarith [le_abs_self C₀]

end RicciFlow.Bamler.Structure
