/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyPStarRadiusProof

/-! # Child (α2), the row pole-kernel bound, over a pointwise and a local child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Definition 6.10 and Theorem 9.31(c) (`Thm_smooth_convergence`).

`centredRowPoleKernelBound_of_children` proves the frozen `CentredRowPoleKernelBoundStatement`
(`CentredChartFamilyPStarRadiusProof.lean`) over two named children:

* (α2a) `CentredRowPolePointKernelBoundStatement` (**open**): for ONE `x ∈ S`, eventually
  `d_{W₁}^{zᵢ - 1/2}(ν_{pᵢ, zᵢ + 1/2}, ν_{Dg.map i x, Tᵢ + t(x)}) ≤ Λ₁ + 1/2`;
* (α2b) `CentredRowKernelLocalShiftStatement` (**open**): every `x ∈ S` has a neighbourhood `U`
  such that eventually, for all `x' ∈ U ∩ S`,
  `d_{W₁}^{zᵢ - 1/2}(ν_{Dg.map i x, Tᵢ + t(x)}, ν_{Dg.map i x', Tᵢ + t(x')}) ≤ 1/2`.

The assembly (proved here) is the triangle inequality at the base time `zᵢ - 1/2` and the
compactness principle `IsCompact.induction_on` for the eventual, uniform-on-a-set bound.

Existing kernel-layer lemmas checked for reuse: `centredLimitPointsConverge_kernel_le`,
`_chart_unique`, `_chart_capture`, `_of_forall_subseq` (`CentredBaseKernelChartLimitIdentify`),
`limitKernelWasserstein_le_of_pointConvergesWithin` (same file),
`repointedMovingKernelTendsto` (`RepointedKernelDensityPointLimitChildren`) and
`centredBaseKernelTimeEquicontinuity` (`CentredBaseKernelTimeEquicontinuityClosed`). All of
them pass bounds from rows to the limit, or give density/time continuity; none gives the
direction limit to rows in `W₁` needed by (α2a), nor a spatial `W₁` modulus for (α2b), so
neither child is an instance of them. The proof of
`limitKernelWasserstein_le_of_pointConvergesWithin` is the template for (α2a).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (α2a), open: the pole-kernel bound at one point of `S`, on the rows.**
Bamler II, Definition 6.10 and Theorem 9.31(c), in the setting of
`CentredRowPoleKernelBoundStatement`. For ONE `x ∈ S`, eventually
`d_{W₁}^{zᵢ - 1/2}(ν_{pᵢ, zᵢ + 1/2}, ν_{Dg.map i x, Tᵢ + t(x)}) ≤ Λ₁ + 1/2`.

*Route.* (α2c) the pole `(pᵢ, 0)` (slab time) converges within `C` to the time-`0` point `o`
(the pair measures of `IsLimitRowSlabLimit` are the pole kernels, `HasSingletonSlice 0`);
`Dg.point_tendsto` gives `(Dg.map i x, t(x)) → x` within `C`. In the kernel form of
Definition 6.10 (`pointConvergesWithin_iff`) on `[r₀, r]`, `r₀ ∈ (-1, r)`, pick for each `i` a
time `rᵢ` off the exceptional set (its measure tends to `0`); then the embedded row kernels are
`ε`-close to the limit kernels, so the row `W₁` at `rᵢ` is `≤ W₁^{rᵢ}(ν_o, ν_x) + 2ε ≤ Λ₁ + 2ε`
(limit monotonicity `wassersteinOnePrimal_kernel_mono`, `rᵢ ≤ r`). Row contraction
(`wassersteinOne_two_poles_toReal_mono`) from `zᵢ - 1/2 = Tᵢ - 1 ≤ Tᵢ + rᵢ` and the identity of
the supplied and slab kernels (`atRegularPole_kernel_eq`) give the claim. The template is
`limitKernelWasserstein_le_of_pointConvergesWithin`, run in the converse direction. Size:
about 350 lines ((α2c) about 120, the generic converse lemma about 150, the row transfer 80).

*Refute note.* Not vacuous (flat static rows, identity maps: both sides are Euclidean heat
kernel distances, equal on rows and limit). The slack `1/2` absorbs the approximation; `W₁`
on compact rows is finite, so `toReal` hides no `∞`. Only an eventual statement is made, so the
junk value of `Dg.map i x` before `x ∈ Dg.domain i` is irrelevant. `R.HasSingletonSlice 0`
supplies `o`, so the hypothesis on `o` is not empty. -/
def CentredRowPolePointKernelBoundStatement : Prop :=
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
    ∀ x ∈ S, ∀ᶠ i in atTop, ∀ (s t : ℝ), s = (z (φ i)).time - 1 / 2 →
      t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ (z (φ i)).time + 1 / 2)
        (h₂ : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time) (h₃ : s ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (p (φ i)))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x))).toReal ≤ (Λ₁ : ℝ) + 1 / 2

variable (E) in
/-- **Child (α2b), open: the row kernels at nearby points of `S` are uniformly `W₁`-close.**
Bamler II, Theorem 9.31(c) (locally uniform convergence of the glued maps) and Bamler I,
Proposition 3.13 / Proposition 9.5 (variance and worldline bounds), in the setting of
`CentredRowPoleKernelBoundStatement`. Every `x ∈ S` has a neighbourhood `U` such that eventually,
for all `x' ∈ U ∩ S`,
`d_{W₁}^{zᵢ - 1/2}(ν_{Dg.map i x, Tᵢ + t(x)}, ν_{Dg.map i x', Tᵢ + t(x')}) ≤ 1/2`.

*Route.* `x ∈ ℛ*` lies in a regular chart; take `U` a small parabolic chart neighbourhood
`B(x, ρ) × (t(x) - ρ², t(x) + ρ²)` with compact closure in `ℛ*` (`Dg.exhausts`, eventually
`Ū ⊆ Dg.domain i`). Say `t(x') ≥ t(x)` (the other case is symmetric). Contract from
`zᵢ - 1/2` to `Tᵢ + t(x)`: `W₁ ≤ d_{W₁}^{Tᵢ+t(x)}(δ_{Dg.map i x}, ν_{Dg.map i x', Tᵢ+t(x')})`,
which is at most `d_{Tᵢ+t(x)}(Dg.map i x, Dg.map i x'')`, `x''` the chart point of `x'` at
time `t(x)`, plus `d_{Tᵢ+t(x)}`-distance from `Dg.map i x''` to `Dg.map i x'` and the
worldline displacement over `[Tᵢ + t(x), Tᵢ + t(x')]`. The first two are `≤ 2ρ` eventually
(`Dg.joint_metric`: `ψᵢ^* g → g^∞` on the compact `Ū`; `Dg.time_vector`: `ψᵢ^* ∂ₜ → ∂ₜ`, so
the chart time-lines are almost worldlines), and the last is `≤ C ρ` by the uniform
worldline estimate `kernel_worldline_moment_le_uniform` with `|Ric|` bounded on `Ū` (curvature
radius floor). Choose `ρ` with `(2 + C) ρ ≤ 1/2`. Size: about 300 lines.

*Refute note.* Not vacuous (flat static rows, identity maps: `W₁ ≤ |x - x'| + C √|Δt|`).
Without `x ∈ ℛ*` it fails (near a singular point no uniform modulus), which is why `S ⊆ ℛ*`
is kept. `W₁` is finite on compact rows; only eventual statements are made, so junk values of
`Dg.map i` off `Dg.domain i` do not matter. -/
def CentredRowKernelLocalShiftStatement : Prop :=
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
    ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ x' ∈ U ∩ S, ∀ (s t t' : ℝ),
      s = (z (φ i)).time - 1 / 2 → t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      t' = (h.limitRow Y hent (φ i)).T + (x'.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ t) (h₂ : t ≤ (X (φ i)).time)
        (h₃ : s ≤ t') (h₄ : t' ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (Dg.map i x))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x'))).toReal ≤ 1 / 2

/-- **`CentredRowPoleKernelBoundStatement` (α2) over (α2a) and (α2b).** For `x ∈ S` take `U`
from (α2b); on `U ∩ S` the triangle inequality at `zᵢ - 1/2` through `ν_{Dg.map i x}` gives
`(Λ₁ + 1/2) + 1/2`. Finitely many such sets cover the compact `S` (`IsCompact.induction_on`). -/
theorem centredRowPoleKernelBound_of_children
    (ha : CentredRowPolePointKernelBoundStatement.{u} E)
    (hb : CentredRowKernelLocalShiftStatement.{u} E) :
    CentredRowPoleKernelBoundStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg S hSc
    hSsub r Λ₁ hr1 hrS hΛ₁
  refine hSc.induction_on (p := fun U : Set R.flow.SpaceTime =>
    ∀ᶠ i in atTop, ∀ x ∈ U, ∀ (s t : ℝ),
      s = (z (φ i)).time - 1 / 2 → t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ (z (φ i)).time + 1 / 2)
        (h₂ : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time) (h₃ : s ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (p (φ i)))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x))).toReal ≤ (Λ₁ : ℝ) + 1)
    ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ x hx => absurd hx (notMem_empty x)
  · intro U V hUV hV
    filter_upwards [hV] with i hi x hx
    exact hi x (hUV hx)
  · intro U V hU hV
    filter_upwards [hU, hV] with i hiU hiV x hx
    rcases hx with hx | hx
    · exact hiU x hx
    · exact hiV x hx
  · intro x hx
    obtain ⟨U, hU, hev⟩ := hb hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn
      hcompat Dg S hSc hSsub x hx
    refine ⟨S ∩ U, inter_mem_nhdsWithin S hU, ?_⟩
    have hpt := ha hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg S
      hSc hSsub r Λ₁ hr1 hrS hΛ₁ x hx
    filter_upwards [hpt, hev] with i hi hiU x' hx' s t hs ht has h₁ h₂ h₃ h₄
    obtain ⟨hsw, -⟩ := hSsub hx
    have hT : (h.limitRow Y hent (φ i)).T = (z (φ i)).time + 1 / 2 := rfl
    have hm₁ : s ≤ (h.limitRow Y hent (φ i)).T + (x.time : ℝ) := by
      rw [hT, hs]; linarith [hsw.1]
    have hm₂ : (h.limitRow Y hent (φ i)).T + (x.time : ℝ) ≤ (X (φ i)).time := by
      rw [hT]; linarith [hsw.2]
    refine (riemannianWassersteinOne_toReal_triangle _ _
      (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
        (X (φ i)).isKernel has hm₁ hm₂ (Dg.map i x)) _).trans ?_
    have e1 := hi s _ hs rfl has h₁ h₂ hm₁ hm₂
    have e2 := hiU x' ⟨hx'.2, hx'.1⟩ s _ t hs rfl ht has hm₁ hm₂ h₃ h₄
    linarith

end RicciFlow.Bamler.Structure
