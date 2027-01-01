/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableJoint

/-!
# The heat kernel with all assertions of Theorem 9.12(f)

`IsRegularPartHeatKernel F K` (module `RegularPartHeatKernelDef`) encodes the assertions of
journal Theorem 9.12(f) except its last two sentences. `IsRegularPartHeatKernelTwoVariable F K`
extends it (the original structure is unchanged) by:
- `heatFlow`: for `y ∈ R`, `K(·; y)` is a heat flow on `𝒳_{>𝔱(y)}`: some heat flow over
  `I ∩ (𝔱(y), ∞)` (journal Definition 3.8) has the values `K(·; y)`;
- `heatEquation`: `□ K(·; y) = 0` on `R_{>𝔱(y)}`, chart-wise: in every regular chart `ψ` the
  chart representation `(t, p) ↦ K(ψ(p, t); y)` solves the heat equation of `g'` classically on
  every admissible `[c, d]` with `𝔱(y) < c`;
- `jointSmooth`: `K` is smooth on `{(x; y) ∈ R × R : 𝔱(x) > 𝔱(y)}`, chart-wise: in every product
  of regular charts `ψ` (first variable) and `φ` (second variable) the representation
  `((t, p), (s, q)) ↦ K(ψ(p, t); φ(q, s))` is `C^∞` on `{t ∈ openTimes ψ, s ∈ openTimes φ,
  s < t < T}` for every `T ∈ I`. The cap `t < T ∈ I` only excludes a last time of `I`: condition
  (4) of a regular chart gives joint smoothness at interior times of the chart interval only.

Positivity of `K` is not part of the encoding (it is not claimed).

## Main results

- `isRegularPartHeatKernelTwoVariable_regularPartHeatKernel`: **journal Theorem 9.12(f), all
  assertions**, for `regularPartHeatKernel` on every metric flow over a left-open interval.
- `heatKernelTwoVariable`: the heat kernel bundled with all assertions.
-/

open Set Filter MeasureTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

attribute [local instance] borelOf

/-- **Journal Theorem 9.12(f), all assertions**: the assertions of `IsRegularPartHeatKernel`
together with the last two sentences of (f): `K(·; y)` is a heat flow on `𝒳_{>𝔱(y)}` with
`□ K(·; y) = 0` on `R_{>𝔱(y)}`, and `K` is smooth on `{(x; y) ∈ R × R : 𝔱(x) > 𝔱(y)}`. See the
module docstring for the encoding of each field. -/
structure IsRegularPartHeatKernelTwoVariable (F : MetricFlow.{u} I)
    (K : F.SpaceTime → F.SpaceTime → ℝ) : Prop extends IsRegularPartHeatKernel F K where
  /-- For `y ∈ R`, `K(·; y)` is a heat flow on `𝒳_{>𝔱(y)}`. -/
  heatFlow : ∀ y : F.SpaceTime, y ∈ F.regularPart →
    ∃ u : (F.restrict (inter_subset_left : I ∩ Ioi (y.time : ℝ) ⊆ I)).HeatFlow,
      ∀ t z, u.value t z = K ⟨⟨t, t.2.1⟩, z⟩ y
  /-- For `y ∈ R`, `□ K(·; y) = 0` on `R_{>𝔱(y)}`, in every regular chart. -/
  heatEquation : ∀ y : F.SpaceTime, y ∈ F.regularPart → ∀ (ψ : F.RegularChart) {c d : ℝ},
    c ∈ ψ.openTimes → d ∈ ψ.openTimes → (y.time : ℝ) < c → ∀ hcd : c ≤ d,
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric)
      (ψ.chartValue fun x => K x y)
  /-- `K` is smooth on `{(x; y) ∈ R × R : 𝔱(x) > 𝔱(y)}`, in every product of regular charts. -/
  jointSmooth : ∀ (ψ φ : F.RegularChart) {T : ℝ}, T ∈ I →
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 φ.dim))) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ψ.Carrier) × (ℝ × φ.Carrier) =>
        ψ.chartValue (fun x => φ.chartValue (K x) q.2.1 q.2.2) q.1.1 q.1.2)
      {q | q.1.1 ∈ ψ.openTimes ∧ q.2.1 ∈ φ.openTimes ∧ q.2.1 < q.1.1 ∧ q.1.1 < T}

variable {F : MetricFlow.{u} I}

/-- **Journal Theorem 9.12(f), all assertions.** For a metric flow over a left-open interval,
`regularPartHeatKernel` has all assertions of Theorem 9.12(f): those of
`IsRegularPartHeatKernel` (IC-30), the heat-flow property and the heat equation of `K(·; y)`
(`exists_heatFlow_regularPartHeatKernel_left`, `isHeatOn_regularPartHeatKernel_left`) and joint
smoothness (`contMDiffOn_regularPartHeatKernel_chartProd`). -/
theorem isRegularPartHeatKernelTwoVariable_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) :
    IsRegularPartHeatKernelTwoVariable F F.regularPartHeatKernel where
  toIsRegularPartHeatKernel := isRegularPartHeatKernel_regularPartHeatKernel hI hIl
  heatFlow _ hy := exists_heatFlow_regularPartHeatKernel_left hI hIl hy
  heatEquation _ hy ψ _ _ hc hd hyc hcd :=
    isHeatOn_regularPartHeatKernel_left hI hIl hy ψ hc hd hyc hcd
  jointSmooth ψ φ _ hT := contMDiffOn_regularPartHeatKernel_chartProd hI hIl ψ φ hT

/-- **The heat kernel on a metric flow over a left-open interval with all assertions of
Theorem 9.12(f)**: the function `regularPartHeatKernel` with
`IsRegularPartHeatKernelTwoVariable`. -/
def heatKernelTwoVariable (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) :
    {K : F.SpaceTime → F.SpaceTime → ℝ // IsRegularPartHeatKernelTwoVariable F K} :=
  ⟨F.regularPartHeatKernel, isRegularPartHeatKernelTwoVariable_regularPartHeatKernel hI hIl⟩

/-- A function with all assertions of Theorem 9.12(f) agrees with `regularPartHeatKernel` on the
domain `{(x; y) : y ∈ R, 𝔱(y) < 𝔱(x)}` (uniqueness, `eq_regularPartHeatKernel`). -/
theorem IsRegularPartHeatKernelTwoVariable.eq_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {K : F.SpaceTime → F.SpaceTime → ℝ}
    (hK : IsRegularPartHeatKernelTwoVariable F K) {x y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (hyx : (y.time : ℝ) < x.time) : K x y = F.regularPartHeatKernel x y :=
  hK.toIsRegularPartHeatKernel.eq_regularPartHeatKernel hI hIl hy hyx

end Bamler.MetricFlow

end
