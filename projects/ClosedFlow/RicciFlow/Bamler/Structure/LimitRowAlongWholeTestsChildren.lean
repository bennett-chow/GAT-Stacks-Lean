/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTests
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof

/-! # The children of the countable determination of the glued maps

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30. The frozen `LimitRowAlongWholeTestsStatement E`
(`LimitRowAlongWholeTests.lean`) asks for countably many tests on stage maps which every glued
map passes eventually and which, passed eventually, give glued maps along the whole sequence.
`limitRowAlongWholeTests_of_children` (`LimitRowAlongWholeTestsProof.lean`) proves it from the
five children below. The domain, injectivity, smoothness and two-point kernel fields are tested
there directly on a compact exhaustion of `ℛ*`; the floors, the locally uniform density
convergence and the map-independent fields are the closed theorems of the gluing core. What
remains are the fields quantified over **all** regular charts, an uncountable family:

* `LimitRowAlongWholeTestsDensityEqStatement E`: the density limit of every glued map is
  `limitRowStarDensity` on `ℛ*` (so that the density tests have one reference limit);
* `LimitRowAlongWholeTestsJointMetricStatement E`, `LimitRowAlongWholeTestsTimeVectorStatement E`,
  `LimitRowAlongWholeTestsDensityJointStatement E`: countable determination of the joint metric,
  time-vector and density fields, one regular chart field each;
* `LimitRowAlongWholeTestsSliceStatement E`: the slice metric field follows from the joint
  metric field and the smoothness of the maps.

*Common reason for the three countable determinations.* `ℛ*` is open in the regular part, which
is second countable (`secondCountableTopology_regularPart_of_ordConnected`), so it is covered
by countably many open chart boxes `c_i(c'_i⁻¹(B_i°) × O_i)` of regular charts with compact
closures `B_i × Ō_i` inside `ℛ*` and `O_i` inside the interior chart times. The tests are
indexed by `(i, m, p, n)`: the `C^p` distance on `Ō_i × B_i` (times `closedBall 0 m` in the
vector slots) of the chart coefficient to its limit is `≤ 1/(n+1)`. Every regular chart `c` is
related to a reference chart `c_i` near a point of `ℛ*` by a static transition
`(y, σ) ↦ (χ y, σ)` with `χ` isometric for every nearby `σ` (`R` is `H`-concentrated, so its
slice transitions are time independent; cf. `lrgl_static_transition`). The coefficients in `c`
are those in `c_i` composed with the fixed smooth map `θ = c'_i ∘ χ ∘ c'⁻¹` and its
differential, for the stage maps wherever they are smooth (chain rule) and for the limit by
the isometry of `χ`. So `C^p` convergence on the reference boxes gives `C^p` convergence on
compacta of every chart region (`mapCInf_form_comp`, `MapCInfConvergenceOnCompacts.precomp`,
finitely many boxes cover a compact set).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Field predicates on a sequence of stage maps along `κ` -/

section Predicates

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
  (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
  (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ)))
  (M : ℕ) (a : ℝ) (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
  (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
  (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ)

/-- **Eventual smoothness on compacta.** For every compact `K ⊆ ℛ*`, for all large `k`, the
stage map `ψ k` is smooth on `K`, slice by slice and jointly, in every regular chart. -/
def LrwtSmooth (ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M) : Prop :=
  ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
    ∀ᶠ k in atTop, (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => ψ k (c.toSpaceTime (y, ⟨s, hs⟩)))
          {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ K}) ∧
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (ψ k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' K)

/-- **The joint metric field** (`joint_metric` of `LimitRowSpacetimeMapsAlong'`) for `ψ`. -/
def LrwtJointMetric (ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M) : Prop :=
  ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (ψ k) c c')
      (lrstChartMetricCoord c c')

/-- **The time-vector field** (`time_vector` of `LimitRowSpacetimeMapsAlong'`) for `ψ`. -/
def LrwtTimeVector (ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M) : Prop :=
  ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (ψ k)
        (Z (φ (κ k))).p c c')
      (fun _ => 0)

open scoped Classical in
/-- **The joint density field** (`density_joint` of `LimitRowSpacetimeMapsAlong'`) for `ψ`,
with the limit density `limitRowStarDensity R hR`. -/
def LrwtDensityJoint (hR : R.times = Iic 0) (ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M) :
    Prop :=
  ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      (lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k q => if h : q.1 ∈ c.times then
          (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (lrstSliceRead (ψ k) c c' q.1 h q.2)
            ((Z (φ (κ k))).T + q.1)
        else 0)
      (fun q => lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2))

/-- **The slice metric field** (`slice_metric` of `LimitRowSpacetimeMapsAlong'`) for `ψ`. -/
def LrwtSliceMetric (ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M) : Prop :=
  ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
    (∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) p
      (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => ψ k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c')

end Predicates

/-! ## The five children -/

variable (E) in
/-- **Child (the density limit is `v^∞`).** In the situation of the core, the density limit of
glued maps along any subsequence `κ` agrees with `limitRowStarDensity` on `ℛ*`.

*Why true.* Let `x ∈ ℛ*`; it lies in a regular chart `c` at a time `s ∈ (a, 0)` interior to
`c.times` (the proof of `limitRowStarTopology`). By `density_eq` for `D` and
`limitRowStarDensity_density_eq`, `ofReal ∘ D.densityLimit` and `ofReal ∘ v^∞` are densities of
the same measure `ν^∞_s` against `dg^∞_s` on the slice, so they agree `dg^∞_s`-a.e. Both are
continuous on the slice near `x`: `v^∞` by `continuousAt_limitRowStarDensity`, and
`D.densityLimit` as the locally uniform limit (`density_joint`, order `0`) of the continuous
reads `K_k(p_k, T_k; ψ_k(·), T_k + ·)` (`joint_smooth` on `U_k ⊇` a compact neighbourhood for
large `k`; `continuousOn_of_mapCInfConvergenceOnCompacts`). The Riemannian volume charges open
sets, so `ofReal (D.densityLimit x) = ofReal (v^∞ x)`, and `v^∞ x > 0`
(`limitRowStarDensityPos`) gives the equality. The same argument is carried out inline in
`RowSliceGenGluePotentialSliceDensityProof.lean`. Estimated size: about 200 lines. -/
def LimitRowAlongWholeTestsDensityEqStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ,
      ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat,
        D.densityLimit x = limitRowStarDensity R hZ.2.1 x

variable (E) in
/-- **Child (countable determination of the joint metric field).** In the situation of the
core, there are countably many tests `T j k` on stage maps such that (i) stage maps along any
subsequence `κ`, smooth on compacta and with the joint metric field, pass every test eventually
(at the indices `κ k`), and (ii) stage maps along the whole sequence, smooth on compacta and
passing every test eventually, have the joint metric field.

*Why true.* The tests of the module docstring for the coefficient `lrstRowMetricCoord`: (i) is
the joint metric field on the reference boxes; (ii) transfers the convergence from the
reference boxes to every chart region through the static transitions, the coefficients being
`(σ, z, v, w) ↦ G(σ, θ z, Dθ v, Dθ w)` in both charts (`mapCInf_form_comp`; the chain rule for
the stage maps uses the eventual smoothness). Estimated size: about 350 lines, sharing the
static-transition lemma with the next two children. -/
def LimitRowAlongWholeTestsJointMetricStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∃ T : ℕ → ∀ k : ℕ, (R.flow.SpaceTime → (Z (φ k)).M) → Prop,
        (∀ κ : ℕ → ℕ, StrictMono κ → ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M,
          LrwtSmooth Z φ R C M a hI hIn hcompat κ ψ →
          LrwtJointMetric Z φ R C M a hI hIn hcompat κ ψ →
          ∀ j, ∀ᶠ k in atTop, T j (κ k) (ψ k)) ∧
        ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M,
          LrwtSmooth Z φ R C M a hI hIn hcompat id ψ →
          (∀ j, ∀ᶠ k in atTop, T j k (ψ k)) →
          LrwtJointMetric Z φ R C M a hI hIn hcompat id ψ

variable (E) in
/-- **Child (countable determination of the time-vector field).** As
`LimitRowAlongWholeTestsJointMetricStatement`, for the time-vector field.

*Why true.* The tests of the module docstring for the coefficient `lrstTimeCoord`. Under a
static transition the time derivative of the read is unchanged and the spatial derivative is
composed with `Dθ`, so the coefficient in `c` is `(σ, z, v) ↦ H(σ, θ z, Dθ v)` with `H` the
coefficient in `c_i`, for the stage maps wherever they are smooth; the limit is `0` in both
charts. Estimated size: about 300 lines. -/
def LimitRowAlongWholeTestsTimeVectorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∃ T : ℕ → ∀ k : ℕ, (R.flow.SpaceTime → (Z (φ k)).M) → Prop,
        (∀ κ : ℕ → ℕ, StrictMono κ → ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M,
          LrwtSmooth Z φ R C M a hI hIn hcompat κ ψ →
          LrwtTimeVector Z φ R C M a hI hIn hcompat κ ψ →
          ∀ j, ∀ᶠ k in atTop, T j (κ k) (ψ k)) ∧
        ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M,
          LrwtSmooth Z φ R C M a hI hIn hcompat id ψ →
          (∀ j, ∀ᶠ k in atTop, T j k (ψ k)) →
          LrwtTimeVector Z φ R C M a hI hIn hcompat id ψ

variable (E) in
/-- **Child (countable determination of the joint density field).** As
`LimitRowAlongWholeTestsJointMetricStatement`, for the joint density field with the limit
density `limitRowStarDensity`.

*Why true.* The tests of the module docstring for the scalar read `(σ, z) ↦ K_k(p_k, T_k;
ψ_k(c(c'⁻¹ z, σ)), T_k + σ)`. Under a static transition this read in `c` is the read in `c_i`
composed with the fixed smooth map `(σ, z) ↦ (σ, θ z)`, for the stage maps and for the limit
alike (no smoothness of the maps is used), so `MapCInfConvergenceOnCompacts.precomp` transfers
the convergence. Estimated size: about 250 lines. -/
def LimitRowAlongWholeTestsDensityJointStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∃ T : ℕ → ∀ k : ℕ, (R.flow.SpaceTime → (Z (φ k)).M) → Prop,
        (∀ κ : ℕ → ℕ, StrictMono κ → ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M,
          LrwtSmooth Z φ R C M a hI hIn hcompat κ ψ →
          LrwtDensityJoint Z φ R C M a hI hIn hcompat κ hZ.2.1 ψ →
          ∀ j, ∀ᶠ k in atTop, T j (κ k) (ψ k)) ∧
        ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M,
          LrwtSmooth Z φ R C M a hI hIn hcompat id ψ →
          (∀ j, ∀ᶠ k in atTop, T j k (ψ k)) →
          LrwtDensityJoint Z φ R C M a hI hIn hcompat id hZ.2.1 ψ

variable (E) in
/-- **Child (the slice metric field from the joint one).** In the situation of the core, stage
maps along the whole sequence that are smooth on compacta and have the joint metric field have
the slice metric field.

*Why true.* At a chart time `s` interior to `c.times`, the slice coefficient
`rowSliceMetricCoord` at `(z, v, w)` is the joint coefficient `lrstRowMetricCoord` at
`(s, z, v, w)` (the same slice read and differential), and the iterated derivatives of the
restriction to `{σ = s}` are bounded by those of the joint function; `K × B̄₁ × B̄₁` at time `s`
is a compact subset of the joint chart region. At an endpoint `s` of `c.times`, each point
`c(c'⁻¹ z, s) ∈ ℛ*` (time `< 0`) lies in a regular chart with `s` interior to its times, related
to `c` near that point by a static isometric transition, so the slice coefficients in `c` are
those of that chart composed with `θ` and `Dθ` (chain rule, by the eventual smoothness), and a
finite cover of `K` concludes. Estimated size: about 250 lines. -/
def LimitRowAlongWholeTestsSliceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M,
        LrwtSmooth Z φ R C M a hI hIn hcompat id ψ →
        LrwtJointMetric Z φ R C M a hI hIn hcompat id ψ →
        LrwtSliceMetric Z φ R C M a hI hIn hcompat id ψ

end RicciFlow.Bamler.Structure
