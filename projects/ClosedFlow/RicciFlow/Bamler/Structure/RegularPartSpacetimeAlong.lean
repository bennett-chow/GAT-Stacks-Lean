/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartAlong

/-!
# Joint space-time convergence along the sequence (frozen, Lane B)

Bamler II, Theorem 9.31 (journal 9.21): time-preserving diffeomorphisms `ψ_k : U_k → V_k`
with `ψ_k^* g_k → g^∞` and `v_k ∘ ψ_k → v^∞` in `C^∞_loc(ℛ*)` *in space-time*. Bamler III,
arXiv:2009.03243v2, uses this at lines 5742–5776 and 5915–5935 ("the potentials, coordinates
and `qᵢ` converge locally smoothly on `ℛ`").

`LimitRowSmoothConvergenceAlongStatement` (`RegularPartAlong.lean`) already works along `φ`
itself with one space-time family `ψ k`. Its clause (A) gives, slice by slice, a
`SliceConvergence` whose charts are the slices of `ψ k`. What it does not give is joint
`C^∞` convergence in `(t, x)`. `LimitRowSpacetimeConvergenceAlongStatement` asks for clause
(A) and, through the same `ψ k`, joint `C^∞` convergence on space-time compacta of every
regular chart in `ℛ*` with times in the window:

* (J1) of the pulled back metrics `g_k(T_k + σ)(dΨ_k ·, dΨ_k ·)`, with `Ψ_k(σ, z) =
  ψ_k(c(c'⁻¹ z, σ))`, to the chart metrics `g'_σ`, in the coordinates `(σ, z, v, w)` of a
  chart `c'` of `c.Carrier`;
* (J2) of the conjugate kernel densities `K_k(·, T_k + σ) ∘ Ψ_k` to a limit `v∞`.

With (J2) the potentials `f_k = -log((4π τ)^{n/2} K_k)` converge jointly too. The coordinates
`yⁱ` are not row data of a `LimitRow`; their joint limit is Lane A's (Arzelà–Ascoli over the
parabolic core, along one further subsequence chosen in space-time). This statement is the
space-time input of `CodimTwoConeLocalChartsStatementGen` (`CodimTwoConeCharts.lean`) and of
the radial slice limit. Lane B supplies it from a space-time core that implies
`LimitRowSliceAlongStatement`. Outside the chart times the coordinate expressions are set to
`0`; only the open set `interior c.times × c'.target` is used.

Only the statement is frozen here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The space-time coordinate map `(σ, z) ↦ ψ(c(c'⁻¹ z, σ))` of a regular chart `c` and a
chart `c'` of its carrier, at a chart time `σ`. -/
def regularChartRowMap {I : Set ℝ} {F : MetricFlow.{u} I} {N : Type*} (ψ : F.SpaceTime → N)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (σ : ℝ) (hσ : σ ∈ c.times) : EuclideanSpace ℝ (Fin c.dim) → N :=
  fun z => ψ (c.toSpaceTime (c'.symm z, ⟨σ, hσ⟩))

open Classical in
/-- The space-time coordinate expression `(σ, z, v, w) ↦ g(T + σ)(dΨ_σ v, dΨ_σ w)(Ψ_σ z)` of
the metrics of a row along `ψ`, set to `0` off the chart times. -/
def regularChartRowMetricCoord {I : Set ℝ} {F : MetricFlow.{u} I} {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (T : ℝ) (ψ : F.SpaceTime → M)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => if h : q.1 ∈ c.times then
    (g (T + q.1)).inner (regularChartRowMap ψ c c' q.1 h q.2.1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (regularChartRowMap ψ c c' q.1 h) q.2.1 q.2.2.1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (regularChartRowMap ψ c c' q.1 h) q.2.1 q.2.2.2)
  else 0

/-- The space-time coordinate expression `(σ, z, v, w) ↦ g'_σ(dc'⁻¹ v, dc'⁻¹ w)(c'⁻¹ z)` of the
metrics of a regular chart. -/
def regularChartMetricCoord {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => (c.metric q.1).inner (c'.symm q.2.1)
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2.1 q.2.2.1)
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2.1 q.2.2.2)

open Classical in
variable (E) in
/-- **Lane B (Bamler II, Theorem 9.31 in space-time, along the sequence).** In the situation of
`LimitRowSmoothConvergenceAlongStatement E`, one space-time family `ψ k` gives clause (A) of
that statement, and for every regular chart `c` with times in the window `(a, 0)` whose
points lie in `ℛ*`, and every chart `c'` of its carrier:

* (J1) the space-time coordinate metrics `regularChartRowMetricCoord` of the rows along
  `ψ k` (times `T_k + σ`) converge in `C^∞` on compacta of `interior c.times × c'.target ×
  ℝⁿ × ℝⁿ` to `regularChartMetricCoord c c'`;
* (J2) the conjugate kernel densities `K_k(p_k, T_k; ψ_k(c(c'⁻¹ z, σ)), T_k + σ)` converge in
  `C^∞` on compacta of `interior c.times × c'.target` to `vinf (σ, c'⁻¹ z)`, for one function
  `vinf` per chart `c`, independent of `c'`.

Along `φ` itself, with no further subsequence. *Why true:* Theorem 9.31 gives `ψ_k` with
`ψ_k^* g_k → g^∞` and `v_k ∘ ψ_k → v^∞` in `C^∞_loc(ℛ*)` as space-time tensors; the regular
chart `c` is a smooth time-preserving embedding into `ℛ*`, and composing with it and the
chart `c'` gives (J1)–(J2). The route from the slice engine is time-derivative control (the
parabolic core `ParabolicInteriorChartBoundStatement` and its conjugate) and Arzelà–Ascoli on
compacta, which is the glued `ψᵢ` of Paper II, Theorem 9.31. -/
def LimitRowSpacetimeConvergenceAlongStatement : Prop :=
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
      ∃ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M,
        -- (A) slice convergence in every chart whose slice lies in `ℛ*` (as in
        -- `LimitRowSmoothConvergenceAlongStatement`)
        (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times) (hsw : s ∈ Ioo a 0),
          (∀ y : c.Carrier, limitRowWindowPoint Z φ R M a (c.times_subset hs) hsw
              (c.slice ⟨s, hs⟩ y) ∈
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn
              hcompat) →
          (Nonempty c.Carrier → c.dim = Module.finrank ℝ E) ∧
          ∃ L : SliceConvergence Z φ s (c.metric s),
            ∀ k y, L.chart k y = ψ k (c.toSpaceTime (y, ⟨s, hs⟩))) ∧
        -- (J) joint convergence on space-time compacta of charts in `ℛ*`
        (∀ (c : R.flow.RegularChart) (hcw : c.times ⊆ Ioo a 0),
          (∀ (s : ℝ) (hs : s ∈ c.times) (y : c.Carrier),
            limitRowWindowPoint Z φ R M a (c.times_subset hs) (hcw hs)
              (c.slice ⟨s, hs⟩ y) ∈
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn
              hcompat) →
          ∃ vinf : ℝ → c.Carrier → ℝ,
            ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
              -- (J1) metrics
              MapCInfConvergenceOnCompacts
                {q | q.1 ∈ interior c.times ∧ q.2.1 ∈ c'.target}
                (fun k => regularChartRowMetricCoord (Z (φ k)).S.base.metric (Z (φ k)).T
                  (ψ k) c c')
                (regularChartMetricCoord c c') ∧
              -- (J2) conjugate kernel densities
              MapCInfConvergenceOnCompacts
                {p : ℝ × EuclideanSpace ℝ (Fin c.dim) |
                  p.1 ∈ interior c.times ∧ p.2 ∈ c'.target}
                (fun k p => if h : p.1 ∈ c.times then
                    (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T
                      (regularChartRowMap (ψ k) c c' p.1 h p.2) ((Z (φ k)).T + p.1)
                  else 0)
                (fun p => vinf p.1 (c'.symm p.2)))

end RicciFlow.Bamler.Structure
