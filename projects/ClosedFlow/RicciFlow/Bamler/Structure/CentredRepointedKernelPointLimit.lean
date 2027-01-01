/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorLimit

/-! # (β, BP-local) The base-pole kernel at moving regular points, over one density child

Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`: Theorem 9.31 (`Thm_smooth_convergence`,
l.5430), parts (c) (l.5442) and (e) (`Thm_smooth_convergence_e`, l.5446); Definition 9.30
(`Def_smooth_convergence`, `ℛ*`); Definition 6.10 (point convergence within `𝔉` is convergence
of the conjugate kernels). Bamler III, arXiv:2009.03243v2, `Cor_RRstar_RR` (l.5264, `ℛ ⊆ ℛ*`
on limit rows, the repository's `limitRowRegularStar`) and the proof of `Lem_improve_rrm_10`
(`SYNChangeBaseConv`, l.7123).

The placeholder `CentredRepointedKernelPointLimitStatement` (`CentredBaseKernelFloorLimit.lean`)
is closed here by `centredRepointedKernelPointLimit_of_density`, over ONE named child:

* `RepointedKernelDensityPointLimitStatement` (open child): Theorem 9.31(e) at one regular chart
  point, for an arbitrary `𝔽`-limit of limit rows (generic in the rows `Z`, the subsequence `φ`,
  the limit `R` and the correspondence `C`), with MOVING base points `(qₙ, sₙ) → x∞` within `C`.

The closure is an instantiation: the centred rows are limit rows (`CentredPastRows.limitRow`),
whose kernel is `(h.poleSource i).kernel` and whose pole time is `zᵢ + 1/2`, so the base point
`(pᵢ, zᵢ)` sits at shifted time `-1/2`.

## Route note: change of basepoint is not needed

The intended route was Lane A's (BP) `fLimitChangeBasepoint` (the re-pointed pairs
`(𝒳ⁱ_{< zᵢ}, ν_{pᵢ,zᵢ})` converge within the truncated `C`), followed by a density statement for
the distinguished measure of converging pairs. Two findings:

1. **The generic-pairs density statement on `ℛ` is false.** For general pairs converging within
   a correspondence there is no noncollapsing: rows `T² × S¹_ε` (flat, `ε → 0`) converge in the
   `𝔽`-sense to the flat `T²` flow, every point of which is regular, but the row densities with
   respect to the three-dimensional volume grow like `ε⁻¹`, so they do not converge to the
   two-dimensional chart density. Theorem 9.31 gives the density convergence only on `ℛ*`, so a
   true generic-pairs version must be stated on `ℛ*` (`SmoothConvergence.smoothSet`).
2. **On `ℛ*` the (BP) route needs an `ℛ*`-transfer that is not available.** For the re-pointed
   pairs one would need `c'(y', t) ∈ ℛ*` of the RE-POINTED sequence (restricted flows, truncated
   correspondence). The repository's `ℛ ⊆ ℛ*` (`limitRowRegularStar`) is for limit-row windows
   only; transferring the Definition 9.30 witness (regular part, unscathed parabolic balls,
   curvature and volume bounds, point convergence) to the restricted flows and the truncated
   correspondence is a large separate development.

Theorem 9.31(e) itself already handles moving base points (Definition 6.10: point convergence is
convergence of the conjugate kernels, so (e) is (f) for the flows `ν_{xᵢ}`), on the `ℛ*` of the
ORIGINAL sequence. So the child is stated on the original limit-row sequence, where `ℛ ⊆ ℛ*` is
the proved `limitRowRegularStar`, and (BP) is not used. `ℛ* ⊆ ℛ` is not used, and `ℛ = ℛ*` is
not assumed.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The density child -/

variable (E) in
/-- **Child (Bamler II Theorem 9.31(e) at one regular chart point, moving base points).** Let
`(φ, R, C)` be an `𝔽`-limit of limit rows `Z` with tolerances tending to zero
(`IsLimitRowSlabLimit`). Let row points `qₙ` of `Z (φ (κ n))` at shifted times `sₙ` converge
within `C` (along `κ`) to `x∞ ∈ R`, with `𝔱(x∞) < 0`. Let `c'` be a regular chart of `R`, `t` a
chart time with `t < 𝔱(x∞)`, and `v` a continuous chart density of `ν_{x∞; t}`
(`IsBaseKernelChartDensity`). Then for row points `xₙ` at shifted time `t` converging within `C`
(along `κ ∘ κ'`) to the chart point `c'(y', t)`, the row kernels
`K(qₙ, Tₙ + sₙ; xₙ, Tₙ + t)` converge to `v(y')` (`Tₙ` the pole time of the row).

*Why true.* `c'(y', t)` is a regular point of `R` (chart times are a neighbourhood of `t < 0`,
`limitRowChartTimesNhd`), hence a regular point of a window flow
(`limitRowWindowPoint_mem_regularPart`, window `Ioo a 0`, `a < t`, in the proved `Setting`
`IsLimitRowSlabLimit.exists_setting_restrict`), hence a point of `ℛ*` by the proved
`limitRowRegularStar` (Bamler III `Cor_RRstar_RR`; this is the only use of `ℛ ⊆ ℛ*`). Theorem
9.31(c) gives `xₙ = ψₙ(x'ₙ)` eventually with `x'ₙ → c'(y', t)` in `ℛ*`; Theorem 9.31(e) gives
`ψₙ^* K(qₙ; ·) → K(x∞; ·)` locally uniformly on `ℛ*` (the base points converge within `C`,
i.e. their kernels converge, Definition 6.10); `K(x∞; ·)` is continuous on `ℛ` and equals `v`
on the chart (`eq_regularPartHeatKernel_of_comap_eq_withDensity`, as in
`CentredLimitBaseKernelPositive.lean`). The heat kernel `K` is with respect to the row volume
`dg_{Tₙ + t}`, matching `ψₙ^* g → g^∞` and the chart volume in `IsBaseKernelChartDensity`.

*Refute verdict (adversarial).* Not vacuous: constant rows of one static flat torus flow with
constant base points; the conclusion is the continuity of the Gaussian-type kernel. Times: the
base times `sₙ → 𝔱(x∞) > t`, so `sₙ > t` eventually; the row slabs `[shiftStart, 0]` exhaust
`(-∞, 0]` (tolerance `→ 0`), so `Tₙ + t` is eventually in the kernel slab; only eventual
behaviour is asserted. `t = 𝔱(x∞)` (Dirac slice) is excluded by `t < 𝔱(x∞)`; `𝔱(x∞) < 0` keeps
`x∞` off the singleton top slice (the window setting excludes `0`). Junk densities: a
continuous chart density of `ν_{x∞;t}` is unique (measurable embedding, full-support chart
volume), and negative values are impossible by the same identification with `K ≥ 0`.
Collapsing: excluded, since the rows are limit rows (entropy `≥ -Y`), whose limits satisfy
`ℛ ⊆ ℛ*`; the statement is false for general pairs on `ℛ` (module docstring).
`ℛ* ⊆ ℛ` and `ℛ = ℛ*` are not used. -/
def RepointedKernelDensityPointLimitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (s : ℕ → ℝ) (q : ∀ n, (Z (φ (κ n))).M)
        (xinf : R.flow.SpaceTime),
      CentredLimitPointsConverge C κ s q xinf → (xinf.time : ℝ) < 0 →
      ∀ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times) (hle : t ≤ (xinf.time : ℝ)),
        t < xinf.time →
      ∀ v : c'.Carrier → ℝ, IsBaseKernelChartDensity R.flow xinf c' t ht hle v →
      ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (x : ∀ n, (Z (φ (κ (κ' n)))).M) (y' : c'.Carrier),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => t) x (c'.toSpaceTime (y', ⟨t, ht⟩)) →
        Tendsto (fun n => (Z (φ (κ (κ' n)))).K (q (κ' n)) ((Z (φ (κ (κ' n)))).T + s (κ' n))
            (x n) ((Z (φ (κ (κ' n)))).T + t))
          atTop (𝓝 (v y'))

/-! ## Closure -/

/-- **`CentredRepointedKernelPointLimitStatement` over the density child.** The centred rows are
limit rows with kernel `(h.poleSource i).kernel` and pole time `zᵢ + 1/2`; the base points
`(pᵢ, zᵢ)` sit at shifted time `-1/2`. -/
theorem centredRepointedKernelPointLimit_of_density
    (hD : RepointedKernelDensityPointLimitStatement.{u} E) :
    CentredRepointedKernelPointLimitStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hconv c' t ht hle ht2
    v hv κ' hκ' x y' hx
  have key := hD Y (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim κ hκ
    (fun _ => -1 / 2) (fun n => p (φ (κ n))) (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) hconv
    (show (-1 / 2 : ℝ) < 0 by norm_num) c' t ht hle ht2 v hv κ' hκ' x y' hx
  refine key.congr fun n => ?_
  have hz : (z (φ (κ (κ' n)))).time + 1 / 2 + -1 / 2 = (z (φ (κ (κ' n)))).time := by ring
  exact congrArg (fun r => (h.poleSource (φ (κ (κ' n)))).kernel (p (φ (κ (κ' n)))) r (x n)
    ((z (φ (κ (κ' n)))).time + 1 / 2 + t)) hz

end RicciFlow.Bamler.Structure
