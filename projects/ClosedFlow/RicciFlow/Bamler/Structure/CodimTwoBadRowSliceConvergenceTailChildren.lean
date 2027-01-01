/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTail
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.LimitRowRegularScaleStatements

/-! # Three children of the tail bad-row slice convergence (Lane C)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430, parts (a), (c), (f)); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561
and Theorem 15.45(c)′ (`ℛ ⊆ ℛ*`, l.5017).

`codimTwoBadRowSliceConvergenceTail_of_children`
(`CodimTwoBadRowSliceConvergenceTailParent.lean`) proves the tail statement
`CodimTwoBadRowSliceConvergenceTailStatement E n` over Lane B's whole-sequence child
`LimitRowSpacetimeWholeSequenceStatement'` and the three children below. None of them takes
the whole-sequence child: the two glue children are stated for **any** glued maps `D` along the
sequence itself (`κ = id`), and the floor child is a statement about rows and `C` only.

* `LimitRowConvergentPointFloorStatement E` (clause (5) input; Theorem 9.31(c), "only if"):
  row points converging within `C` to a regular point of the limit eventually carry the floors
  `r_Rm ≥ ρ`, `f ≤ ρ⁻¹`.
* `CodimTwoBadRowGluePotentialStatement E n` (clause (1); Theorem 9.31(a), (f)): the potentials
  `fᵢ` at `Tᵢ - a`, read through the slices `ψᵢ(·, -a)` of the glued maps, converge in
  `C^∞_loc` to a smooth `f∞` on `ℛ_{-a}`.
* `CodimTwoBadRowGlueMassStatement E n` (clauses (2), (3)): for such a limit `f∞`, the density
  `v = (4πa)^{-n/2} e^{-f∞}` has finite mass and bounds the row measures of chart images.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Child (floors of row points converging to a regular point; Bamler II Theorem 9.31(c),
"only if" direction).** Along an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to
zero, if row points `x_k` of `φ ∘ κ` at the relative time `-a < 0` converge within `C` to a
regular point `p` of the limit with `t(p) = -a`, then for some `ρ > 0` they eventually satisfy
the floors `r_Rm(x_k, T - a) ≥ ρ` and `f(x_k, T - a) ≤ ρ⁻¹`.

No floor is assumed on `x_k`; refute check (by hand). Could `x_k` sit in low-curvature-radius
regions while converging within `C` to `p ∈ ℛ`? No. Theorem 9.31(c) is stated for **arbitrary**
row points: `x_k → x_∞ ∈ ℛ*` within `C` iff `x_k ∈ V_k` for large `k` and `ψ_k⁻¹(x_k) → x_∞`;
here `ℛ ⊆ ℛ*` (Bamler III Theorem 15.45(c)′, Lean `limitRowRegularStar`). The proof of 9.31(c)
handles arbitrary points. Convergence within `C` makes the pointed Nash entropies
`𝒩_{x_k}(τ)` converge to `𝒩_p(τ)`, which is close to `0` for small `τ` because `p` is regular.
The ε-regularity theorem (Bamler III Theorem 10.2) then gives `r_Rm(x_k) ≳ √τ`. So
`ψ_k⁻¹(x_k) = z_k → p`, and the floors follow from the curvature-radius and kernel floors of the
glued maps on a compact neighbourhood of `p` in `ℛ*` (`v^∞(p) > 0`). -/
def LimitRowConvergentPointFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ k, (Z (φ (κ k))).M) (p : R.flow.SpaceTime),
        p ∈ R.flow.regularPart → (p.time : ℝ) = -a →
        LimitRowPointsConvergeWithin C κ (fun _ => -a) x p →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, (Z (φ (κ k))).RegularScaleFloor' a ρ (x k)

variable (E) in
/-- **Child (limit potential on `ℛ_{-a}`; Bamler II Theorem 9.31(a), (f)).** Along an
`𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to zero, at an age `a ∈ (1, 2)`, for
a window `Ioo w 0 ∋ -a` on which `Setting` holds and **every** glued maps `D` along the sequence
(`κ = id`) whose `ℛ*` contains the slice `ℛ_{-a}`, there is a smooth `f∞` on
`ℛ_{-a} = SliceManifold R.flow (-a) n` such that the potentials `fᵢ = (X (φ i)).potential` at
`Tᵢ - a`, read through the slices `z ↦ ψᵢ(z)` of the maps, converge to `f∞` in `C^∞` on
compacta of every atlas chart.

Why true (the bad-row analogue of `RowSliceGluePotentialStatementGen`, with the slice time
exactly `Tᵢ - a`, so no time shift is needed). Put `f∞ := -log v^∞ - (n/2) log(4πa)` on
`ℛ_{-a}`, where `v^∞ = D.densityLimit` restricted to the slice. It is smooth by `density_joint`
and positive by `density_lower` on compacta. `fᵢ = -log Kᵢ(pᵢ, Tᵢ; ·, Tᵢ - a) - (n/2) log(4πa)`,
and `density_joint` at the fixed chart time `-a` gives `Kᵢ(pᵢ, Tᵢ; ψᵢ(·), Tᵢ - a) → v^∞` in
`C^∞` on compacta of the regular charts. The floor `density_lower` keeps the logarithm smooth
and uniformly controlled, and atlas charts of `ℛ_{-a}` are slice charts of regular charts, read
through a fixed linear isometry. -/
def CodimTwoBadRowGluePotentialStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (w : ℝ) (M : ℕ), w < -a →
      (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w))
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          id),
      (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceManifoldInclusion R.flow (-a) n z ∈
        limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) →
      ∃ f : MetricFlow.SliceManifold R.flow (-a) n → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
        ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-a) n),
          MapCInfConvergenceOnCompacts c.target
            (fun i z => (X (φ i)).potential ((X (φ i)).T - a)
              (D.map i (sliceManifoldInclusion R.flow (-a) n (c.symm z))))
            (fun z => f (c.symm z))

variable (E) in
/-- **Child (finite mass and the density bound on `ℛ_{-a}`; Bamler II Theorem 9.31(a), (f)).**
In the situation of `CodimTwoBadRowGluePotentialStatement`, for every smooth `f∞` that is the
`C^∞_loc` limit of the potentials through the slices of `D`, the density
`v = (4πa)^{-n/2} e^{-f∞}` has finite total mass, and for every compact `K' ⊆ ℛ_{-a}` and
`ε > 0`, eventually, for every measurable `A ⊆ K'`, `νᵢ_{Tᵢ - a}(ψᵢ(A)) ≤ ∫_A v dg + ε`.

Why true. The limit identifies `e^{-f∞} = (4πa)^{n/2} v^∞` on `ℛ_{-a}`
(`density_tendsto` at `t = -a`), so `v = v^∞`. By `density_eq` at the window time `-a`,
`dν^∞_{-a} = v^∞ dg^∞_{-a}` on chart slices. Hence `∫ v dg = ν^∞_{-a}(ℛ_{-a}) ≤ 1 < ⊤`.
For the bound: eventually `K' ⊆ Uᵢ` (`exhausts`), `ψᵢ` is injective and smooth on `K'`, and
`νᵢ(ψᵢ(A)) = ∫_A (vᵢ ∘ ψᵢ) d(ψᵢ^* gᵢ)`. The integrand converges uniformly on `K'` to `v dg^∞`
(potential convergence, metric convergence `slice_metric`, so the Jacobians converge). Since
`vol(K') < ∞`, the error is `≤ ε` uniformly in `A ⊆ K'`. -/
def CodimTwoBadRowGlueMassStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      ∀ hRC : IsBadRowSlabLimit X φ R C, ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (w : ℝ) (M : ℕ), w < -a →
      (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w))
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          id),
      (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceManifoldInclusion R.flow (-a) n z ∈
        limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) →
      haveI := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
      ∀ f : MetricFlow.SliceManifold R.flow (-a) n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-a) n),
        MapCInfConvergenceOnCompacts c.target
          (fun i z => (X (φ i)).potential ((X (φ i)).T - a)
            (D.map i (sliceManifoldInclusion R.flow (-a) n (c.symm z))))
          (fun z => f (c.symm z))) →
      (∫⁻ z, badRowSliceDensity n a f z
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
            (MetricFlow.SliceManifold R.flow (-a) n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n)) ≠ ⊤ ∧
      ∀ K' : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K' →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
          ∀ A : Set (MetricFlow.SliceManifold R.flow (-a) n),
            @MeasurableSet _ (borel (MetricFlow.SliceManifold R.flow (-a) n)) A → A ⊆ K' →
            (X (φ i)).sliceMeasure ((X (φ i)).T - a)
                ((fun z => D.map i (sliceManifoldInclusion R.flow (-a) n z)) '' A) ≤
              (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
                (MetricFlow.SliceManifold R.flow (-a) n)
                (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
                (badRowSliceDensity n a f) A + ENNReal.ofReal ε

end RicciFlow.Bamler.Structure
