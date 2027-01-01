/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceAtAgeProof
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceGradientFlowProof
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceTdrrmInputs
import RicciFlow.Bamler.Structure.WorkingAssumptionOne

/-! # Bad-row slice convergence onto `ℛ_{-a}`, and the `Δ = 1` regular slices over it

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430, (a), (c), (f)); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Thm_XX_reg_determines_XX_intro` (l.511–523) and `Cor_RRstar_RR` (`ℛ* = ℛ`), as used in the
proof of `Prop_eps_reg_codim_2` (l.5915–5949) and of `Thm_limit_from_almost_cone` (the Claim
`eq_tdrrm_q_bound`, l.5803–5836), with `k = n - 1`, `Δ = 1`.

## The frozen children (Lane C)

* `CodimTwoBadRowSliceConvergenceStatement E n` (**bad-row slice convergence**): along an
  `𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to zero and at an age
  `a ∈ (1, 2)`, along `φ` itself, a `SliceConvergence` of the rows at times `Tᵢ - a` onto the
  regular slice `ℛ_{-a} = SliceManifold R.flow (-a) n` with its slice metric, a smooth limit
  `f∞` of the potentials, the density `v = (4πa)^{-n/2} e^{-f∞}` of finite mass with the
  uniform upper density bound on chart images of measurable subsets of compacta, and
  Theorem 9.31(c) in both directions along every subsequence.
* `CodimTwoBadRowRegularScaleCompactnessStatement E n` (**compactness**): row points with
  `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at time `Tᵢ - a` subconverge within `C` into one compact subset of
  `ℛ_{-a}`.
* `CodimTwoBadRowRegularSliceNonemptyStatement E n` (**nonemptiness**): `ℛ_{-a} ≠ ∅`.

Thm 9.31 is a statement about the whole sequence once the correspondence is fixed, so the
convergence is along `φ`; the point identification for subsequences follows from the one for
the whole sequence by interlacing a subsequence with `ψᵢ(x∞)`.

## Proved here

* `codimTwoRegularSliceDensityCaptureAtAge_of_children`: the target
  `CodimTwoRegularSliceDensityCaptureAtAgeStatement E n`, hence (`codimTwoRegularSliceAtAge_of_
  badRow`) the leaf `CodimTwoRegularSliceAtAgeStatement E n`;
* `codimTwoRegularSliceTdrrmAtAge_of_children`: the target
  `CodimTwoRegularSliceTdrrmAtAgeStatementGen E n` over the three children and the Claim
  `CodimTwoTdrrmQBoundStatementGen E n` (its working-assumption input is `workingAssumptionOne`),
  hence (`codimTwoRegularSliceConeDataAtAge_of_badRow`) the leaf
  `CodimTwoRegularSliceConeDataAtAgeStatementGen E n`.

The capture clauses follow from compactness and the converse half of Theorem 9.31(c) by a
contradiction argument (`exists_compact_eventually_subset_image`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- The limit density `v = (4πa)^{-n/2} e^{-f}` of a potential `f` at age `a`. -/
def badRowSliceDensity {N : Type*} (n : ℕ) (a : ℝ) (f : N → ℝ) (z : N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-f z) / (4 * Real.pi * a) ^ ((n : ℝ) / 2))

/-! ## The children -/

variable (E) in
/-- **OFF-ROUTE (owner decision 2026-11-30): not a proof target.** Clause (4) quantifies over
every subsequence and so forces `tolerance ≤ a⁻¹` on every row
(`CodimTwoBadRowSliceConvergenceStatement.tolerance_le_inv_of_nonempty`); it is not derivable
from Theorem 9.31. Use the tail-guarded sibling `CodimTwoBadRowSliceConvergenceTailStatement`
(`CodimTwoBadRowSliceConvergenceTail.lean`). The `ℛ* = ℛ` remark below is not used on
route: `ℛ* ⊂ ℛ` is Bamler II Theorem 9.31(a).

**Child (bad-row slice convergence; Bamler II, Theorem 9.31 (a), (c), (f)).** Along an
`𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to zero,
at an age `a ∈ (1, 2)`, along `φ` itself there are a slice convergence `L` of the rows at times
`Tᵢ - a` onto the regular slice `ℛ_{-a} = SliceManifold R.flow (-a) n` with its slice metric
and a function `f∞` on it such that

1. `f∞` is a smooth `C^∞_loc` limit of the potentials `fᵢ` at `Tᵢ - a` along `φ`;
2. `v = (4πa)^{-n/2} e^{-f∞}` has finite total mass;
3. for every compact `K' ⊆ ℛ_{-a}` and `ε > 0`, eventually, for every measurable `A ⊆ K'`,
   `νᵢ_{Tᵢ - a}(ψᵢ(A)) ≤ ∫_A v dg + ε`;
4. (Theorem 9.31(c), forward) along every subsequence `κ`, `ψ_{κ k}(z) → z` within `C`;
5. (Theorem 9.31(c), converse) along every subsequence `κ`, if row points `x_k` at time
   `T - a` converge within `C` to `z ∈ ℛ_{-a}`, then eventually `x_k = ψ_{κ k}(z_k)` with
   `z_k ∈ domain` and `z_k → z`.

Why true. Theorem 9.31 gives an exhaustion `Uᵢ` of `ℛ*` and time-preserving diffeomorphisms
`ψᵢ : Uᵢ → Vᵢ ⊆ ℛⁱ` for the whole sequence with (a) `C^∞` convergence of the metrics and of
`vⁱ ∘ ψᵢ → v^∞`, and (c) `xᵢ → x∞` within `C` iff `xᵢ ∈ Vᵢ` eventually and
`ψᵢ⁻¹(xᵢ) → x∞`; `ℛ* = ℛ` (Bamler III), and every point of `ℛ*` has dimension `n`. Restrict
to the slice `-a`: the curvature-radius and kernel floors on compacta come from the smooth
convergence on the open set `ℛ` and `v^∞ > 0` there. With `fᵢ = -log Kᵢ - (n/2) log(4πa)` and
`f∞ = -log v^∞ - (n/2) log(4πa)`, (a) gives (1). `∫ v dg = ν^∞_{-a}(ℛ_{-a}) ≤ 1` gives (2).
(3): for `K' ⊆ Uᵢ` (eventually), `νᵢ(ψᵢ(A)) = ∫_A (vⁱ ∘ ψᵢ) dψᵢ^*gⁱ` and the integrand
converges uniformly on `K'` to `v dg`. (4) and (5) are (c) at the slice, applied to the
subsequence after interlacing it with `ψᵢ(x∞)` (convergence within `C` is a tail property of
sequences). The hypothesis `ν^∞_{-a}(𝒮_{-a}) = 0` is not needed. -/
def CodimTwoBadRowSliceConvergenceStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
      (hRC : IsBadRowSlabLimit X φ R C), ∀ a ∈ Ioo (1 : ℝ) 2,
      haveI := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
      ∃ (L : SliceConvergence (fun i => (X i).toLimitRow) φ (-a)
          (MetricFlow.SliceManifold.metric R.flow (-a) n))
        (f : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.FunctionLimit (fun i => (X i).potential ((X i).T - a)) id f ∧
        (∫⁻ z, badRowSliceDensity n a f z
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
            (MetricFlow.SliceManifold R.flow (-a) n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n)) ≠ ⊤ ∧
        (∀ K' : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K' →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            ∀ A : Set (MetricFlow.SliceManifold R.flow (-a) n),
              @MeasurableSet _ (borel (MetricFlow.SliceManifold R.flow (-a) n)) A → A ⊆ K' →
              (X (φ i)).sliceMeasure ((X (φ i)).T - a) (L.chart i '' A) ≤
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
                  (MetricFlow.SliceManifold R.flow (-a) n)
                  (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
                  (badRowSliceDensity n a f) A + ENNReal.ofReal ε) ∧
        (∀ κ : ℕ → ℕ, StrictMono κ → ∀ z,
          LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ (fun _ => -a)
            (fun k => L.chart (κ k) z) (sliceManifoldInclusion R.flow (-a) n z)) ∧
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ k, (X (φ (κ k))).M)
          (z : MetricFlow.SliceManifold R.flow (-a) n),
          LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ (fun _ => -a) x
            (sliceManifoldInclusion R.flow (-a) n z) →
          ∃ zs : ℕ → MetricFlow.SliceManifold R.flow (-a) n, Tendsto zs atTop (𝓝 z) ∧
            ∀ᶠ k in atTop, zs k ∈ L.domain (κ k) ∧ x k = L.chart (κ k) (zs k)

variable (E) in
/-- **Child (compactness of regular-scale row points; Bamler II, compactness of points within
`C` and Definition 9.30, Theorem 9.31(f); Bamler I, noncollapsing).** In the situation of
`CodimTwoBadRowSliceConvergenceStatement`, for every `ρ > 0` there is a compact
`K ⊆ ℛ_{-a}` such that any row points `x_k` of a subsequence `κ` with `r_Rm ≥ ρ` and
`f ≤ ρ⁻¹` at time `T - a` converge within `C`, along a further subsequence, to a point of `K`.

Why true. `f ≤ ρ⁻¹` is `K ≥ c(ρ, a, n) > 0`, so by the Gaussian upper bound the points lie at
bounded `d_{W₁}`-distance from the `H_n`-centres; hence a subsequence converges within `C` to
some `x∞ ∈ 𝒳_{-a}` (the slabs are future continuous and `H_n`-concentrated). The curvature
radius floor and noncollapsing make the convergence smooth at `x∞` (Definition 9.30), so
`x∞ ∈ ℛ* = ℛ`, of dimension `n`, with `r_Rm(x∞) ≥ ρ` and `v^∞(x∞) ≥ c` (Theorem 9.31(e)).
`K := {z ∈ ℛ_{-a} : r_Rm(z) ≥ ρ, v^∞(z) ≥ c}` is compact: bounded (Gaussian bound), totally
bounded (noncollapsing), complete in `𝒳_{-a}`, and closed in `𝒳_{-a}` since a limit of points
with `r_Rm ≥ ρ` lies in the regular ball of radius `ρ/2` about a near point. -/
def CodimTwoBadRowRegularScaleCompactnessStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ρ : ℝ, 0 < ρ →
        ∃ K : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K ∧
          ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, (X (φ (κ k))).M,
            (∀ k, ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (κ k))).S (x k) ((X (φ (κ k))).T - a) ∧
              (X (φ (κ k))).potential ((X (φ (κ k))).T - a) (x k) ≤ ρ⁻¹) →
            ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ z ∈ K,
              LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C (κ ∘ κ')
                (fun _ => -a) (fun k => x (κ' k)) (sliceManifoldInclusion R.flow (-a) n z)

variable (E) in
/-- **Child (nonemptiness of the regular slice; Bamler III, `Thm_XX_reg_determines_XX_intro`
(c), l.519).** In the situation of `CodimTwoBadRowSliceConvergenceStatement`, `ℛ_{-a} ≠ ∅`.

Why true. The slice `𝒳_{-a}` carries the probability measure `ν^∞_{-a}`, so it is nonempty;
`ℛ_{-a}` is dense in it (Bamler III, Theorem 2.4(c), for every `t ∈ (-T∞, 0)`), and every
regular point at time `-a` has dimension `n` (`ℛ = ℛ*` and Theorem 9.31). -/
def CodimTwoBadRowRegularSliceNonemptyStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
        Nonempty (MetricFlow.SliceManifold R.flow (-a) n)

/-! ## Capture from compactness and the converse point identification -/

/-- **Capture by contradiction.** If the points of `S i` subconverge (in the sense `Conv`) into
a compact `K₀` of a locally compact space, and convergent points are eventually chart images of
points converging in `N`, then the `S i` lie eventually in the chart images of one compact
`K'`. -/
theorem exists_compact_eventually_subset_image {N : Type*} [TopologicalSpace N]
    [WeaklyLocallyCompactSpace N] {M : ℕ → Type*} (S : ∀ i, Set (M i)) (chart : ∀ i, N → M i)
    (Conv : ∀ κ : ℕ → ℕ, (∀ k, M (κ k)) → N → Prop) (K₀ : Set N) (hK₀ : IsCompact K₀)
    (hcpt : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, M (κ k), (∀ k, x k ∈ S (κ k)) →
      ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ z ∈ K₀, Conv (κ ∘ κ') (fun k => x (κ' k)) z)
    (hconv : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ k, M (κ k)) (z : N), Conv κ x z →
      ∃ zs : ℕ → N, Tendsto zs atTop (𝓝 z) ∧ ∀ᶠ k in atTop, x k = chart (κ k) (zs k)) :
    ∃ K' : Set N, IsCompact K' ∧ ∀ᶠ i in atTop, S i ⊆ chart i '' K' := by
  obtain ⟨K', hK', hsub⟩ := exists_compact_superset hK₀
  refine ⟨K', hK', ?_⟩
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨κ, hκ, hbad⟩ := extraction_of_frequently_atTop hne
  have hx : ∀ k, ∃ x ∈ S (κ k), x ∉ chart (κ k) '' K' := fun k => not_subset.1 (hbad k)
  choose x hxS hxK using hx
  obtain ⟨κ', hκ', z, hz, hc⟩ := hcpt κ hκ x hxS
  obtain ⟨zs, hzs, hev⟩ := hconv (κ ∘ κ') (hκ.comp hκ') _ z hc
  have hin : ∀ᶠ k in atTop, zs k ∈ K' :=
    (hzs.eventually (isOpen_interior.mem_nhds (hsub hz))).mono fun _ h => interior_subset h
  obtain ⟨k, hk1, hk2⟩ := (hev.and hin).exists
  exact hxK (κ' k) ⟨zs k, hk2, hk1.symm⟩


/-! ## Pointwise limits -/

/-- A function limit converges at every point. -/
theorem SliceConvergence.FunctionLimit.tendsto_apply {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} {L : SliceConvergence Z φ t g}
    {Q : ∀ i, (Z i).M → ℝ} {ψ : ℕ → ℕ} {q : N → ℝ} (h : L.FunctionLimit Q ψ q) (z : N) :
    Tendsto (fun i => Q (φ (ψ i)) (L.chart (ψ i) z)) atTop (𝓝 (q z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h.eventually_abs_sub_le isCompact_singleton (half_pos hε)] with i hi
  rw [Real.dist_eq]
  exact (hi z rfl).trans_lt (half_lt_self hε)

/-! ## The density and capture target -/

/-- The regular-scale set at `(r₀, δ₀)` lies in the set `{r_Rm ≥ ρ, f ≤ ρ⁻¹}` for
`ρ = min r₀ (|B| + 1)⁻¹`, `B = -log δ₀ - (n/2) log(4πa)`. -/
theorem CodimTwoBadRowGen.regularScaleSet_subset_potential {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) {r₀ δ₀ a : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) :
    Z.regularScaleSet r₀ δ₀ (Z.T - a) ⊆
      {x | ENNReal.ofReal (min r₀ (|-Real.log δ₀ - (Module.finrank ℝ E : ℝ) / 2 *
          Real.log (4 * Real.pi * a)| + 1)⁻¹) ≤ curvatureRadius Z.S x (Z.T - a) ∧
        Z.potential (Z.T - a) x ≤ (min r₀ (|-Real.log δ₀ - (Module.finrank ℝ E : ℝ) / 2 *
          Real.log (4 * Real.pi * a)| + 1)⁻¹)⁻¹} := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  set B : ℝ := -Real.log δ₀ - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a)
    with hB
  refine ⟨(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hx1, ?_⟩
  have h1 : Z.potential (Z.T - a) x ≤ B := by
    rw [CodimTwoBadRowGen.potential, kernelPotential, sub_sub_cancel]
    have := Real.log_le_log hδ₀ hx2
    rw [hB]
    linarith
  have h2 : B ≤ (min r₀ (|B| + 1)⁻¹)⁻¹ := by
    have h : 0 < min r₀ (|B| + 1)⁻¹ := lt_min hr₀ (inv_pos.2 (by positivity))
    have h3 := inv_anti₀ h (min_le_right r₀ (|B| + 1)⁻¹)
    rw [inv_inv] at h3
    linarith [le_abs_self B]
  exact h1.trans h2

/-- **The density and capture target over the bad-row children.** -/
theorem codimTwoRegularSliceDensityCaptureAtAge_of_children {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n) :
    CodimTwoRegularSliceDensityCaptureAtAgeStatement.{u} E n := by
  intro _ hdim Y X hlim φ R C hRC a ha _
  have hσ := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  obtain ⟨L, f, -, hv, hdens, -, hback⟩ := hconv hdim Y X hlim φ R C hRC a ha
  refine ⟨MetricFlow.SliceManifold R.flow (-a) n, inferInstance, inferInstance, inferInstance,
    inferInstance, hσ, MetricFlow.SliceManifold.metric R.flow (-a) n, L,
    badRowSliceDensity n a f, hv, hdens, fun r₀ δ₀ hr₀ hδ₀ => ?_⟩
  set ρ : ℝ := min r₀ (|-Real.log δ₀ - (Module.finrank ℝ E : ℝ) / 2 *
    Real.log (4 * Real.pi * a)| + 1)⁻¹ with hρdef
  have hρ : 0 < ρ := lt_min hr₀ (inv_pos.2 (by positivity))
  obtain ⟨K₀, hK₀, hK₀c⟩ := hcpt hdim Y X hlim φ R C hRC a ha ρ hρ
  obtain ⟨K', hK', hev⟩ := exists_compact_eventually_subset_image (M := fun i => (X (φ i)).M)
    (fun i => {x | ENNReal.ofReal ρ ≤ curvatureRadius (X (φ i)).S x ((X (φ i)).T - a) ∧
      (X (φ i)).potential ((X (φ i)).T - a) x ≤ ρ⁻¹}) L.chart
    (fun κ x z => LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ
      (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z)) K₀ hK₀ hK₀c
    (fun κ hκ x z h => by
      obtain ⟨zs, hzs, hev⟩ := hback κ hκ x z h
      exact ⟨zs, hzs, hev.mono fun _ h => h.2⟩)
  exact ⟨K', hK', hev.mono fun i hi =>
    ((X (φ i)).regularScaleSet_subset_potential hr₀ hδ₀).trans hi⟩

/-- **The leaf `CodimTwoRegularSliceAtAgeStatement` over the bad-row children.** -/
theorem codimTwoRegularSliceAtAge_of_badRow {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n) :
    CodimTwoRegularSliceAtAgeStatement.{u} E n :=
  codimTwoRegularSliceAtAge_of_child
    (codimTwoRegularSliceDensityCaptureAtAge_of_children hconv hcpt)

/-! ## The `eq_tdrrm_q_bound` target -/

/-- The radial function of a bad row at time `T - a`, in terms of the potential at `T - a`. -/
theorem CodimTwoBadRowGen.toLimitRow_radial_neg {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) (y : Fin (codimTwoSplitDim n) → ℝ → Z.M → ℝ) (a : ℝ)
    (x : Z.M) :
    Z.toLimitRow.radial y (Z.T + -a) x =
      4 * a * (Z.potential (Z.T - a) x - Z.unitEntropy) - ∑ j, y j (Z.T + -a) x ^ 2 := by
  rw [radial_toLimitRow, CodimTwoBadRowGen.radial]
  congr 1
  rw [show Z.T - (Z.T + -a) = a by ring, show Z.T + -a = Z.T - a by ring]

variable (E) in
/-- **Child (bad-row slice convergence along a further subsequence).** The part of
`CodimTwoBadRowSliceConvergenceStatement` used by the cone-data route, along a further
subsequence `s ∘ ψ` of every subsequence `s`: a slice convergence onto `ℛ_{-a}`, a smooth limit
`f∞` of the potentials with `(4πa)^{-n/2} e^{-f∞}` of finite mass, and Theorem 9.31(c) in both
directions along every further subsequence. It follows from the whole-sequence statement
(`codimTwoBadRowSliceConvergenceAlong_of_whole`, with `ψ = id`); it is the shape that a
subsequential construction of the maps (as in `LimitRowGlueMapsCoreTendstoStatement`) gives. -/
def CodimTwoBadRowSliceConvergenceAlongStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
      (hRC : IsBadRowSlabLimit X φ R C), ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ s : ℕ → ℕ, StrictMono s → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      haveI := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
      ∃ (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a)
          (MetricFlow.SliceManifold.metric R.flow (-a) n))
        (f : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.FunctionLimit (fun i => (X i).potential ((X i).T - a)) id f ∧
        (∫⁻ z, badRowSliceDensity n a f z
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
            (MetricFlow.SliceManifold R.flow (-a) n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n)) ≠ ⊤ ∧
        (∀ κ : ℕ → ℕ, StrictMono κ → ∀ z,
          LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C (s ∘ ψ ∘ κ)
            (fun _ => -a) (fun k => L.chart (κ k) z) (sliceManifoldInclusion R.flow (-a) n z)) ∧
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ k, (X (φ (s (ψ (κ k))))).M)
          (z : MetricFlow.SliceManifold R.flow (-a) n),
          LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C (s ∘ ψ ∘ κ)
            (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z) →
          ∃ zs : ℕ → MetricFlow.SliceManifold R.flow (-a) n, Tendsto zs atTop (𝓝 z) ∧
            ∀ᶠ k in atTop, zs k ∈ L.domain (κ k) ∧ x k = L.chart (κ k) (zs k)

/-- The whole-sequence bad-row slice convergence gives the subsequential one (`ψ = id`). -/
theorem codimTwoBadRowSliceConvergenceAlong_of_whole {n : ℕ}
    (h : CodimTwoBadRowSliceConvergenceStatement.{u} E n) :
    CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha s hs
  obtain ⟨L, f, hf, hv, -, hfwd, hback⟩ := h hdim Y X htol φ R C hRC a ha
  exact ⟨id, strictMono_id, L.subseq hs, f, hf.comp hs, hv,
    fun κ hκ z => hfwd (s ∘ κ) (hs.comp hκ) z,
    fun κ hκ x z hc => hback (s ∘ κ) (hs.comp hκ) x z hc⟩

/-- **The `eq_tdrrm_q_bound` target over the subsequential bad-row children and the Claim.** -/
theorem codimTwoRegularSliceTdrrmAtAge_of_along {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hne : CodimTwoBadRowRegularSliceNonemptyStatement.{u} E n)
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoRegularSliceTdrrmAtAgeStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  have hσ := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  obtain ⟨ψ, hψ, L, f, hf, hv, hfwd, hback⟩ := hconv hdim Y X htol φ R C hRC a ha s hs
  have hsψ : StrictMono (s ∘ ψ) := hs.comp hψ
  have hQ := codimTwoTdrrmQBound_of_workingAssumption hClaim workingAssumptionOne
  have hN := hne hdim Y X htol φ R C hRC a ha
  refine ⟨ψ, hψ, MetricFlow.SliceManifold R.flow (-a) n, inferInstance,
    inferInstance, inferInstance, inferInstance, hσ,
    MetricFlow.SliceManifold.metric R.flow (-a) n, L, hN, fun ρ hρ => ?_,
    fun χ hχ yinf q hy hq => ⟨?_, ?_⟩⟩
  · -- capture
    obtain ⟨K₀, hK₀, hK₀c⟩ := hcpt hdim Y X htol φ R C hRC a ha ρ hρ
    exact exists_compact_eventually_subset_image (M := fun i => (X (φ (s (ψ i)))).M)
      (fun i => {x | ENNReal.ofReal ρ ≤
          curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
        (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹}) L.chart
      (fun κ x z => LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C
        (s ∘ ψ ∘ κ) (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z)) K₀ hK₀
      (fun κ hκ x hx => hK₀c (s ∘ ψ ∘ κ) (hsψ.comp hκ) x hx)
      (fun κ hκ x z h => by
        obtain ⟨zs, hzs, hev⟩ := hback κ hκ x z h
        exact ⟨zs, hzs, hev.mono fun _ h => h.2⟩)
  · -- the Claim
    exact hQ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha (s ∘ ψ) hsψ L
      (hfwd id strictMono_id) χ hχ yinf q hy hq
  · -- finite volume
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha.1).ne'
    have hlimW : ∀ z, Tendsto (fun i => (X (φ (s (ψ (χ i))))).unitEntropy) atTop
        (𝓝 (f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a))) := by
      intro z
      have h1 : Tendsto (fun i => (X (φ (s (ψ (χ i))))).potential
          ((X (φ (s (ψ (χ i))))).T - a) (L.chart (χ i) z)) atTop (𝓝 (f z)) :=
        (hf.tendsto_apply z).comp hχ.tendsto_atTop
      have h2 := hq.tendsto_apply z
      have h3 : ∀ j, Tendsto (fun i => y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z)) atTop (𝓝 (yinf j z)) := fun j =>
        (show L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) from
          ⟨hy.1 j, hy.2 j⟩).tendsto_apply z
      have h5 : Tendsto (fun i => ∑ j, y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z) ^ 2) atTop (𝓝 (∑ j, yinf j z ^ 2)) :=
        tendsto_finsetSum _ fun j _ => (h3 j).pow 2
      have h4 := h1.sub ((h2.add h5).div_const (4 * a))
      have key : ∀ p r S W : ℝ, r = 4 * a * (p - W) - S → p - (r + S) / (4 * a) = W := by
        intro p r S W h
        rw [h]
        field_simp
        ring
      exact h4.congr fun i => key _ _ _ _ (CodimTwoBadRowGen.toLimitRow_radial_neg _ _ a _)
    obtain ⟨z₀⟩ := hN
    set w := f z₀ - (q z₀ + ∑ j, yinf j z₀ ^ 2) / (4 * a)
    have hw : ∀ z, f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a) = w := fun z =>
      tendsto_nhds_unique (hlimW z) (hlimW z₀)
    have hP : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by have := ha.1; positivity) _
    have hpt : ∀ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)))) =
        ENNReal.ofReal (Real.exp w * (4 * Real.pi * a) ^ ((n : ℝ) / 2)) *
          badRowSliceDensity n a f z := by
      intro z
      rw [badRowSliceDensity, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have harg : -((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)) = w + -f z := by
        rw [← hw z]
        field_simp
        ring
      rw [harg, Real.exp_add]
      field_simp [hP.ne']
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv

/-- **The `eq_tdrrm_q_bound` target over the bad-row children and the Claim.** -/
theorem codimTwoRegularSliceTdrrmAtAge_of_children {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hne : CodimTwoBadRowRegularSliceNonemptyStatement.{u} E n)
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoRegularSliceTdrrmAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceTdrrmAtAge_of_along (codimTwoBadRowSliceConvergenceAlong_of_whole hconv)
    hcpt hne hClaim

/-- **The leaf `CodimTwoRegularSliceConeDataAtAgeStatementGen` over the bad-row children and the
Claim `eq_tdrrm_q_bound`.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_badRow {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hne : CodimTwoBadRowRegularSliceNonemptyStatement.{u} E n)
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tdrrm
    (codimTwoRegularSliceTdrrmAtAge_of_children hconv hcpt hne hClaim)

end RicciFlow.Bamler.Structure
