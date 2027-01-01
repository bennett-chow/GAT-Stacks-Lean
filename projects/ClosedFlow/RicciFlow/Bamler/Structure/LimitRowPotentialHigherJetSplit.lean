/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowPotentialJetOnCompactSplit

/-! # The `|∇f|²` and `Δf` atom jets over one shared chart three-jet of the kernel (job J450)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`:
`density_joint`, `joint_metric`, `time_vector`, `density_lower`).

Targets: (KJ-g) `LimitRowGradSqJetOnCompactStatement` and (KJ-Δ)
`LimitRowLaplacianJetOnCompactStatement` (`LimitRowPotentialJetOnCompactSplit.lean`, J443).

Form of the atom jet. `LimitRowAtomJetAt` is intrinsic: value, `∂_u` at fixed `x`, global `C¹`
in space, and `mvfderiv` in the norm of `g(T + σ)`; no chart enters it. The charts enter only in
the children, as in the proved order-one kernel jet (`limitRowKernelJetOnCompact`) and the proved
metric `C³` bound (`limitRowScalarChartGramC3Bound`): through the space-time reads
`Ψ_k = lrstRead (D.map k) p_k c c'` over a coordinate ball `B̄(w, ε)`, `B(w, 2ε) ⊆` the chart
region of `ℛ*`.

Proved here:

* `limitRowSliceAtomJetOnCompact_of_chartBall` (generic, any atom): the jet bound on compacta of
  `ℛ*` from the jet bound on coordinate balls (`LimitRowAtomJetChartBallStatement`), by the
  localization of `limitRowKernelJetOnCompact_of_children` (`limitRowKernelJet_of_local`);
* `limitRowAtomJetChartBall_of_kernelC3` (generic): the ball statement of an atom over the shared
  kernel three-jet (KJ-3) and the atom's chart algebra child;
* `limitRowGradSqJetOnCompact_of_children`, `limitRowLaplacianJetOnCompact_of_children`: (KJ-g),
  (KJ-Δ) over (KJ-3) and (KJ-g′), (KJ-Δ′);
* `weakBckwdsDevRowLocalJetBoundC3'_of_kernelC3Children`: the hDevWA shared child (J) over
  (KJ-3), (KJ-g′), (KJ-Δ′);
* (KJ-3) `limitRowKernelChartC3Bound`, **unconditional**: the space-time chart read of the pole
  kernel is eventually `C^∞` on `B̄(w, ε)` with uniform `C⁰`–`C³` bounds
  (`LimitRowKernelChartC3BoundStatement`, the kernel twin of `limitRowScalarChartGramC3Bound`);
* `weakBckwdsDevRowLocalJetBoundC3'_of_chartAlgebra`: hDevWA (J) over (KJ-g′), (KJ-Δ′) alone.

Open children (named `Prop`s here):

* (KJ-g′) `LimitRowGradSqChartAlgebraStatement` and (KJ-Δ′) `LimitRowLaplacianChartAlgebraStatement`
  (instances of `LimitRowAtomChartAlgebraStatement`): on a ball, the (KJ-3) bound gives the atom
  jet bound, using the proved metric `C³` bound, `chartLower`, `chartField` and `density_lower`.

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`Thm214Nash`, `hBoot`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chart read of the pole kernel -/

open scoped Classical in
/-- **The space-time chart read of the pole kernel** of a row along a space-time map `ψ`:
`Φ(σ, z) = K(p, T; ψ(c(c'⁻¹ z, σ)), T + σ)`, set to `0` off the chart times. For `ψ = D.map k`
this is the read whose `C^∞` convergence is `density_joint`. -/
def lrphKernelRead {Y : ℝ} (Z₀ : LimitRow.{u} E Y) {I : Set ℝ} {F : MetricFlow.{u} I}
    (ψ : F.SpaceTime → Z₀.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => if h : q.1 ∈ c.times then
    Z₀.K Z₀.p Z₀.T (lrstSliceRead ψ c c' q.1 h q.2) (Z₀.T + q.1) else 0

section Glued

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The eventual uniform `C³` bound of the kernel reads on a set `S` of chart coordinates**:
there is `B` with, eventually in `k`, at every `q ∈ S`, the read `Φ_k = lrphKernelRead` along
`D.map k` is `C^∞` at `q` and `|Φ_k q| + ‖DΦ_k q‖ + ‖D²Φ_k q‖ + ‖D³Φ_k q‖ ≤ B`. -/
def LimitRowKernelChartC3On (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (S : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))) : Prop :=
  ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ S,
    ContDiffAt ℝ ∞ (lrphKernelRead (Z (φ k)) (D.map k) c c') q ∧
      ‖lrphKernelRead (Z (φ k)) (D.map k) c c' q‖ +
          ‖iteratedFDeriv ℝ 1 (lrphKernelRead (Z (φ k)) (D.map k) c c') q‖ +
          ‖iteratedFDeriv ℝ 2 (lrphKernelRead (Z (φ k)) (D.map k) c c') q‖ +
          ‖iteratedFDeriv ℝ 3 (lrphKernelRead (Z (φ k)) (D.map k) c c') q‖ ≤ B

end Glued

/-! ## The atom jet on a coordinate ball, and the localization -/

variable (E) in
/-- **Generic: the jet bound of one atom on a coordinate ball of `ℛ*`.** For glued maps `D`
along the whole sequence, a regular chart `c`, an atlas chart `c'` and a ball `B(w, 2ε)` in the
chart region of `ℛ*`, there is `B` with, eventually in `k`, the atom jet bound
`LimitRowAtomJetAt` at `D.map k θ` and slab time `t(θ)` for every chart point
`θ = c(c'⁻¹ z, σ)`, `(σ, z) ∈ B̄(w, ε)`. -/
def LimitRowAtomJetChartBallStatement
    (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowAtomJetAt (Z (φ k)) (atom Y (Z (φ k)))
        (D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)))
        ((c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)).time : ℝ) B

/-- **The atom jet on compacta of `ℛ*` from the atom jet on coordinate balls** (any atom). The
proof is the localization of `limitRowKernelJetOnCompact_of_children`. -/
theorem limitRowSliceAtomJetOnCompact_of_chartBall
    (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ)
    (hB : LimitRowAtomJetChartBallStatement.{u} E atom) :
    LimitRowSliceAtomJetOnCompactStatement.{u} E atom := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D Q hQc hQs
  have hR : R.times = Iic 0 := hZ.2.1
  have hSo := isOpen_limitRowStar hR hS hI hIn hcompat
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hR]
    exact Iic_mem_nhds ht
  obtain ⟨B₀, hB₀⟩ := limitRowKernelJet_of_local hQc
    (P := fun k θ B => LimitRowAtomJetAt (Z (φ k)) (atom Y (Z (φ k))) (D.map k θ)
      (θ.time : ℝ) B)
    (fun _ _ _ _ hBB' h => LimitRowAtomJetAt.mono h hBB') fun θ hθ => by
      have hθs := hQs hθ
      have hθ0 : (θ.time : ℝ) < 0 := by
        obtain ⟨hsw, -⟩ := hθs
        exact hsw.2
      obtain ⟨c, y, hs, hint, hcy⟩ := MetricFlow.exists_regularChart_interior
        (D.star_subset_regular hθs) (hkey _ hθ0)
      have hc' : chartAt (EuclideanSpace ℝ (Fin c.dim)) y ∈
          atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ y
      set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) y with hc'def
      have hy : y ∈ c'.source := mem_chart_source _ y
      have hwreg : ((θ.time : ℝ), c' y) ∈
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
        refine ⟨hint, c'.map_source hy, fun h => ?_⟩
        change c.toSpaceTime (c'.symm (c' y), ⟨(θ.time : ℝ), h⟩) ∈
          limitRowStar Z φ R C M a hI hIn hcompat
        rw [c'.left_inv hy, show c.toSpaceTime (y, ⟨(θ.time : ℝ), h⟩) = θ from hcy]
        exact hθs
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_lrstChartRegion₀ c c' hSo) _ hwreg
      have hball : Metric.ball ((θ.time : ℝ), c' y) (2 * (r / 2)) ⊆
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
        rwa [show 2 * (r / 2) = r by ring]
      obtain ⟨B, hB'⟩ := hB Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' _ (r / 2)
        (half_pos hr) hball
      set S : Set (c.Carrier × c.times) := (c'.source ×ˢ univ) ∩
        (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1)) ⁻¹'
          Metric.ball ((θ.time : ℝ), c' y) (r / 2) with hSdef
      have hSopen : IsOpen S := by
        have hcont : ContinuousOn (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1))
            (c'.source ×ˢ univ) :=
          (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
            (c'.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1)
        exact hcont.isOpen_inter_preimage (c'.open_source.prod isOpen_univ) Metric.isOpen_ball
      have hθS : (y, (⟨θ.time, hs⟩ : c.times)) ∈ S :=
        ⟨⟨hy, mem_univ _⟩, Metric.mem_ball_self (half_pos hr)⟩
      refine ⟨c.toSpaceTime '' S,
        (c.isOpenEmbedding_toSpaceTime.isOpenMap S hSopen).mem_nhds ⟨_, hθS, hcy⟩, B, ?_⟩
      filter_upwards [hB'] with k hk
      rintro _ ⟨⟨y', τ⟩, ⟨⟨hy', -⟩, hτ⟩, rfl⟩
      have h := hk ((τ : ℝ), c' y') (Metric.ball_subset_closedBall hτ) τ.2
      simp only [c'.left_inv hy'] at h
      exact h
  exact ⟨B₀, hB₀⟩

/-! ## The shared child (KJ-3) and the two chart algebra children -/

variable (E) in
/-- **(KJ-3): the kernel reads are eventually `C^∞` with uniform `C³` bounds** on `B̄(w, ε)`
(proved below: `limitRowKernelChartC3Bound`). Setting of `LimitRowAtomJetChartBallStatement`;
`Φ_k = lrphKernelRead (Z (φ k)) (D.map k) c c'`, the read of `density_joint`.

*Why true (route; the kernel twin of `limitRowScalarChartGramC3Bound`, 90-150 lines).*
`B̄(w, 3ε/2) ⊆ B(w, 2ε)` is a compact subset of `lrstChartRegion₀ c c' ℛ*`; by `D.exhausts` its
chart image lies in `D.domain k` for `k ≥ k₀`, so `B(w, 3ε/2) ⊆ lrstChartRegion₀ c c'
(D.domain k)`, where the read `Ψ_k` is jointly smooth (`lrhcgD_region_setup`) and
`T_k + σ` lies in the open smooth slab before the pole time (`k ≥ M`, `σ < 0`), so `Φ_k` is
`C^∞` there (`KernelSmoothOn.contMDiffOn_fixed_pole` composed with `(σ, z) ↦ (T + σ, Ψ_k(σ, z))`).
The limit read `lrstChartFun c D.densityLimit` is `C^∞` on `B(w, 3ε/2)`
(`densityLimit_eq_of_mem_star`, `isConjugateHeatOn_regularPartConjugateDensity`, as in
`limitRowKernelJet_chartBall`). `D.density_joint` and `lrsgc_eventually_iteratedFDeriv_bound`
at `r = 0, 1, 2, 3` give the four uniform bounds (`norm_iteratedFDeriv_zero` for `r = 0`).

*Refute check.* Flat static rows with `D` the identity read: `Φ_k` is the Gaussian
`(4π(-σ))^{-n/2} e^{-|z|²/(4(-σ))}`, smooth with bounded derivatives on compact sets of
`σ ≤ -δ < 0`. -/
def LimitRowKernelChartC3BoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    LimitRowKernelChartC3On D c c' (Metric.closedBall w ε)

variable (E) in
/-- **Generic chart algebra child for one atom**: in the setting of
`LimitRowAtomJetChartBallStatement`, the (KJ-3) bound on `B̄(w, ε)` gives the atom jet bound on
`B̄(w, ε)`. -/
def LimitRowAtomChartAlgebraStatement
    (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    LimitRowKernelChartC3On D c c' (Metric.closedBall w ε) →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowAtomJetAt (Z (φ k)) (atom Y (Z (φ k)))
        (D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)))
        ((c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)).time : ℝ) B

variable (E) in
/-- **Child (KJ-g′): the `|∇f|²` chart algebra.** On a coordinate ball, the (KJ-3) bound of the
kernel reads gives the `|∇f|²` atom jet bound.

*Why true (route).* Fix `k` large and `q ∈ B̄(w, ε)`; write `Ψ = Ψ_k`, `Φ = Φ_k`,
`G = lrsChartGram g_k T_k Ψ` (proved `C^∞` with uniform `C³` bounds:
`limitRowScalarChartGramC3Bound`; `G ≥ λ` by `D.chartLower`). In the slice chart `Ψ(σ, ·)` of
`g(T + σ)`, the read `A(σ, z) = |∇f|²(Ψ(σ, z), σ)` equals `G^{ij} ∂_i F ∂_j F` with
`F = -log Φ - (n/2) log(4π(-σ))`; `Φ ≥ c₀ > 0` near `q` (`D.density_lower`), `σ ≤ -δ < 0`.
So `|A(q)| + ‖DA(q)‖` is bounded by a polynomial in `‖Φ‖_{C²}`, `‖G‖_{C¹}`, `λ⁻¹`, `c₀⁻¹`,
`δ⁻¹` (only `C²` of `Φ` is needed here). Transfer as in `limitRowKernelJet_chartBall`:
`∂_u a(x, ·) = DA(q)(1, X)` with the chart field `X` of `D.chartField` (`dΨ(1, X) = 0`,
`|X| ≤ 1`), and `|d_x a(v)| ≤ ‖DA(q)‖ λ^{-1/2} |v|_g` by coercivity; `C¹` in space is
`normGradSqFun_contMDiff` with `kernelPotential_contMDiff`.

*Refute check.* Flat static rows, Gaussian pole: `|∇f|² = |x|²/(4τ²)` with `τ = -σ ≥ δ`, its
`τ`-derivative `-|x|²/(2τ³)` and differential `x/(2τ²)` are bounded on the ball. -/
def LimitRowGradSqChartAlgebraStatement : Prop :=
  LimitRowAtomChartAlgebraStatement.{u} E sliceJetGradSqAtom

variable (E) in
/-- **Child (KJ-Δ′): the `Δf` chart algebra.** On a coordinate ball, the (KJ-3) bound of the
kernel reads gives the `Δf` atom jet bound.

*Why true (route).* As (KJ-g′), with `A(σ, z) = Δf(Ψ(σ, z), σ) = G^{ij}(∂_i∂_j F - Γ^l_{ij}
∂_l F)`, `Γ` from `G`, `DG`; `DA(q)` needs `D³Φ`, `D²G` (both bounded: (KJ-3) and
`limitRowScalarChartGramC3Bound`), and `Φ ≥ c₀`. `C¹` in space is
`contMDiff_laplacian_leviCivita` with `kernelPotential_contMDiff`.

*Refute check.* Flat static rows, Gaussian pole: `Δf = n/(2τ)`, `τ = -σ ≥ δ`; its
`τ`-derivative `-n/(2τ²)` is bounded and its differential is `0`. -/
def LimitRowLaplacianChartAlgebraStatement : Prop :=
  LimitRowAtomChartAlgebraStatement.{u} E sliceJetLaplacianAtom

/-! ## The glue -/

/-- **The ball jet bound of an atom over (KJ-3) and the atom's chart algebra child.** -/
theorem limitRowAtomJetChartBall_of_kernelC3
    (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ)
    (h3 : LimitRowKernelChartC3BoundStatement.{u} E)
    (halg : LimitRowAtomChartAlgebraStatement.{u} E atom) :
    LimitRowAtomJetChartBallStatement.{u} E atom := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  exact halg Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
    (h3 Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball)

/-- **(KJ-g) over (KJ-3) and (KJ-g′).** -/
theorem limitRowGradSqJetOnCompact_of_children
    (h3 : LimitRowKernelChartC3BoundStatement.{u} E)
    (hg : LimitRowGradSqChartAlgebraStatement.{u} E) :
    LimitRowGradSqJetOnCompactStatement.{u} E :=
  limitRowSliceAtomJetOnCompact_of_chartBall sliceJetGradSqAtom
    (limitRowAtomJetChartBall_of_kernelC3 sliceJetGradSqAtom h3 hg)

/-- **(KJ-Δ) over (KJ-3) and (KJ-Δ′).** -/
theorem limitRowLaplacianJetOnCompact_of_children
    (h3 : LimitRowKernelChartC3BoundStatement.{u} E)
    (hl : LimitRowLaplacianChartAlgebraStatement.{u} E) :
    LimitRowLaplacianJetOnCompactStatement.{u} E :=
  limitRowSliceAtomJetOnCompact_of_chartBall sliceJetLaplacianAtom
    (limitRowAtomJetChartBall_of_kernelC3 sliceJetLaplacianAtom h3 hl)

/-- **hDevWA (J) over (KJ-3), (KJ-g′) and (KJ-Δ′).** -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_kernelC3Children
    (h3 : LimitRowKernelChartC3BoundStatement.{u} E)
    (hg : LimitRowGradSqChartAlgebraStatement.{u} E)
    (hl : LimitRowLaplacianChartAlgebraStatement.{u} E) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_atomChildren
    (limitRowGradSqJetOnCompact_of_children h3 hg)
    (limitRowLaplacianJetOnCompact_of_children h3 hl)

/-! ## (KJ-3) is proved -/

/-- **(KJ-3) holds**: the kernel reads are eventually `C^∞` with uniform `C⁰`–`C³` bounds on
`B̄(w, ε)`. As `limitRowScalarChartGramC3Bound`: `D.exhausts` puts the chart image of
`B̄(w, 3ε/2)` into `D.domain k` for `k ≥ k₀`, where the reads are `C^∞`
(`lrhcgD_region_setup`, `contMDiffOn_fixed_pole`); the limit read is `C^∞` on `B(w, 3ε/2)`
(as in `limitRowKernelJet_chartBall`); `D.density_joint` with
`lrsgc_eventually_iteratedFDeriv_bound` gives the bounds. -/
theorem limitRowKernelChartC3Bound : LimitRowKernelChartC3BoundStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hR : R.times = Iic 0 := hZ.2.1
  set O : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.ball w (3 * ε / 2) with hO
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hOK : O ⊆ Kb := Metric.ball_subset_closedBall
  have hO2 : O ⊆ Metric.ball w (2 * ε) := Metric.ball_subset_ball (by linarith)
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  set Lr := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKbs hq)).2.2
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (D.exhausts Lr hLrc hLrs)
  set k₀ := max k₁ M with hk₀
  have hreg : ∀ k, k₀ ≤ k → ∀ q ∈ Kb, q ∈ lrstChartRegion₀ c c' (D.domain k) :=
    fun k hk q hq => (mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKbs hq).1, (hKbs hq).2.1,
      hk₁ k ((le_max_left _ _).trans hk) ⟨q, hq, rfl⟩⟩
  have hst : ∀ k, k₀ ≤ k → (Z (φ k)).shiftStart < a := fun k hk => by
    have h := hlt (k - M)
    rwa [Nat.sub_add_cancel ((le_max_right _ _).trans hk)] at h
  -- the row reads are `C^∞` on the chart region over `D.domain k`
  have hrow : ∀ k, k₀ ≤ k → ∀ q ∈ Kb,
      ContDiffAt ℝ ∞ (lrphKernelRead (Z (φ k)) (D.map k) c c') q := by
    intro k hk q hq
    obtain ⟨hΨ, htime⟩ :=
      lrhcgD_region_setup D.toPrimeOfId.toMaps c hc' k (hst k hk) (hreg k hk q hq)
    have hKs : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun s : ℝ × (Z (φ k)).M => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T s.2 s.1)
        ((Z (φ k)).T + q.1, lrstRead (D.map k) (Z (φ k)).p c c' q) :=
      ((Z (φ k)).heatKernel.smooth.contMDiffOn_fixed_pole le_rfl (Z (φ k)).p).contMDiffAt
        (prod_mem_nhds (Ico_mem_nhds htime.1 htime.2) univ_mem)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          ((Z (φ k)).T + q'.1, lrstRead (D.map k) (Z (φ k)).p c c' q')) q :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt.prodMk hΨ
    have h2 := contMDiffAt_iff_contDiffAt.1 (hKs.comp q h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds (hKbs hq).1]
      with q' hq'
    have h1 : q'.1 ∈ c.times := interior_subset hq'
    simp only [lrphKernelRead, lrstRead, h1, ↓reduceDIte, Function.comp_apply]
  -- the limit read is `C^∞` on `O`
  have htw : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ interior c.times ∧ s ∈ Ioo a 0 := by
    intro s hs
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs (by linarith)
    have hr := hball hb
    refine ⟨hr.1, ?_⟩
    obtain ⟨hsw, -⟩ := hr.2.2 (interior_subset hr.1)
    exact hsw
  have hOt : ∀ q ∈ O, q.1 ∈ Ioo (w.1 - 3 * ε / 2) (w.1 + 3 * ε / 2) := by
    intro q hq
    have h1 := Metric.mem_ball.1 hq
    rw [Prod.dist_eq] at h1
    have h2 := (le_max_left _ _).trans_lt h1
    rw [Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hopen : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ c.openTimes := fun s hs =>
    ⟨interior_subset (htw s hs).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (htw s hs).1)⟩
  have hJr : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ R.times ∩ Iio 0 := fun s hs =>
    ⟨by rw [hR]; exact (htw s hs).2.2.le, (htw s hs).2.2⟩
  have e1 : |(w.1 - 3 * ε / 2) - w.1| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have e2 : |(w.1 + 3 * ε / 2) - w.1| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have e3 : |(w.1 + 7 * ε / 4) - w.1| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) c
    (w.1 - 3 * ε / 2) (w.1 + 3 * ε / 2) (hJr _ e1) (hopen _ e1) (hJr _ e2) (hopen _ e2)
    ⟨w.1 + 7 * ε / 4, hJr _ e3, hopen _ e3, by linarith⟩ (by linarith)
  have hsymm : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hG₀ : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2)) O := by
    have hk : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim))
        (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2)) O :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => (hball (hO2 hq)).2.1)
    have h2 := hheat.jointSmooth.comp hk fun q hq => ⟨hOt q hq, mem_univ _⟩
    exact contMDiffOn_iff_contDiffOn.1 h2
  set Φinf : ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
    fun q => lrstChartFun c D.densityLimit q.1 (c'.symm q.2) with hΦinf
  have hid : ∀ q ∈ O, Φinf q = lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2) := by
    intro q hq
    have hreg := hball (hO2 hq)
    have h1 : q.1 ∈ c.times := interior_subset hreg.1
    simp only [hΦinf, lrstChartFun, h1, ↓reduceDIte]
    exact D.densityLimit_eq_of_mem_star hlim hZ hlt hS strictMono_id (hreg.2.2 h1)
  have hΦs : ContDiffOn ℝ ∞ Φinf O := hG₀.congr hid
  -- the reads, replaced by the limit read before `k₀`
  set G : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ := fun k =>
    if k₀ ≤ k then lrphKernelRead (Z (φ k)) (D.map k) c c' else Φinf with hG
  have hGpos : ∀ k, k₀ ≤ k → G k = lrphKernelRead (Z (φ k)) (D.map k) c c' :=
    fun k hk => ite_eq_left hk
  have hGc : ∀ k, ContDiffOn ℝ ∞ (G k) O := by
    intro k
    by_cases hk : k₀ ≤ k
    · rw [hGpos k hk]
      exact fun q hq => (hrow k hk q (hOK hq)).contDiffWithinAt
    · have h : G k = Φinf := ite_eq_right hk
      rw [h]
      exact hΦs
  have hconv : MapCInfConvergenceOnCompacts O G Φinf := by
    refine MapCInfConvergenceOnCompacts.congr_eventually
      (fun K hK hKU p => D.density_joint c c' hc' K hK (hKU.trans (hOK.trans hKbs)) p)
      Metric.isOpen_ball ?_ fun _ _ => rfl
    filter_upwards [eventually_ge_atTop k₀] with k hk x _
    rw [hGpos k hk]
    rfl
  have hK : Metric.closedBall w ε ⊆ O := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨B₀, hB₀⟩ := lrsgc_eventually_iteratedFDeriv_bound Metric.isOpen_ball
    (isCompact_closedBall w ε) hK hconv hGc hΦs 0
  obtain ⟨B₁, hB₁⟩ := lrsgc_eventually_iteratedFDeriv_bound Metric.isOpen_ball
    (isCompact_closedBall w ε) hK hconv hGc hΦs 1
  obtain ⟨B₂, hB₂⟩ := lrsgc_eventually_iteratedFDeriv_bound Metric.isOpen_ball
    (isCompact_closedBall w ε) hK hconv hGc hΦs 2
  obtain ⟨B₃, hB₃⟩ := lrsgc_eventually_iteratedFDeriv_bound Metric.isOpen_ball
    (isCompact_closedBall w ε) hK hconv hGc hΦs 3
  refine ⟨B₀ + B₁ + B₂ + B₃, ?_⟩
  filter_upwards [hB₀, hB₁, hB₂, hB₃, eventually_ge_atTop k₀] with k h0 h1 h2 h3 hk q hq
  rw [hGpos k hk] at h0 h1 h2 h3
  refine ⟨hrow k hk q (hOK (hK hq)), ?_⟩
  have e0 := h0 q hq
  rw [norm_iteratedFDeriv_zero] at e0
  linarith [h1 q hq, h2 q hq, h3 q hq]

/-- **(KJ-g) over (KJ-g′) alone.** -/
theorem limitRowGradSqJetOnCompact_of_algebra
    (hg : LimitRowGradSqChartAlgebraStatement.{u} E) :
    LimitRowGradSqJetOnCompactStatement.{u} E :=
  limitRowGradSqJetOnCompact_of_children limitRowKernelChartC3Bound hg

/-- **(KJ-Δ) over (KJ-Δ′) alone.** -/
theorem limitRowLaplacianJetOnCompact_of_algebra
    (hl : LimitRowLaplacianChartAlgebraStatement.{u} E) :
    LimitRowLaplacianJetOnCompactStatement.{u} E :=
  limitRowLaplacianJetOnCompact_of_children limitRowKernelChartC3Bound hl

/-- **hDevWA (J) over (KJ-g′) and (KJ-Δ′) alone.** -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_chartAlgebra
    (hg : LimitRowGradSqChartAlgebraStatement.{u} E)
    (hl : LimitRowLaplacianChartAlgebraStatement.{u} E) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_kernelC3Children limitRowKernelChartC3Bound hg hl

end RicciFlow.Bamler.Structure
