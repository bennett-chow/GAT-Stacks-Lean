/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationTimewiseConvergenceProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergence

/-! # (TW-a), (TW-b) and the shared Kantorovich–Rubinstein step (job J672)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`
(line 7200, "the convergence … is time-wise at time `t*`"); Bamler II (arXiv 2008.09298v2)
Claim 9.23.1 (proved: `Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`).

* (KR) `tendsto_integral_comp_of_eventually_wassersteinOnePrimal_lt` (proved, generic): if
  eventually the measures are probabilities, the maps measurable, and the primal `W₁` distance
  of the images in a common metric space is eventually below every `ε > 0`, then every bounded
  `1`-Lipschitz test converges. The easy half of Kantorovich–Rubinstein
  (`abs_integral_comp_sub_le_mul_wassersteinOnePrimal`). (TW-c) reuses it.
* (TW-a) `weakBckwdsDevTimewiseRowMapDist` (proved): eventually `s` is an embedded time of the
  row, the row map is the correspondence isometry after the slab point, and the slab slice
  distance is `riemannianEDistOf (g (Tₖ + s))`.
* (TW-b) `weakBckwdsDevTimewiseKernelConvergence_of_children` (proved glue) over three named
  children: eventual probability of the row kernels (TW-b-P), eventual measurability of the
  row maps (TW-b-M), and eventual `W₁` smallness of the embedded kernels (TW-b-W, the kernel
  bridge plus Claim 9.23.1).

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
any spine box, `d_s|ℛ = d_g` or time-shift invariance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology BoundedContinuousFunction
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (KR) The shared Kantorovich–Rubinstein step -/

/-- **(KR) Eventual primal `W₁` smallness gives convergence of bounded `1`-Lipschitz tests.**
Measures `μ i` on spaces `X i` (eventually probabilities) are carried into a common metric
space `Z` by maps `φ i` (eventually measurable); `ν` is carried by a measurable `ψ`. If for every
`ε > 0` the primal transport distance of the images is eventually below `ε`, then
`∫ F ∘ φ i dμ i → ∫ F ∘ ψ dν` for every bounded `1`-Lipschitz `F`. -/
theorem tendsto_integral_comp_of_eventually_wassersteinOnePrimal_lt {ι : Type*}
    {l : Filter ι} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {Y Z : Type*}
    [MeasurableSpace Y] [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ∀ i, Measure (X i)) (ν : ProbabilityMeasure Y) (φ : ∀ i, X i → Z) {ψ : Y → Z}
    (hψ : Measurable ψ) (hP : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (hφ : ∀ᶠ i in l, Measurable (φ i))
    (hW : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ hPi : IsProbabilityMeasure (μ i),
      wassersteinOnePrimal
          (MeasureTheory.ProbabilityMeasure.map (⟨μ i, hPi⟩ : ProbabilityMeasure (X i)) (φ i))
          (ν.map ψ) < ENNReal.ofReal ε)
    {F : Z → ℝ} (hF : LipschitzWith 1 F) (hFb : ∃ C, ∀ z, |F z| ≤ C) :
    Tendsto (fun i => ∫ x, F (φ i x) ∂μ i) l (𝓝 (∫ y, F (ψ y) ∂(ν : Measure Y))) := by
  obtain ⟨C, hC⟩ := hFb
  let f : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F, hF.continuous⟩ (2 * C)
    fun x y => by
      change dist (F x) (F y) ≤ 2 * C
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hC x, hC y])
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hP, hφ, hW ε hε] with i hPi hφi hWi
  have key := abs_integral_comp_sub_le_mul_wassersteinOnePrimal
    (⟨μ i, hPi⟩ : ProbabilityMeasure (X i)) ν hφi hψ f (K := 1) hF
  rw [ENNReal.coe_one, one_mul] at key
  rw [Real.dist_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (key.trans_lt (hWi hPi))

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The row map at an embedded time -/

/-- At an embedded time `s < 0` of row `j`, the row map is the correspondence embedding of the
slab point. -/
theorem limitRowTimewiseMap_of_mem [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) {s : ℝ} (hs : s ∈ Iic (0 : ℝ)) (z₀ : C.Space ⟨s, hs⟩) {j : ℕ}
    (hj : s ∈ C.times (some j)) (hs0 : s < 0) (w : (Z (φ j)).M) :
    limitRowTimewiseMap C s hs z₀ j w =
      C.embedding (some j) ⟨s, hj⟩
        ((Z (φ j)).slabPointAt ⟨s, C.subset_domain (some j) hj⟩ hs0 w).point := by
  unfold limitRowTimewiseMap
  rw [dite_eq_left ⟨hj, hs0⟩]

/-- The distance of two slab points at a slab time `τ` is the row distance at `T + τ`. -/
theorem LimitRow.edist_slabPointAt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (τ : Icc Z.shiftStart 0) (hτ : (τ : ℝ) < 0) (a b : Z.M) :
    edist (Z.slabPointAt τ hτ a).point (Z.slabPointAt τ hτ b).point =
      riemannianEDistOf (Z.S.base.metric (Z.T + τ)) a b := by
  rw [← Z.shiftMetric_apply]
  rfl

/-! ## (TW-a) -/

/-- **(TW-a) proved: the row maps are eventually isometric for `d_{Tₖ + s}`.** -/
theorem weakBckwdsDevTimewiseRowMapDist :
    WeakBckwdsDevTimewiseRowMapDistStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw hnone z₀
  have hIcc : Icc (s : ℝ) s ⊆ ((none : Option ℕ).map κ).elim (Iic (0 : ℝ))
      (fun k => Icc (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ k)).shiftStart 0) := by
    intro x hx
    change x ∈ Iic (0 : ℝ)
    exact mem_Iic.2 (by linarith [hx.2, hqt.2])
  have hs0 : (s : ℝ) < 0 := by linarith [hqt.2]
  filter_upwards [(htw s s hIcc).2.1] with k hk
  have hsk : (s : ℝ) ∈ Cr.times (some (κ k)) :=
    (hk.2 ⟨mem_singleton _, le_rfl, le_rfl⟩).1
  intro a b
  rw [limitRowTimewiseMap_of_mem Cr _ _ hsk hs0, limitRowTimewiseMap_of_mem Cr _ _ hsk hs0]
  refine ((Cr.isometry_embedding _ _).dist_eq _ _).trans ?_
  refine (dist_edist _ _).trans ?_
  have he := LimitRow.edist_slabPointAt (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k)))
    ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ hs0 a b
  exact congrArg ENNReal.toReal he

/-! ## (TW-b): children -/

variable (E) in
/-- **Child (TW-b-P): eventually the row kernels are probabilities.**

*Why true.* `tₖ - Tₖ → qlim.time > s` and `Tₖ - kernelStart ≥ Dₖ → ∞`, so eventually
`kernelStart ≤ Tₖ + s < tₖ ≤ Tₖ`; the kernel contract of the row on its kernel slab
(`isEvolvingHeatKernelOn_kernelSlab`) gives total mass one (`KernelMeasure.lean`, the
`IsProbabilityMeasure (conjugateKernelMeasure …)` lemma under the contract). *Size:* 20–40. -/
def WeakBckwdsDevTimewiseKernelProbabilityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
  ∀ (s : Rl.times) (_hs : s ≤ qlim.time), (s : ℝ) < qlim.time → -132 ≤ (s : ℝ) →
    ConvergesWithinOnCompacts
      (fun o => limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl (o.map κ))
      (Cr.reindex (Option.map κ)) {(s : ℝ)} →
  ∀ (hnone : (s : ℝ) ∈ Cr.times none)
    (_z₀ : Cr.Space ⟨(s : ℝ), Cr.subset_ambient none hnone⟩),
    ∀ᶠ k in atTop, IsProbabilityMeasure (conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
          (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))

variable (E) in
/-- **Child (TW-b-M): eventually the row maps are measurable.**

*Why true.* Eventually `s` is an embedded time of row `κ k` (time-wise hypothesis) and `s < 0`,
so the map is the correspondence isometry (continuous) after `w ↦ slabPointAt w`, the identity
from the manifold topology of the row to its `d_{Tₖ + s}` metric topology inside the support
subtype; the Riemannian distance of a smooth metric induces the manifold topology, so it is
continuous, hence Borel measurable. *Size:* 30–60. -/
def WeakBckwdsDevTimewiseRowMapMeasurableStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
  ∀ (s : Rl.times) (_hs : s ≤ qlim.time), (s : ℝ) < qlim.time → -132 ≤ (s : ℝ) →
    ConvergesWithinOnCompacts
      (fun o => limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl (o.map κ))
      (Cr.reindex (Option.map κ)) {(s : ℝ)} →
  ∀ (hnone : (s : ℝ) ∈ Cr.times none)
    (z₀ : Cr.Space ⟨(s : ℝ), Cr.subset_ambient none hnone⟩),
    ∀ᶠ k in atTop, Measurable
      (limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone) z₀ (κ k))

variable (E) in
/-- **Child (TW-b-W): eventually the embedded kernels are `W₁`-close.**

*Why true.* (i) Bridge: eventually `tₖ - Tₖ` is a slab time of row `κ k`; the slab kernel from
the slab point over `qₖ` at `tₖ - Tₖ` to `s` maps under `Subtype.val` to the translated row kernel
(`ofConjugateHeatFlowSupport_map_kernel`), i.e. `conjugateKernelMeasure g K tₖ qₖ (Tₖ + s)`; so
its image under the row map is the embedded slab kernel. (ii) The window `Setting`
(`weakBckwdsDevSlabRows_selbrWindowSetting`, `Setting.subsequence`, time-wise set `{s}`) and the
proved Claim 9.23.1 (`Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`)
fed with `CentredLimitPointsConverge` and `s < qlim.time` give the `W₁` bound. *Size:* 100–170;
split (i) / (ii). -/
def WeakBckwdsDevTimewiseKernelW1Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), (s : ℝ) < qlim.time → -132 ≤ (s : ℝ) →
    ConvergesWithinOnCompacts
      (fun o => limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl (o.map κ))
      (Cr.reindex (Option.map κ)) {(s : ℝ)} →
  ∀ (hnone : (s : ℝ) ∈ Cr.times none)
    (z₀ : Cr.Space ⟨(s : ℝ), Cr.subset_ambient none hnone⟩),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ hPk : IsProbabilityMeasure (conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
          (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s)),
      wassersteinOnePrimal
          (MeasureTheory.ProbabilityMeasure.map
            (⟨_, hPk⟩ : ProbabilityMeasure (X (L.subsequence (ξ (κ₀ (κ k))))).data.M)
            (limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone) z₀ (κ k)))
          ((Rl.flow.kernelProbability s qlim.time hs qlim.point).map
            (Cr.embedding none ⟨(s : ℝ), hnone⟩)) < ENNReal.ofReal ε

/-! ## (TW-b-P) proved -/

/-- **(TW-b-P) proved.** Eventually `kernelStart ≤ Tₖ - 132 ≤ Tₖ + s < tₖ ≤ Tₖ`, and the kernel
contract of the row gives a probability. -/
theorem weakBckwdsDevTimewiseKernelProbability :
    WeakBckwdsDevTimewiseKernelProbabilityStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw hnone _z₀
  have hσ : StrictMono (fun k => L.subsequence (ξ (κ₀ (κ k)))) :=
    L.strictMono.comp (hξ.comp (hlim.1.comp hκ))
  have hDk : ∀ᶠ k in atTop, (132 : ℝ) ≤ D (L.subsequence (ξ (κ₀ (κ k)))) :=
    (hrows.window_tendsto.comp hσ.tendsto_atTop).eventually_ge_atTop 132
  filter_upwards [hDk, httend.eventually (lt_mem_nhds hslt)] with k hk hk'
  have hks := hrows.kernel_start (L.subsequence (ξ (κ₀ (κ k))))
  have htk := ht (L.subsequence (ξ (κ₀ (κ k))))
  exact (X (L.subsequence (ξ (κ₀ (κ k))))).isKernel.isProbabilityMeasure_conjugate
    (by linarith) (by linarith) (by linarith [htk.1]) (q k)

/-! ## (TW-b): glue -/

/-- **(TW-b) over (TW-b-P), (TW-b-M), (TW-b-W)** through (KR). -/
theorem weakBckwdsDevTimewiseKernelConvergence_of_children
    (hP : WeakBckwdsDevTimewiseKernelProbabilityStatement.{u} E)
    (hM : WeakBckwdsDevTimewiseRowMapMeasurableStatement.{u} E)
    (hW : WeakBckwdsDevTimewiseKernelW1Statement.{u} E) :
    WeakBckwdsDevTimewiseKernelConvergenceStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw hnone z₀ F hF hFb
  exact tendsto_integral_comp_of_eventually_wassersteinOnePrimal_lt _
    (Rl.flow.kernelProbability s qlim.time hs qlim.point) _
    (Cr.isometry_embedding none _).continuous.measurable
    (hP n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
      httend hconv s hs hslt hs132 htw hnone z₀)
    (hM n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
      httend hconv s hs hslt hs132 htw hnone z₀)
    (hW n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
      httend hconv s hs hslt hs132 htw hnone z₀) hF hFb

/-- **(TW-b) over (TW-b-M) and (TW-b-W)**, (TW-b-P) being proved. -/
theorem weakBckwdsDevTimewiseKernelConvergence_of_measurable_w1
    (hM : WeakBckwdsDevTimewiseRowMapMeasurableStatement.{u} E)
    (hW : WeakBckwdsDevTimewiseKernelW1Statement.{u} E) :
    WeakBckwdsDevTimewiseKernelConvergenceStatement.{u} E :=
  weakBckwdsDevTimewiseKernelConvergence_of_children weakBckwdsDevTimewiseKernelProbability hM hW

end RicciFlow.Bamler.Structure
