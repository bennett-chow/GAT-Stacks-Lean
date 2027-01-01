/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceProof
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseWindow

/-! # (P3-a1′): weak convergence at a time-wise time, split (job J665)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7200 ("the convergence … is time-wise at time `t*`"). Bamler II (arXiv 2008.09298v2)
Definition 6.1 (time-wise convergence, line 3503) and Claim 9.23.1 (proved:
`Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`).

**Split of (P3-a1′)** `WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement'`.
The common space is the ambient slice `Z = Cr.Space s` of the correspondence at the limit time
`s`, the limit map `ι` is the correspondence embedding of the limit slice at `s` (the time-wise
hypothesis makes `s` an embedded time of the limit), and the row maps are the fixed maps
`limitRowTimewiseMap`: a row point, read in the slab slice at `s` (the pole kernel has full
support before the pole), embedded by the correspondence (junk `z₀` when `s` is not an embedded
time of the row). With the maps fixed by definition, the three remaining facts are independent
named children (no witness is obtained twice):
* (TW-a) `WeakBckwdsDevTimewiseRowMapDistStatement`: eventually the row maps are isometric for
  `d_{Tₖ + s}` (bridge: slab slice at `s` = row manifold with `g(Tₖ + s)`);
* (TW-b) `WeakBckwdsDevTimewiseKernelConvergenceStatement`: tests converge against the
  `q`-kernels (Claim 9.23.1 plus the kernel bridge);
* (TW-c) `WeakBckwdsDevTimewisePoleConvergenceStatement`: tests converge against the pole
  measures (couplings at the retained time `s` plus the conjugate bridge).
Glue (proved): `weakBckwdsDevKernelSeparationFixedTimeWeakConvergence'_of_children`.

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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The row maps -/

/-- **The row map at a limit time `s`.** A point `w` of row `j` is read in the slab slice at `s`
(`LimitRow.slabPointAt`: the pole kernel has full support before the pole) and embedded into
the ambient slice `C.Space s` by the correspondence; when `s` is not an embedded time of the row
or `0 ≤ s`, the map is the constant junk `z₀`. -/
def limitRowTimewiseMap [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) (z₀ : C.Space ⟨s, hs⟩) (j : ℕ)
    (w : (Z (φ j)).M) : C.Space ⟨s, hs⟩ := by
  classical
  exact if hj : s ∈ C.times (some j) ∧ s < 0 then
    C.embedding (some j) ⟨s, hj.1⟩
      ((Z (φ j)).slabPointAt ⟨s, C.subset_domain (some j) hj.1⟩ hj.2 w).point
  else z₀

/-! ## The children -/

variable (E) in
/-- **Child (TW-a): the row maps are eventually isometric for `d_{Tₖ + s}`.**

*Why true.* By the time-wise hypothesis (`Icc s s` with retained set `{s}`), eventually `s` is
an embedded time of row `κ k`, and `s < qlim.time ≤ -1 < 0`, so the map is the correspondence
embedding (an isometry) after `slabPointAt`. The slab slice at `s` of the support pair is the
support subtype of `slabFlow.Slice s` with the inherited distance, and `slabFlow` is the metric
flow of the translated row `g(Tₖ + s)` (`LimitRow.shiftMetric`, scale `1`), whose slice distance
is `riemannianEDistOf (g (Tₖ + s))`.toReal = `weakBckwdsDevDist`. *Size:* 40–80. -/
def WeakBckwdsDevTimewiseRowMapDistStatement : Prop :=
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
    ∀ᶠ k in atTop, ∀ a b,
      dist (limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone) z₀ (κ k) a)
          (limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone) z₀ (κ k) b) =
        weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k)))))
          ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s) a b

variable (E) in
/-- **Child (TW-b): tests converge against the `q`-kernels** `ν_{qₖ, tₖ; Tₖ + s} → ν_{q∞; s}`.

*Why true.* (i) Bridge: the slab kernel of row `κ k` from the slab point over `qₖ` at
`tₖ - Tₖ` to `s` is, through `Subtype.val`, the original kernel of the translated row
(`ofConjugateHeatFlowSupport_map_kernel`), i.e. `conjugateKernelMeasure g K tₖ qₖ (Tₖ + s)`.
(ii) The window `Setting` (`weakBckwdsDevSlabRows_selbrWindowSetting`, `Setting.subsequence`,
time-wise set `{s}`) and the proved Claim 9.23.1
`Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`, fed with
`CentredLimitPointsConverge` and `s < qlim.time`, give ambient `W₁` convergence of the embedded
kernels at `s`. (iii) `abs_integral_comp_sub_le_mul_wassersteinOnePrimal` turns it into test
convergence (eventually the junk branch of `limitRowTimewiseMap` is not taken). *Size:* 120–200;
split (i) / (ii) / (iii). -/
def WeakBckwdsDevTimewiseKernelConvergenceStatement : Prop :=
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
    ∀ F : Cr.Space ⟨(s : ℝ), Cr.subset_ambient none hnone⟩ → ℝ, LipschitzWith 1 F →
      (∃ C, ∀ z, |F z| ≤ C) →
      Tendsto (fun k => ∫ w,
          F (limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone) z₀ (κ k) w)
          ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
          (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) atTop
        (𝓝 (∫ w, F (Cr.embedding none ⟨(s : ℝ), hnone⟩ w)
          ∂(Rl.flow.kernel s qlim.time hs qlim.point)))

variable (E) in
/-- **Child (TW-c): tests converge against the pole measures** `ν_{xₖ, Tₖ; Tₖ + s} → ν_s`.

*Why true.* (i) Bridge: the slab conjugate of row `κ k` at `s` is the pole kernel of the
translated row, and its support restriction maps back under `Subtype.val`
(`ofConjugateHeatFlowSupport_map_probability`), i.e. `conjugateKernelMeasure g K Tₖ xₖ (Tₖ + s)`
(pole `p = basepoint`, `T = time` in `WeakBckwdsRowHyps.limitRow`). (ii) Time-wise at `s` (Bamler
II Definition 6.1): the admissible comparisons of radius `rₖ → 0` retain `s`; their coupling at
`s` of `μₖ(s)` and `ν(s)` has kernel transport cost from `s` to `s` (= ambient distance of the
embedded points, the kernel at equal times being a Dirac mass) at most `rₖ`, so the ambient `W₁`
distance of the embedded measures is at most `rₖ`. (iii) The easy Kantorovich–Rubinstein bound.
*Size:* 100–180; split (i) / (ii) / (iii). -/
def WeakBckwdsDevTimewisePoleConvergenceStatement : Prop :=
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
    ∀ F : Cr.Space ⟨(s : ℝ), Cr.subset_ambient none hnone⟩ → ℝ, LipschitzWith 1 F →
      (∃ C, ∀ z, |F z| ≤ C) →
      Tendsto (fun k => ∫ w,
          F (limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone) z₀ (κ k) w)
          ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint
          ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) atTop
        (𝓝 (∫ w, F (Cr.embedding none ⟨(s : ℝ), hnone⟩ w)
          ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))))

/-! ## Glue -/

/-- **(P3-a1′) over (TW-a), (TW-b), (TW-c).** The common space is the ambient slice of `Cr` at
`s`, the limit map its embedding of the limit slice (an embedded time by the time-wise
hypothesis), the row maps `limitRowTimewiseMap` with junk taken in the image of the limit. -/
theorem weakBckwdsDevKernelSeparationFixedTimeWeakConvergence'_of_children
    (hA : WeakBckwdsDevTimewiseRowMapDistStatement.{u} E)
    (hB : WeakBckwdsDevTimewiseKernelConvergenceStatement.{u} E)
    (hC : WeakBckwdsDevTimewisePoleConvergenceStatement.{u} E) :
    WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw
  have hIcc : Icc (s : ℝ) s ⊆ ((none : Option ℕ).map κ).elim (Iic (0 : ℝ))
      (fun k => Icc (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ k)).shiftStart 0) := by
    intro x hx
    change x ∈ Iic (0 : ℝ)
    exact mem_Iic.2 (by linarith [hx.2, hqt.2])
  have hnone : (s : ℝ) ∈ Cr.times none := by
    obtain ⟨k, -, hk⟩ := ((htw s s hIcc).2.1).exists
    exact (hk ⟨mem_singleton _, le_rfl, le_rfl⟩).2
  obtain ⟨w₀⟩ : Nonempty (Rl.flow.Slice s) :=
    nonempty_of_isProbabilityMeasure (Rl.conjugate.probability s : Measure (Rl.flow.Slice s))
  refine ⟨Cr.Space ⟨(s : ℝ), Cr.subset_ambient none hnone⟩, inferInstance,
    Cr.embedding none ⟨(s : ℝ), hnone⟩,
    fun k => limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone)
      (Cr.embedding none ⟨(s : ℝ), hnone⟩ w₀) (κ k),
    Cr.isometry_embedding none _, ?_, fun F hF hFb => ⟨?_, ?_⟩⟩
  · exact hA n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
      httend hconv s hs hslt hs132 htw hnone _
  · exact hB n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
      httend hconv s hs hslt hs132 htw hnone _ F hF hFb
  · exact hC n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
      httend hconv s hs hslt hs132 htw hnone _ F hF hFb

end RicciFlow.Bamler.Structure
