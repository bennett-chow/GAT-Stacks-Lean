/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitPointedNash
import RicciFlow.Bamler.Structure.SingularSpace
import RicciFlow.Bamler.Structure.NoncollapsedFLimitPresentation
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.MetricFlow.TangentFlow
import RicciFlow.Bamler.MetricFlow.StaticCone
import RicciFlow.Bamler.MetricFlow.Static
import RicciFlow.Bamler.MetricFlow.Soliton
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.Bamler.MetricFlow.SmoothFlowStaticConcentration
import RicciFlow.Bamler.MetricFlow.PairSingletonSlice
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Topology.MetricSpace.ScaledMetric
import DifferentialGeometry.Geometry.Metric.Approximation.PointedConvergence
import DifferentialGeometry.Geometry.Metric.EuclideanCone
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi

/-! # The noncollapsed `𝔽`-limit setting of Bamler III, Subsection 2.3, and its witnesses

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 2.3
(`subsec_more_general_F_limit`, l.640–681): Ricci flows `(M_i, (g_{i,t})_{t ∈ (-T_i, 0)})` on
compact `n`-manifolds over the OPEN intervals `(-T_i, 0)`, `T_i → T_∞ ∈ (0, ∞]`, conjugate heat
flows `(μ_{i,t})` with `lim_{t ↗ 0} Var(μ_{i,t}) = 0`, `𝔽`-convergence on compact time-intervals
within a correspondence `𝔉` (`eq_F_conv_intro_open_t_i`, l.644–646) to a future continuous,
`H_n`-concentrated metric flow pair `(𝒳^*, (μ_{∞,t}))` of full support over `(-T_∞, 0)`, and the
noncollapsing bound `𝒩_{(μ_{i,t})}(τ_0) ≥ -Y_0` (`eq_intro_non_collapsing_more_general`, (2.13),
l.660–662). Theorem 2.14 (`Thm_more_general_F_limit`, l.666–671) transfers every Section 2
theorem to this setting.

This file freezes OUR version of the setting that the ConeALE handoff
(the project notes) calls
`NoncollapsedRFLimit n Y₀ τ₀ T∞`, with every projection its eleven box statements use, the
Nash-entropy sentence `Thm214Nash` of Theorem 2.14, and the witness structures `Thm216Witness`
(Thm 2.16 (a)–(d), uniqueness of the static model, Thm 2.46, Claim 22.9(a)) and `Thm218Witness`
(Thm 2.18 (a), (c), (d), uniqueness of the model, the properties of `(X, d, μ)`, Thm 2.46).
ConeALE's own source (`ConeALE/Foundations/MetricFlowStruct.lean`) is not available here; the
field-by-field correspondence and every deviation are recorded in
the project notes.

## Design

* **Times.** `limitTimes T = {t < 0 | ofReal (-t) < T}` is `(-T, 0)` for `T : ℝ≥0∞`; rows live
  over `limitTimes (T i)`, the limit over `limitTimes T∞`.
* **Rows** (`SmoothSeq n`, ours): closed connected `n`-manifolds modelled on `ℝⁿ`, Ricci flows
  with full evolving heat kernels on `(-T_i, 0)`, conjugate heat flows of the pinned metric flows
  `metricFlowOfRicciFlowOn`, with vanishing variance at `0`. The row pair is the pinned support
  pair `ofConjugateHeatFlowSupport`.
* **Nash entropies.** `rowNash` is `𝒩_{(μ_{i,t})}(τ)` (l.657–659) and `limitNash` is
  `𝒩_{x_∞}(τ)` (l.648, l.670); both read the density of the conjugate heat flow at `-τ` through
  the reproduction formula from `-τ/2` (the ConeALE def choice for `limitNash`). `nash` is the
  pointed Nash entropy `limitPointedNash` (D02) of a point of the limit.
* **Regular part.** `regSpacetime` is the pinned spacetime structure of the regular part of an
  `H_n`-concentrated flow; `IsRicciFlat` and `scalar` (ours) read the charts' Ricci tensors.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal
universe u

/-- `ℝⁿ` with `n ≠ 0` has nonzero dimension. -/
instance RicciFlow.Bamler.Structure.neZero_finrank_euclideanSpace (n : ℕ) [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by simpa using NeZero.ne n⟩

/-! ## Curvature of a Ricci flow spacetime (ours) -/

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **`Ric ≡ 0`** on a Ricci flow spacetime (Bamler III, Thm 2.16, l.712): the Ricci tensor of
every chart metric `g'_s` vanishes at every chart point (charts of dimension `0` are flat). -/
def IsRicciFlat : Prop :=
  ∀ φ ∈ 𝓢.atlas, ∀ (hφ : φ.dim ≠ 0) (p : φ.Carrier × φ.times)
    (v w : TangentSpace (𝓡 φ.dim) p.1),
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hφ⟩
    ricciTensor (I := 𝓡 φ.dim) (φ.metric p.2) p.1 v w = 0

open scoped Classical in
/-- **The scalar curvature `R(x)`** of a Ricci flow spacetime at `x`, read in the chosen chart
`chartAt x` (chart-independent by the compatibility of the atlas); `0` in a `0`-dimensional
chart. -/
def scalar (x : 𝓜) : ℝ :=
  if h : (𝓢.chartAt x).dim ≠ 0 then
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (𝓢.chartAt x).dim))) :=
      ⟨by simpa using h⟩
    scalarCurv (I := 𝓡 (𝓢.chartAt x).dim)
      ((𝓢.chartAt x).metric (𝓢.mem_range_chartAt x).choose.2)
      (𝓢.mem_range_chartAt x).choose.1
  else 0

end RicciFlow.Geometry.RicciFlowSpacetime

namespace RicciFlow.Bamler.Structure

/-! ## Time sets -/

/-- **The open time interval `(-T, 0)`** for `T ∈ (0, ∞]`. -/
def limitTimes (T : ℝ≥0∞) : Set ℝ := {t | t < 0 ∧ ENNReal.ofReal (-t) < T}

theorem limitTimes_ordConnected (T : ℝ≥0∞) : (limitTimes T).OrdConnected :=
  ⟨fun a ha _ hb _ ht => ⟨ht.2.trans_lt hb.1,
    (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt ha.2⟩⟩

theorem limitTimes_nontrivial {T : ℝ≥0∞} (hT : 0 < T) : (limitTimes T).Nontrivial := by
  obtain ⟨r, -, hr0, hrT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  refine ⟨-r, ⟨by linarith, by rw [neg_neg]; exact hrT⟩, -(r / 2),
    ⟨by linarith, ?_⟩, fun h => by linarith⟩
  rw [neg_neg]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrT

/-- A compact window `[a, b]` with `b < 0` lies in `(-∞, 0)`. -/
theorem Icc_subset_limitTimes_top {a b : ℝ} (hb : b < 0) : Icc a b ⊆ limitTimes ⊤ :=
  fun _ ht => ⟨ht.2.trans_lt hb, ENNReal.ofReal_lt_top⟩

/-- A compact window `[a, b]` with `b < 0` lies in `(-∞, 0]`. -/
theorem Icc_subset_Iic_zero {a b : ℝ} (hb : b < 0) : Icc a b ⊆ Iic 0 :=
  fun _ ht => ht.2.trans hb.le

/-! ## Auxiliary notions (ours, to be checked against ConeALE) -/

/-- The variance `Var(μ) = ∫∫ d²(x, y) dμ(x) dμ(y)` of a probability measure. -/
def metricVariance {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) : ℝ :=
  ∫ x, ∫ y, dist x y ^ 2 ∂(μ : Measure X) ∂(μ : Measure X)

namespace ConeALE

/-- Pointed Gromov–Hausdorff convergence (ours: the pinned DG `PointedGHConverges`). -/
abbrev PointedGHConverges {X : ℕ → Type*} [∀ j, MetricSpace (X j)] {Y : Type*} [MetricSpace Y]
    (p : ∀ j, X j) (q : Y) : Prop :=
  GC.MetricGeometry.PointedGHConverges p q

end ConeALE

/-- **`(X, d)` is a metric cone with vertex `x`**: it is isometric to the Euclidean cone over a
metric space, `x` going to the tip (Cheeger–Colding; Bamler III l.543, l.727). -/
def IsMetricCone {X : Type*} [MetricSpace X] (x : X) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (e : X ≃ᵢ EuclideanCone Y), e x = EuclideanCone.tip

/-- **Upper Minkowski dimension `dim_𝓜 S ≤ d`**, locally: for every compact `K` and `d' > d`,
`S ∩ K` is covered by `≤ C r^{-d'}` balls of radius `r ∈ (0, 1]`. -/
def HasMinkowskiDimLE {X : Type*} [MetricSpace X] (S : Set X) (d : ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ d' : ℝ, d < d' → ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ F : Finset X, (F.card : ℝ) ≤ C * r ^ (-d') ∧ S ∩ K ⊆ ⋃ x ∈ F, ball x r

/-- A finite subgroup of `O(4)` acting freely on `ℝ⁴ ∖ {0}`. -/
def IsFreeFiniteO4 (Γ : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) :
    Prop :=
  Finite Γ ∧ ∀ γ ∈ Γ, γ ≠ 1 → ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → γ v ≠ v

/-- **`(X, d)` is isometric to `ℝ⁴/Γ`** for a finite `Γ ⊂ O(4)` acting freely on `ℝ⁴ ∖ {0}`
(Bamler III, Thm 2.46, l.1147): a surjection `π : ℝ⁴ → X` with
`d(π a, π b) = min_{γ ∈ Γ} |a - γ b|`. -/
def IsFlatQuotient4 (X : Type*) [MetricSpace X] : Prop :=
  ∃ Γ : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
    IsFreeFiniteO4 Γ ∧ ∃ π : EuclideanSpace ℝ (Fin 4) → X, Function.Surjective π ∧
      ∀ a b, dist (π a) (π b) = ⨅ γ : Γ, dist a ((γ : _ ≃ₗᵢ[ℝ] _) b)

/-- **`(X, d)` is the length space of a smooth 4-orbifold with isolated singularities whose
regular part is `R`** (Bamler III, Thm 2.46, l.1144–1146), in chart form: the singular set
`X ∖ R` is discrete, and every singular point `p` has an orbifold chart: a finite `Γ ⊂ O(4)`
acting freely on `ℝ⁴ ∖ {0}`, a smooth `Γ`-invariant Riemannian metric `h` on `ℝ⁴`, and a
continuous open map `π` on a ball `B(0, r)` with `π 0 = p`, fibres the `Γ`-orbits, which is a
local isometry from `h` away from `0`. Completeness and the length structure are part of the
singular space structure of the witness. -/
def IsIsolatedOrbifold4 (X : Type*) [MetricSpace X] (R : Set X) : Prop :=
  (∀ p ∉ R, ∃ r > (0 : ℝ), ∀ q ∈ ball p r, q ∉ R → q = p) ∧
  ∀ p ∉ R, ∃ Γ : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
    IsFreeFiniteO4 Γ ∧ ∃ (h : SmoothRiemannianMetric (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (r : ℝ) (π : EuclideanSpace ℝ (Fin 4) → X), 0 < r ∧
      (∀ γ ∈ Γ, ∀ x v w, h.inner (γ x) (γ v) (γ w) = h.inner x v w) ∧
      ContinuousOn π (ball 0 r) ∧ IsOpen (π '' ball 0 r) ∧ π 0 = p ∧
      (∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r, ∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r,
        π a = π b ↔ ∃ γ ∈ Γ, b = γ a) ∧
      ∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r, a ≠ 0 → ∃ U ∈ 𝓝 a,
        ∀ b ∈ U, ∀ c ∈ U, edist (π b) (π c) = riemannianEDistOf h b c

/-! ## The rows -/

/-- **The approximating sequence** of Bamler III, Subsection 2.3 (l.651–655; ours, to be checked
against ConeALE's `SmoothSeq`): compact connected `n`-manifolds `M_i`, Ricci flows
`(g_{i,t})_{t ∈ (-T_i, 0)}` with `T_i ∈ (0, ∞]`, their full evolving heat kernels `K_i`, and
conjugate heat flows `(μ_{i,t})` of the metric flows of the rows with
`lim_{t ↗ 0} Var(μ_{i,t}) = 0`. -/
structure SmoothSeq (n : ℕ) [NeZero n] where
  /-- The manifolds `M_i`. -/
  M : ℕ → Type
  /-- Their topologies. -/
  [topology : ∀ i, TopologicalSpace (M i)]
  /-- Their charts, modelled on `ℝⁿ`. -/
  [charted : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  /-- They are smooth manifolds. -/
  [smooth : ∀ i, IsManifold (𝓡 n) ∞ (M i)]
  /-- They are Hausdorff. -/
  [t2 : ∀ i, T2Space (M i)]
  /-- They are compact. -/
  [compact : ∀ i, CompactSpace (M i)]
  /-- They are connected. -/
  [connected : ∀ i, ConnectedSpace (M i)]
  /-- The lifespans `T_i ∈ (0, ∞]`. -/
  T : ℕ → ℝ≥0∞
  /-- `T_i > 0`. -/
  T_pos : ∀ i, 0 < T i
  /-- The metrics `g_{i,t}`. -/
  g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)
  /-- They are Ricci flows on `(-T_i, 0)`. -/
  isRicciFlowOn : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (limitTimes (T i))
  /-- The heat kernels `K_i`. -/
  K : ∀ i, KernelFunction (M i)
  /-- They are full evolving heat kernels on `(-T_i, 0)`. -/
  isKernel : ∀ i, IsEvolvingHeatKernelOn (g i) (limitTimes (T i)) (K i)
  /-- The conjugate heat flows `(μ_{i,t})_{t ∈ (-T_i, 0)}`. -/
  μ : ∀ i, (metricFlowOfRicciFlowOn (limitTimes_ordConnected (T i)) (isRicciFlowOn i)
    (isKernel i)).ConjugateHeatFlow
  /-- `lim_{t ↗ 0} Var(μ_{i,t}) = 0`. -/
  variance_tendsto : ∀ i, Tendsto (fun t => metricVariance ((μ i).probability t))
    (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0)

attribute [instance] SmoothSeq.topology SmoothSeq.charted SmoothSeq.smooth SmoothSeq.t2
  SmoothSeq.compact SmoothSeq.connected

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- The metric flow of the `i`-th row over `(-T_i, 0)`. -/
abbrev rowFlow (i : ℕ) : MetricFlow.{0} (limitTimes (S.T i)) :=
  metricFlowOfRicciFlowOn (limitTimes_ordConnected (S.T i)) (S.isRicciFlowOn i) (S.isKernel i)

/-- The metric flow pair of the `i`-th row: the support pair of `μ_i`. -/
abbrev pair (i : ℕ) : MetricFlowPair.{0} (limitTimes (S.T i)) :=
  MetricFlowPair.ofConjugateHeatFlowSupport (S.μ i)

open scoped Classical in
/-- **`𝒩_{(μ_{i,t})}(τ)`** (Bamler III, l.657–659): writing
`dμ_{i,-τ} = (4πτ)^{-n/2} e^{-f} dg_{i,-τ}`, `∫ f dμ_{i,-τ} - n/2`. The density is read through
the reproduction formula `v(z) = ∫ K_i(y, -τ/2; z, -τ) dμ_{i,-τ/2}(y)`. Junk value `0` unless
`τ ∈ (0, T_i)`. -/
def rowNash (i : ℕ) (τ : ℝ) : ℝ :=
  if h : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i) then
    (∫ z : (S.rowFlow i).Slice ⟨-τ, h.2.1⟩, (-Real.log
        (∫ y : (S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩, S.K i y (-(τ / 2)) z (-τ)
          ∂((S.μ i).probability ⟨-(τ / 2), h.2.2⟩ : Measure _)) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
      ∂((S.μ i).probability ⟨-τ, h.2.1⟩ : Measure _)) - (n : ℝ) / 2
  else 0

end SmoothSeq

/-- **The family `(𝒳^i)_{i ∈ ℕ} ∪ {𝒳^∞}`** of the row pairs and a limit pair over `(-T_∞, 0)`
(ours, to be checked against ConeALE's `pairFamily`). -/
def pairFamily {n : ℕ} [NeZero n] (S : SmoothSeq n) (Tinf : ℝ≥0∞)
    (Q : MetricFlowPair.{0} (limitTimes Tinf)) :
    ∀ o : Option ℕ, MetricFlowPair.{0} (o.elim (limitTimes Tinf) fun i => limitTimes (S.T i)) :=
  varyingFamily (I := fun i => limitTimes (S.T i)) S.pair Q

/-! ## The setting -/

/-- **The noncollapsed `𝔽`-limit setting of Bamler III, Subsection 2.3** (l.651–662; ours, to be
checked against ConeALE's `NoncollapsedRFLimit n Y₀ τ₀ T∞`): rows `toSmoothSeq` with
`T_i → T_∞ ∈ (0, ∞]`, a limit pair over `(-T_∞, 0)` that is fully defined, future continuous,
`H_n`-concentrated and of full support (built into `MetricFlowPair`), `𝔽`-convergence on compact
time-intervals within the correspondence `C`, uniformly over the time-wise set `J`
(`eq_F_conv_intro_open_t_i`), and noncollapsing (2.13) at `τ₀ ∈ (0, T_i)`. -/
structure NoncollapsedRFLimit (n : ℕ) [NeZero n] (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) where
  /-- The rows. -/
  toSmoothSeq : SmoothSeq n
  /-- `T_∞ > 0`. -/
  Tinf_pos : 0 < Tinf
  /-- `T_i → T_∞`. -/
  T_tendsto : Tendsto toSmoothSeq.T atTop (𝓝 Tinf)
  /-- The limit pair `(𝒳^*, (μ_{∞,t})_{t ∈ (-T_∞, 0)})`. -/
  limit : MetricFlowPair.{0} (limitTimes Tinf)
  /-- It is defined at every time of `(-T_∞, 0)`. -/
  fullyDefined : limit.IsFullyDefinedOn (limitTimes Tinf)
  /-- It is future continuous. -/
  futureContinuous : limit.flow.IsFutureContinuous
  /-- It is `H_n`-concentrated. -/
  hConcentrated : limit.flow.IsHConcentrated (bamlerHn n)
  /-- The correspondence `𝔉`. -/
  C : MetricFlow.Correspondence.{0, 0}
    (fun o => (pairFamily toSmoothSeq Tinf limit o).flow) (limitTimes Tinf)
  /-- The time-wise set (the literal reading of (`eq_F_conv_intro_open_t_i`) is `J = ∅`). -/
  J : Set ℝ
  /-- `𝔽`-convergence within `𝔉` on compact time-intervals. -/
  converges : ConvergesWithinOnCompacts (pairFamily toSmoothSeq Tinf limit) C J
  /-- `τ₀ > 0`. -/
  τ₀_pos : 0 < τ₀
  /-- `τ₀ < T_i`, where `𝒩_{(μ_{i,t})}(τ₀)` is defined. -/
  τ₀_lt : ∀ i, ENNReal.ofReal τ₀ < toSmoothSeq.T i
  /-- Noncollapsing (2.13): `𝒩_{(μ_{i,t})}(τ₀) ≥ -Y₀`. -/
  noncollapsed : ∀ i, -Y₀ ≤ toSmoothSeq.rowNash i τ₀

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- The limit metric flow `𝒳^* = 𝒳_{<0}` over `(-T_∞, 0)`. -/
abbrev flow : MetricFlow.{0} L.limit.times := L.limit.flow

/-- The metrics `g_{i,t}`. -/
abbrev g (i : ℕ) : ℝ → SmoothRiemannianMetric (𝓡 n) (L.toSmoothSeq.M i) := L.toSmoothSeq.g i

/-- The heat kernels `K_i`. -/
abbrev K (i : ℕ) : KernelFunction (L.toSmoothSeq.M i) := L.toSmoothSeq.K i

/-- The limit times are `(-T_∞, 0)`. -/
theorem times_eq : L.limit.times = limitTimes Tinf :=
  L.limit.subset.antisymm L.fullyDefined

theorem ordConnected : L.limit.times.OrdConnected := by
  rw [L.times_eq]
  exact limitTimes_ordConnected Tinf

theorem nontrivial : L.limit.times.Nontrivial := by
  rw [L.times_eq]
  exact limitTimes_nontrivial L.Tinf_pos

/-- **The regular part `ℛ ⊂ 𝒳^*` as a Ricci flow spacetime** (Bamler II, Thm 9.12(a), pinned
`IsHConcentrated.regularPartSpacetime`). -/
def regSpacetime : RicciFlow.Geometry.RicciFlowSpacetime L.limit.times L.flow.regularPart :=
  L.hConcentrated.regularPartSpacetime L.ordConnected L.nontrivial

/-- **`|A ∩ ℛ_s|_{g_s}`** for a subset `A` of the slice `𝒳_s`. -/
def regSliceVolume (s : L.limit.times) (A : Set (L.flow.Slice s)) : ℝ≥0∞ :=
  L.regSpacetime.sliceVolume s {z | ∃ y ∈ A, (z : L.flow.SpaceTime) = ⟨s, y⟩}

/-- **The pointed Nash entropy `𝒩_x(τ)`** at `x ∈ 𝒳_t` (Bamler III, l.607–613; D02). -/
def nash (t : L.limit.times) (x : L.flow.Slice t) (τ : ℝ) : ℝ :=
  limitPointedNash L.flow n ⟨t, x⟩ τ

open scoped Classical in
/-- **`𝒩_{x_∞}(τ)`** at the added final point `x_max` (Bamler III, l.648, l.670), with
`ν_{x_max;t} = μ_{∞,t}`: writing `dμ_{∞,-τ} = (4πτ)^{-n/2} e^{-f} dg` on `ℛ_{-τ}`,
`∫_{ℛ_{-τ}} f dμ_{∞,-τ} - n/2`, the density `K(x_∞; ·)` being read through the reproduction
formula `K(x_∞; z) = ∫ K(y; z) dμ_{∞,-τ/2}(y)` (ConeALE's def choice). Junk value `0` unless
`τ ∈ (0, T_∞)`. -/
def limitNash (τ : ℝ) : ℝ :=
  if h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times then
    (∫ z in regularSlice L.flow ⟨-τ, h.2.1⟩,
        (-Real.log (∫ y, L.flow.regularPartHeatKernel ⟨⟨-(τ / 2), h.2.2⟩, y⟩ ⟨⟨-τ, h.2.1⟩, z⟩
            ∂(L.limit.conjugate.probability ⟨-(τ / 2), h.2.2⟩ : Measure (L.flow.Slice _))) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
      ∂(L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice _))) - (n : ℝ) / 2
  else 0

/-- The time sets used for convergence to the final point: the open pasts `(-T_i, t'_i)` of the
row points and `(-T_∞, 0)` for the limit. -/
def finalTimes (t' : ∀ i, limitTimes (L.toSmoothSeq.T i)) : Option ℕ → Set ℝ
  | none => L.limit.times
  | some i => limitTimes (L.toSmoothSeq.T i) ∩ Iio (t' i : ℝ)

theorem finalTimes_subset (t' : ∀ i, limitTimes (L.toSmoothSeq.T i)) :
    ∀ o, L.finalTimes t' o ⊆ (pairFamily L.toSmoothSeq Tinf L.limit o).times
  | none => subset_rfl
  | some _ => inter_subset_left

/-- The conjugate heat flows for convergence to the final point: the backward kernels of the
row points on their open pasts, and `μ_∞` for the limit. -/
def finalFlows (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) :
    ∀ o, ((pairFamily L.toSmoothSeq Tinf L.limit o).flow.restrict
      (L.finalTimes_subset t' o)).ConjugateHeatFlow
  | none => L.limit.conjugate.restrict L.flow (L.finalTimes_subset t' none)
  | some i => kernelFlowFrom (L.toSmoothSeq.pair i).flow (t' i) (x' i)
      (L.finalTimes_subset t' (some i)) fun _ hs => hs.2.le

/-- **`(x'_i, t'_i) → x_∞` within `𝔉`** (Bamler II, Def 6.10, at the added final point
`x_max ∈ 𝒳_0`, `ν_{x_max;t} = μ_{∞,t}`): `t'_i → 0` and the backward kernels of the row points
converge within `𝔉` to `(μ_{∞,t})` on compact time-intervals of `(-T_∞, 0)`. -/
def ConvergesToFinal (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) : Prop :=
  Tendsto (fun i => (t' i : ℝ)) atTop (𝓝 0) ∧
    MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts L.C (L.finalTimes t')
      (L.finalTimes_subset t') (L.finalFlows t' x') ∅

/-- **Theorem 2.14, last sentence** (Bamler III, l.669–671): (N1) Theorem 2.10 holds with
`x'_∞ = x_∞`: for row points converging to `x_∞` within `𝔉` and `τ ∈ (0, T_∞)`,
`𝒩_{x'_i,t'_i}(τ) → 𝒩_{x_∞}(τ)`; (N2) for `τ ∈ (0, T_∞)`, `𝒩_{(μ_{i,t})}(τ) → 𝒩_{x_∞}(τ)`. -/
def Thm214Nash : Prop :=
  (∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)), L.ConvergesToFinal t' x' →
      ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
        Tendsto (fun i => pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - τ) (t' i) (x' i).val)
          atTop (𝓝 (L.limitNash τ))) ∧
    ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
      Tendsto (fun i => L.toSmoothSeq.rowNash i τ) atTop (𝓝 (L.limitNash τ))

end NoncollapsedRFLimit

/-! ## Tangent cones and tangent flows -/

/-- **Thm 2.16(e), second sentence** (l.728–729), for slice maps `φ_t : 𝒳_t → X` of a static
identification: if `(X', d', x')` is a (complete, proper) tangent cone of `(X, d, x)` along
`λ_j → ∞`, then along a subsequence the same scales produce, at every `y ∈ 𝒳_t` with
`φ_t(y) = x`, a tangent flow (the fully defined, future continuous, `H_n`-concentrated
representative) whose restriction to `t < 0` is a static cone with model space `X'`. -/
def FlowTangentCorrespondence (n : ℕ) {I : Set ℝ} (F : MetricFlow.{0} I) (X : Type)
    [MetricSpace X] (φ : ∀ t, F.Slice t → X) : Prop :=
  ∀ (x : X) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
    Tendsto (fun j => (lam j : ℝ)) atTop atTop →
    ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
      ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) X)
        (fun _ => ScaledMetric.mk x) x' →
      ∀ (t : I) (y : F.Slice t), φ t y = x →
        ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ Q : MetricFlowPair.{0} (Iic (0 : ℝ)),
          @IsTangentFlowAlong _ F t y Q (lam ∘ g) (fun j => hlam (g j)) ∧
          Q.IsFullyDefinedOn (Iic 0) ∧ Q.flow.IsFutureContinuous ∧
          Q.flow.IsHConcentrated (bamlerHn n) ∧
          ∃ (_ : MeasurableSpace X') (_ : BorelSpace X'),
            Nonempty (StaticConeModel
              (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow X')

/-- **The based Nash entropy `𝒩_{x'_∞}(τ)`** of a pair with a singleton slice at `0` (ours, to
be checked against ConeALE's `basedNash`): the pointed Nash entropy `limitPointedNash` at the
point of the slice `0`. -/
def _root_.Bamler.MetricFlowPair.basedNash {I : Set ℝ} (Q : MetricFlowPair.{u} I) (n : ℕ)
    (hQ : Q.HasSingletonSlice 0) (τ : ℝ) : ℝ :=
  limitPointedNash Q.flow n ⟨⟨0, hQ.1⟩, Classical.choice (Q.nonempty_slice ⟨0, hQ.1⟩)⟩ τ

/-! ## The witnesses -/

/-- **A singular space structure of dimension `n` on `X`** (Bamler III, Def 2.15; D03): the
regular part `(R_X, g_X)` and its embedding `ι : R_X → X`. -/
structure SingularSpaceData (n : ℕ) (X : Type) [MetricSpace X] where
  /-- The regular part `R_X`. -/
  R : Type
  /-- Its topology. -/
  [topology : TopologicalSpace R]
  /-- Its charts, modelled on `ℝⁿ`. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) R]
  /-- It is a smooth manifold. -/
  [smooth : IsManifold (𝓡 n) ∞ R]
  /-- It is Hausdorff. -/
  [t2 : T2Space R]
  /-- It is σ-compact. -/
  [sigmaCompact : SigmaCompactSpace R]
  /-- The metric `g_X`. -/
  g : SmoothRiemannianMetric (𝓡 n) R
  /-- The embedding `R_X → X`. -/
  ι : R → X
  /-- `(X, d)` is a singular space of dimension `n` with regular part `(R_X, g_X)`. -/
  singular : SingularSpaceStructure (EuclideanSpace ℝ (Fin n)) X R g ι

attribute [instance] SingularSpaceData.topology SingularSpaceData.charted SingularSpaceData.smooth
  SingularSpaceData.t2 SingularSpaceData.sigmaCompact

/-- **The identification of Theorem 2.16** (Bamler III, l.711–735, with Thm 2.46, l.1144–1146,
and Claim 22.9(a), l.7575–7586, from the proof of Thm 2.16): a singular space `(X, d)` of
dimension `n` and a static model `Sm` of `𝒳_{<0}` whose slice isometries
`φ_t = Sm.slice t : (𝒳_t, d_t) ≃ (X, d)` give (a); the model is unique for this identification;
(b) `ℛ = ℛ_X × (-T_∞, 0)` with `∂_𝔱` the standard vector field; (c) `(ℛ_t, g_t) = (ℛ_X, g_X)`;
(d) `dim_𝓜 𝒮_X ≤ n - 4`; Thm 2.46 for `n = 4`; Claim 22.9(a). Tangent cones, (e), are separate
(box `bamStruct_thm_2_16e`). -/
structure Thm216Witness {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) where
  /-- The space `X`. -/
  X : Type
  /-- Its distance `d`. -/
  [metric : MetricSpace X]
  /-- Its Borel σ-algebra. -/
  [measurable : MeasurableSpace X]
  /-- It is Borel. -/
  [borel : BorelSpace X]
  /-- (a) and the static model: `φ_t = Sm.slice t : (𝒳_t, d_t) ≃ᵢ (X, d)`. -/
  Sm : StaticModel L.flow X
  /-- The static model is unique for this identification (l.719–721), at the time differences
  `τ ≥ 0` that `StaticModel.map_kernel` constrains. REVISED 2026-11-29 (setting refuter): the
  first freeze quantified over all `τ ∈ I - I`; at `τ < 0` the pinned measures are
  unconstrained, so that field forced `X` to be a point and made `Thm216Witness` empty. -/
  model_unique : ∀ S' : StaticModel L.flow X, (∀ t, S'.slice t = Sm.slice t) →
    ∀ τ hτ, 0 ≤ τ → S'.measure τ hτ = Sm.measure τ hτ
  /-- `(X, d)` is a singular space of dimension `n` with regular part `(R_X, g_X)`. -/
  reg : SingularSpaceData n X
  /-- (b) `ℛ = ℛ_X × (-T_∞, 0)`. -/
  regular_iff : ∀ (t : L.limit.times) (y : L.flow.Slice t),
    (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.slice t y ∈ range reg.ι
  /-- (b) `∂_𝔱` is the standard vector field: the curves of constant `X`-coordinate in `ℛ` are
  integral curves of `∂_𝔱`. -/
  worldline : ∀ (γ : ℝ → L.flow.regularPart) (x : X), x ∈ range reg.ι →
    (∀ (s : ℝ) (hs : s ∈ L.limit.times),
      (γ s : L.flow.SpaceTime) = ⟨⟨s, hs⟩, (Sm.slice ⟨s, hs⟩).symm x⟩) →
    L.regSpacetime.IsWorldlineOn γ L.limit.times
  /-- (c) `(ℛ_t, g_t) = (ℛ_X, g_X)`: in every chart of `ℛ`, at every time `s`, the slice map to
  `R_X` is a local isometry from `g'_s` to `g_X`. -/
  regular_metric : ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
    (∀ y, reg.ι (ψ y) = Sm.slice (φ (y, s)).val.time (φ (y, s)).val.point) ∧
    ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (φ.metric s) a b = riemannianEDistOf reg.g (ψ a) (ψ b)
  /-- (d) `dim_𝓜 𝒮_X ≤ n - 4`. -/
  minkowski : HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4)
  /-- Thm 2.46: for `n = 4`, `(X, d)` is the length space of a smooth 4-orbifold with isolated
  singularities (outside input, a field). -/
  orbifold : n = 4 → IsIsolatedOrbifold4 X (range reg.ι)
  /-- Claim 22.9(a) (l.7575–7586, second sentence: every `x ∈ 𝒳_t`, with `x(s)` the point of
  `𝒳_s` with the same `X`-coordinate): for `ε > 0` there are `c(ε), C(ε)` with
  `d_{W_1}(δ_{x(s)}, ν_{x;s}) ≤ C (1 - 𝒩_x(t - s))^{1/2} √(t - s) =: r` and
  `|B(x(s), r) ∩ ℛ_X| ≥ c exp(𝒩_x(t - s)) rⁿ` when `T_∞ + s ≥ ε`. -/
  claim_22_9a : ∀ ε > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s t : L.limit.times) (hst : s < t), ENNReal.ofReal (ε - s) ≤ Tinf →
      ∀ x : L.flow.Slice t,
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac ((Sm.slice s).symm (Sm.slice t x)), inferInstance⟩ :
              ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤
          ENNReal.ofReal (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) *
            Real.sqrt ((t : ℝ) - s)) ∧
        ENNReal.ofReal (c * Real.exp (L.nash t x ((t : ℝ) - s)) *
            (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s)) ^ n) ≤
          riemannianVolumeMeasure (𝓡 n) reg.R reg.g (reg.ι ⁻¹' ball (Sm.slice t x)
            (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s)))

attribute [instance] Thm216Witness.metric Thm216Witness.measurable Thm216Witness.borel

/-- **The identification of Theorem 2.18** (Bamler III, l.746–772, with Thm 2.46, l.1144–1147):
a singular space `(X, d)` of dimension `n`, a probability measure `μ` and a soliton model `Sm` of
`(𝒳_{<0}, (μ_{∞,t}))` whose slice maps `φ_t = Sm.phi t` give (a)
`(𝒳_t, d_t) = (X, |t|^{1/2} d)` and (d) `ν_{x_∞;t} = μ`; the model is unique for this
identification; (b) `ℛ = ℛ_X × (-T_∞, 0)`; (c) `(ℛ_t, g_t) = (ℛ_X, |t| g_X)`; `μ(𝒮_X) = 0`;
2.16(d) and the first clause of 2.16(e) (`tangent_cone`); `X` is a metric cone or `R > 0` on
`ℛ_X`; Thm 2.46 for `n = 4`. The hypothesis `W` is recorded in the type. -/
structure Thm218Witness {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ) where
  /-- The limit times form a soliton time set. -/
  hI : IsSolitonTimes L.limit.times
  /-- The space `X`. -/
  X : Type
  /-- Its distance `d`. -/
  [metric : MetricSpace X]
  /-- Its Borel σ-algebra. -/
  [measurable : MeasurableSpace X]
  /-- It is Borel. -/
  [borel : BorelSpace X]
  /-- (a), (d) and the model: `φ_t = Sm.phi t`, `(𝒳_t, d_t) ≃ᵢ (X, |t|^{1/2} d)`,
  `(φ_t)_* μ_{∞,t} = μ = Sm.potential`. -/
  Sm : SolitonModel hI L.flow L.limit.conjugate X
  /-- The model is unique for this identification (l.760–761). -/
  model_unique : ∀ S' : SolitonModel hI L.flow L.limit.conjugate X,
    (∀ t, S'.slice t = Sm.slice t) → ∀ σ hσ, S'.measure σ hσ = Sm.measure σ hσ
  /-- `(X, d)` is a singular space of dimension `n` with regular part `(R_X, g_X)`. -/
  reg : SingularSpaceData n X
  /-- (b) `ℛ = ℛ_X × (-T_∞, 0)`. -/
  regular_iff : ∀ (t : L.limit.times) (y : L.flow.Slice t),
    (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι
  /-- (c) `(ℛ_t, g_t) = (ℛ_X, |t| g_X)`: in every chart, at every time `s`, the slice map to
  `R_X` scales the local Riemannian distance by `|s|^{1/2}`. -/
  regular_metric : ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
    (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
    ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (φ.metric s) a b =
        ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)
  /-- `μ(𝒮_X) = 0` (l.766). -/
  potential_singular : (Sm.potential : Measure X) (range reg.ι)ᶜ = 0
  /-- 2.16(d) for `X` (l.769): `dim_𝓜 𝒮_X ≤ n - 4`. -/
  minkowski : HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4)
  /-- 2.16(e), first clause, for `X` (l.769): every complete proper tangent cone `(X', d', x')`
  of `(X, d, x)` is a metric cone with vertex `x'`. -/
  tangent_cone : ∀ (x : X) (lam : ℕ → ℝ≥0) [∀ j, NeZero (lam j)],
    Tendsto (fun j => (lam j : ℝ)) atTop atTop →
    ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
      ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) X)
        (fun _ => ScaledMetric.mk x) x' → IsMetricCone x'
  /-- `(X, d)` is a metric cone or `R > 0` on `ℛ_X` (l.770). -/
  cone_or_positive : (∃ x : X, IsMetricCone x) ∨ ∀ a : reg.R, 0 < scalarCurv reg.g a
  /-- Thm 2.46 (outside input, a field): for `n = 4`, an orbifold with isolated singularities,
  and `R > 0` or `X ≅ ℝ⁴/Γ`. -/
  orbifold : n = 4 → IsIsolatedOrbifold4 X (range reg.ι) ∧
    ((∀ a : reg.R, 0 < scalarCurv reg.g a) ∨ IsFlatQuotient4 X)

attribute [instance] Thm218Witness.metric Thm218Witness.measurable Thm218Witness.borel

/-! ## Model tests -/

/-- The tip of a Euclidean cone is a metric-cone vertex. -/
theorem isMetricCone_tip (Y : Type) [MetricSpace Y] :
    IsMetricCone (EuclideanCone.tip : EuclideanCone Y) :=
  ⟨Y, inferInstance, IsometryEquiv.refl _, rfl⟩

/-- The empty set has every Minkowski dimension. -/
theorem hasMinkowskiDimLE_empty {X : Type*} [MetricSpace X] (d : ℝ) :
    HasMinkowskiDimLE (∅ : Set X) d :=
  fun _ _ _ _ => ⟨0, fun _ _ _ => ⟨∅, by simp, by simp⟩⟩

/-- **Non-vacuity of the setting (statement only).** Some noncollapsed `𝔽`-limit exists, for
instance the constant sequence of one compact Ricci flow on `(-1, 0)`. Not proved here: it needs
a compact Ricci flow with its full evolving heat kernel and a conjugate heat flow of vanishing
variance at `0` (the kernel of a flow extending past `0`), the `𝔽`-convergence of a constant
sequence within one correspondence, and the `H_n`-concentration of the limit (Bamler I). -/
def NoncollapsedRFLimitNonemptyStatement : Prop :=
  ∃ (Y₀ τ₀ : ℝ), Nonempty (NoncollapsedRFLimit 1 Y₀ τ₀ 1)

end RicciFlow.Bamler.Structure
