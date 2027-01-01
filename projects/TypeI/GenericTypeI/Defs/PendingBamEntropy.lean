module

public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Geometry.Flow.RicciFlow.Entropy.Nash.Defs
public import DGExt.Analysis.Measure.Wasserstein.Defs
public import DGExt.Analysis.Measure.Wasserstein.Variance
public import DGExt.Analysis.TimeInterval.Genuine

/-!
# Faithful `Prop` previews for Bamler's entropy and heat-kernel bounds

This file records, as `def ... : Prop` (never as an assumed constant), the statements of the
results of R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
arXiv:2008.07093v3
(`HK08-arxiv-3.tex`), that are listed in `the project notes` and `the project notes`
§3.2: the heat-kernel existence/uniqueness package (§2.3), the `W_1` monotonicity (Lemma 2.7),
the variance bounds and `H_n`-centers (Corollaries 3.7 and 3.8, Proposition 3.12), the pointed
Nash entropy (Proposition 5.2), the heat-kernel upper bounds (Theorems 7.1 and 7.2), and the
`ε`-regularity theorem (Theorems 10.2 and 10.3).  Theorem 10.3 is stated on the reconciled domain
`0 < ε ≤ 1`; the source-domain discussion is in the docstring of
`BamEntropyThm10_3Statement`.

The file only states the results.  It proves no theorem of Bamler and contains no unproved
placeholder.  The statements are built on the definitions of the snapshot
`s1-wave1`: `IsHeatKernel`, `IsHeatKernelSmooth`, `IsHeatKernelPositive`,
`IsHeatKernelUnitMass`, `IsHeatKernelSemigroup`, `HasUniqueHeatKernel`,
`conjHeatKernelMeasure`, `pointedNashEntropy`, `pointedWEntropy`, `wassersteinOne`,
`variance`, `varianceSelf`, and `RealTimeInterval.IsGenuine`.

## Numbering (checked against the compiled PDF `sources/BamEntropy/2008.07093v3.pdf`)

The labels in the LaTeX source and the numbers in the PDF are:

* `Def_Variance` = Definition 3.1; `Lem_Var_triangle_inequ_W_1_vs_Var` = Lemma 3.2;
  `Thm_HE_dist` = Theorem 3.5.
* `Cor_conj_HK_monotone` = **Corollary 3.7**, `Cor_HK_monotone_Hn` = **Corollary 3.8**,
  `Prop_exist_H-center` = **Proposition 3.12**.
* `Prop_NN_basic_properties` = **Proposition 5.2**.
* `Thm_HK_Linfty_bound` = **Theorem 7.1**, `Thm_HK_pointwise_Gaussian` = **Theorem 7.2**,
  `Thm_HK_gradient_bound` = Theorem 7.5.
* `Thm_simple_eps_regularity` = **Theorem 10.2**, `Thm_eps_regularity` = **Theorem 10.3**.

The packet text calls Corollary 3.7 "Corollary 3.8"; the PDF and the `\label`/`\ref` chain show
that the variance monotonicity is Corollary 3.7 and the two variance bounds are Corollary 3.8.
Both are stated separately below.

## Faithfulness notes

* Bamler states Lemma 2.7 and Corollaries 3.7/3.8 for **super**-Ricci flows.  The DG/DGExt API of
  the snapshot only has Ricci flows (`SolutionOn` + `IsSolutionOn`); the definitions below are
  therefore the Ricci-flow specialisation.  This is recorded in `the project notes`; it is not a silent
  change of the statement.
* The `W_1` distance and the variance need a metric space.  On a closed connected manifold the
  Riemannian distance of each time slice is finite, so `inducedMetricSpace` is used at the time
  slice at which the measure lives.  The manifold is assumed compact, boundaryless and connected
  throughout, as in the manuscript's standing setting.
* `bamlerHn` is the exact constant `H_n = ((n-1)π²)/2 + 4` displayed after Theorem 3.5.
* The statements quantify over a genuine time interval (`D.IsGenuine`) because DG's
  `RealTimeInterval` alone allows carriers with no interior point.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open MeasureTheory
open DifferentialGeometry
open scoped ENNReal Manifold ContDiff

universe u uE uH

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

local instance instMeasurableSpaceBamler : MeasurableSpace M := borel M

/-- Bamler's dimensional constant `H_n = ((n - 1) π²) / 2 + 4`, displayed after Theorem 3.5 of
arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 502).  The dimension is the `Nat` argument. -/
def bamlerHn (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) * Real.pi ^ 2 / 2 + 4

/-- Sanity check: in dimension three, `H_3 = π² + 4`. -/
theorem bamlerHn_three : bamlerHn 3 = Real.pi ^ 2 + 4 := by
  unfold bamlerHn
  norm_num

/-- `H_n` is positive for every positive dimension. -/
theorem bamlerHn_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bamlerHn n := by
  unfold bamlerHn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_ne_zero Real.pi_ne_zero
  nlinarith

/-- The density measure `v(·, t) dg_t` of a nonnegative function `v` on the time slice `t`. -/
def volumeDensityMeasure {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (v : M → ℝ) : Measure M :=
  (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
    (fun y => ENNReal.ofReal (v y))

/-- The probability measure with density `v(·, t)` with respect to `dg_t`. -/
def volumeDensityProbabilityMeasure {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (v : M → ℝ)
    (h : IsProbabilityMeasure (volumeDensityMeasure (I := I) S t v)) :
    ProbabilityMeasure M :=
  ⟨volumeDensityMeasure (I := I) S t v, h⟩

/-- A family of densities `v(·, t)` on a time set `J` that are smooth, nonnegative, of total mass
one, and solve Bamler's conjugate heat equation
`∂_t v + Δ_{g(t)} v - R v = 0` (equivalently `□* v = 0` for a Ricci flow).

This is the hypothesis of Lemma 2.7 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, lines 403–409).
The source states it for a super-Ricci flow and for `C∞(M × I')`; the DG/DGExt API has Ricci
flows only (`IsSolutionOn`), so this is the Ricci-flow specialisation.  The total-mass condition
`∫ v_i dg_t = 1` is represented by `IsProbabilityMeasure` of the density measure. -/
structure IsConjHeatDensityOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (J : Set ℝ) (v : ℝ → M → ℝ) : Prop where
  /-- The time set is contained in the flow's time interval. -/
  subset_carrier : J ⊆ D.carrier
  /-- The time set is an interval, as in the source's `I' ⊂ I`. -/
  ordConnected : J.OrdConnected
  /-- Joint smoothness of `v` on `J × M`, as in the source's `C∞(M × I')`. -/
  jointSmooth : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
    (fun q : ℝ × M => v q.1 q.2) (J ×ˢ Set.univ)
  /-- Every time slice is smooth. -/
  contMDiff : ∀ t ∈ J, ContMDiff I 𝓘(Real, Real) ∞ (v t)
  /-- Every time slice is nonnegative. -/
  nonneg : ∀ t ∈ J, ∀ y : M, 0 ≤ v t y
  /-- The conjugate heat equation `□* v = 0` on `J`. -/
  equation : ∀ t ∈ J, ∀ y : M,
    HasDerivWithinAt (fun s : ℝ => v s y)
      (-laplacianAt (I := I) (flowG (I := I) S) t (v t) y +
        S.scalar t y * v t y) J t
  /-- The total mass is one at every time in `J`. -/
  isProbability : ∀ t ∈ J, IsProbabilityMeasure (volumeDensityMeasure (I := I) S t (v t))

/-- The conjugate heat kernel measure `ν_{x,t;s}` bundled as a probability measure, using the
unit-mass and positivity results of `DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs`. -/
def conjHeatKernelProba {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x : M) (t s : ℝ) (ht : t ∈ D.carrier) (hs : s ∈ D.carrier) (hst : s ≤ t) :
    ProbabilityMeasure M :=
  ⟨conjHeatKernelMeasure (I := I) S K x t s,
    isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
      (fun x' t' ht' y s' hs' hlt => le_of_lt (hpos x' t' ht' y s' hs' hlt))
      hmass ht hs hst⟩

/-- Definition 3.10 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, lines 528–531): `(z, t)` is an
`H_n`-center of `(x₀, t₀)` if `t ≤ t₀` and
`Var_t(δ_z, ν_{x₀,t₀;t}) ≤ H_n (t₀ - t)`. -/
def IsHnCenter [ConnectedSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → ℝ → M → ℝ → ℝ) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₀ : M) (t₀ : ℝ) (z : M) (t : ℝ)
    (ht : t ∈ D.carrier) (ht₀ : t₀ ∈ D.carrier) (hle : t ≤ t₀) : Prop :=
  letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
  variance (diracProba z)
      (conjHeatKernelProba (I := I) S K hK hpos hmass x₀ t₀ t ht₀ ht hle) ≤
    ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₀ - t))

/-- The existence, uniqueness, smoothness, strict positivity, unit-mass and semigroup package for
the heat kernel of a smooth Ricci flow on a closed connected manifold over a genuine closed or
half-open time interval.

This is the content of §2.3 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, lines 349–375), with the
positivity statement on connected manifolds.  The existence, uniqueness, smoothness, unit mass
and semigroup parts are exactly `HasUniqueHeatKernel`; strict positivity is added as a universal
statement about every smooth heat kernel. -/
def HeatKernelExistenceUniquenessStatement [ConnectedSpace M] : Prop :=
  let _ : CompactSpace M := inferInstance
  let _ : BoundarylessManifold I M := inferInstance
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
    HasUniqueHeatKernel (I := I) S ∧
    ∀ K : M → ℝ → M → ℝ → ℝ,
      IsHeatKernel (I := I) S K → IsHeatKernelSmooth (I := I) D K →
        IsHeatKernelPositive D K


/-- Lemma 2.7 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 403, label
`Lem_monotonicity_W1`): for two nonnegative unit-mass solutions `v₁, v₂` of the conjugate heat
equation on `I' ⊂ I`, the function `t ↦ d^{g_t}_{W_1}(v₁ dg_t, v₂ dg_t)` is nondecreasing; and
for two conjugate heat kernels based at `(x₁, t₀)` and `(x₂, t₀)` one has
`d^{g_t}_{W_1}(ν_{x₁,t₀;t}, ν_{x₂,t₀;t}) ≤ d_{t₀}(x₁, x₂)` for every `t ≤ t₀`.

The first part is stated for Ricci flows (see the file docstring).  The second part uses
`riemannianEDistOf` at time `t₀`, which is the source's `d_{t₀}(x₁, x₂)`, and the `W_1` distance
of the metric `g_t`. -/
def BamEntropyLem2_7RicciStatement [ConnectedSpace M] : Prop :=
  let _ : BoundarylessManifold I M := inferInstance
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (J : Set ℝ), J ⊆ D.carrier →
  ∀ (v₁ v₂ : ℝ → M → ℝ),
    ∀ (h₁ : IsConjHeatDensityOn (I := I) S J v₁),
    ∀ (h₂ : IsConjHeatDensityOn (I := I) S J v₂),
    (∀ (t₁ : ℝ), ∀ (ht₁ : t₁ ∈ J), ∀ (t₂ : ℝ), ∀ (ht₂ : t₂ ∈ J), t₁ ≤ t₂ →
      (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₁)
       wassersteinOne
         (volumeDensityProbabilityMeasure (I := I) S t₁ (v₁ t₁) (h₁.isProbability t₁ ht₁))
         (volumeDensityProbabilityMeasure (I := I) S t₁ (v₂ t₁) (h₂.isProbability t₁ ht₁))) ≤
      (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₂)
       wassersteinOne
         (volumeDensityProbabilityMeasure (I := I) S t₂ (v₁ t₂) (h₁.isProbability t₂ ht₂))
         (volumeDensityProbabilityMeasure (I := I) S t₂ (v₂ t₂) (h₂.isProbability t₂ ht₂)))) ∧
    ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (hK : IsHeatKernel (I := I) S K),
      ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
      ∀ (hpos : IsHeatKernelPositive D K), ∀ (hmass : IsHeatKernelUnitMass (I := I) S K),
      ∀ (x₁ x₂ : M), ∀ (t₀ : ℝ), ∀ (ht₀ : t₀ ∈ D.carrier),
      ∀ (t : ℝ), ∀ (ht : t ∈ D.carrier), ∀ (hle : t ≤ t₀),
        letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
        wassersteinOne
            (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t ht₀ ht hle)
            (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ t ht₀ ht hle) ≤
          riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂

/-- The packet name `BamEntropyLem2_7Statement` for `BamEntropyLem2_7RicciStatement`.  This is the
**Ricci-flow specialisation** of Bamler's Lemma 2.7; the snapshot has no super-Ricci-flow
predicate.  Author sign-off for the super-Ricci generality is required (see `the project notes` §6.1
and §7.1). -/
def BamEntropyLem2_7Statement [ConnectedSpace M] : Prop :=
  BamEntropyLem2_7RicciStatement (E := E) (H := H) (I := I) (M := M)

/-- Corollary 3.7 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 506, label
`Cor_conj_HK_monotone`): for two nonnegative unit-mass solutions `v₁, v₂` of the conjugate heat
equation, the function `t ↦ Var_t(v₁ dg_t, v₂ dg_t) + H_n t` is nondecreasing.

The packet calls this "Corollary 3.8"; the compiled PDF numbers it Corollary 3.7. -/
def BamEntropyCor3_7RicciStatement [ConnectedSpace M] : Prop :=
  let _ : BoundarylessManifold I M := inferInstance
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (J : Set ℝ), J ⊆ D.carrier →
  ∀ (v₁ v₂ : ℝ → M → ℝ),
    ∀ (h₁ : IsConjHeatDensityOn (I := I) S J v₁),
    ∀ (h₂ : IsConjHeatDensityOn (I := I) S J v₂),
    (∀ (t₁ : ℝ), ∀ (ht₁ : t₁ ∈ J), ∀ (t₂ : ℝ), ∀ (ht₂ : t₂ ∈ J), t₁ ≤ t₂ →
      (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₁)
       variance
           (volumeDensityProbabilityMeasure (I := I) S t₁ (v₁ t₁) (h₁.isProbability t₁ ht₁))
           (volumeDensityProbabilityMeasure (I := I) S t₁ (v₂ t₁) (h₂.isProbability t₁ ht₁))) ≤
      (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₂)
       variance
           (volumeDensityProbabilityMeasure (I := I) S t₂ (v₁ t₂) (h₁.isProbability t₂ ht₂))
           (volumeDensityProbabilityMeasure (I := I) S t₂ (v₂ t₂) (h₂.isProbability t₂ ht₂)) +
         ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁))))

/-- The packet name `BamEntropyCor3_7Statement` for `BamEntropyCor3_7RicciStatement`.  This is the
**Ricci-flow specialisation** of Bamler's Corollary 3.7; the snapshot has no super-Ricci-flow
predicate.  Author sign-off for the super-Ricci generality is required (see `the project notes` §6.1
and §7.1). -/
def BamEntropyCor3_7Statement [ConnectedSpace M] : Prop :=
  BamEntropyCor3_7RicciStatement (E := E) (H := H) (I := I) (M := M)

/-- Corollary 3.8 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 516, label
`Cor_HK_monotone_Hn`): for any two points `x₁, x₂` and any `t₀ ∈ I`,
`Var_t(ν_{x₁,t₀;t}, ν_{x₂,t₀;t}) ≤ d²_{t₀}(x₁, x₂) + H_n (t₀ - t)` and
`Var_t(ν_{x₁,t₀;t}) ≤ H_n (t₀ - t)` for every `t ≤ t₀`.

The first bound uses `variance` between the two conjugate heat kernel measures; the second uses
the one-argument `varianceSelf`.  The square of the time-`t₀` Riemannian distance is written as
`((riemannianEDistOf g_{t₀} x₁ x₂).toReal) ^ 2`, the real distance (finite on a closed connected
manifold) squared. -/
def BamEntropyCor3_8RicciStatement [ConnectedSpace M] : Prop :=
  let _ : BoundarylessManifold I M := inferInstance
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (hpos : IsHeatKernelPositive D K), ∀ (hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x₁ x₂ : M), ∀ (t₀ : ℝ), ∀ (ht₀ : t₀ ∈ D.carrier),
  ∀ (t : ℝ), ∀ (ht : t ∈ D.carrier), ∀ (hle : t ≤ t₀),
    (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
     variance
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t ht₀ ht hle)
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ t ht₀ ht hle) ≤
      ENNReal.ofReal
        (((riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal) ^ 2 +
          bamlerHn (Module.finrank ℝ E) * (t₀ - t))) ∧
    (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
     varianceSelf
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t ht₀ ht hle) ≤
      ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₀ - t)))

/-- The exact Corollary 3.8 variance bounds, under the Ricci-flow specialisation
(`BamEntropyCor3_8RicciStatement`).  The packet-named `BamEntropyCor3_8Statement` below also
contains Proposition 3.12, as the packet requested. -/
def BamEntropyCor3_8VarianceStatement [ConnectedSpace M] : Prop :=
  BamEntropyCor3_8RicciStatement (E := E) (H := H) (I := I) (M := M)

/-- Proposition 3.12 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 538, label
`Prop_exist_H-center`): given `(x₀, t₀)` and `t ≤ t₀`, there is a point `z` such that `(z, t)` is
an `H_n`-center of `(x₀, t₀)`, and any two such points satisfy
`d_t(z₁, z₂) ≤ 2 √(H_n (t₀ - t))`.

The distance is the Riemannian distance of the time-`t` metric. -/
def BamEntropyProp3_12Statement [ConnectedSpace M] : Prop :=
  let _ : BoundarylessManifold I M := inferInstance
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (hpos : IsHeatKernelPositive D K), ∀ (hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x₀ : M), ∀ (t₀ : ℝ), ∀ (ht₀ : t₀ ∈ D.carrier),
  ∀ (t : ℝ), ∀ (ht : t ∈ D.carrier), ∀ (hle : t ≤ t₀),
    (∃ z : M, IsHnCenter (I := I) S K hK hpos hmass x₀ t₀ z t ht ht₀ hle) ∧
    (∀ z₁ z₂ : M,
      IsHnCenter (I := I) S K hK hpos hmass x₀ t₀ z₁ t ht ht₀ hle →
      IsHnCenter (I := I) S K hK hpos hmass x₀ t₀ z₂ t ht ht₀ hle →
        letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
        dist z₁ z₂ ≤ 2 * Real.sqrt (bamlerHn (Module.finrank ℝ E) * (t₀ - t)))

/-- The packet-named `BamEntropyCor3_8Statement`: exactly Corollary 3.8
(`BamEntropyCor3_8VarianceStatement`).  Proposition 3.12 is separate and also combined under
`BamEntropyCor3_8AndProp3_12Statement`. -/
def BamEntropyCor3_8Statement [ConnectedSpace M] : Prop :=
  BamEntropyCor3_8VarianceStatement (E := E) (H := H) (I := I) (M := M)

/-- Separate combined preview of exact Corollary 3.8 and exact Proposition 3.12. -/
def BamEntropyCor3_8AndProp3_12Statement [ConnectedSpace M] : Prop :=
  BamEntropyCor3_8Statement (E := E) (H := H) (I := I) (M := M) ∧
  BamEntropyProp3_12Statement (E := E) (H := H) (I := I) (M := M)

/-! ## The pointed Nash entropy (Proposition 5.2) -/

/-- The conjugate heat kernel potential as a function of the backward scale `τ`:
`y ↦ conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ)`. -/
def conjHeatKernelPotentialFamily {D : RealTimeInterval}
    (_S : SolutionOn (I := I) (M := M) D)
    (K : M → ℝ → M → ℝ → ℝ) (x₀ : M) (t₀ : ℝ) (τ : ℝ) : M → ℝ :=
  fun y => conjHeatKernelPotential E K x₀ t₀ y (t₀ - τ)

/-- The integrand `|Ric + ∇² f - (1/(2τ)) g|²` of Proposition 5.2 (5.5), evaluated at `y`.  The
Hessian is DG's `hessianSec` of the potential; a smoothness proof for the potential is passed
explicitly (it is a consequence of `IsHeatKernelSmooth` and positivity, see `the project notes`). -/
def nashDissipationIntegrand {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → ℝ → M → ℝ → ℝ) (x₀ : M) (t₀ τ : ℝ)
    (hf : ContMDiff I 𝓘(Real, Real) ∞ (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ))
    (y : M) : ℝ :=
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  let g := S.base.metric (t₀ - τ)
  let Hess := hessianSec (I := I) (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g)
    (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ) hf
  normSq0S (I := I) g y 2
    (metricRicciAt (I := I) g y + Hess y -
      (1 / (2 * τ)) • (metricTensorField (I := I) g y))

/-- Proposition 5.2 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 987, label
`Prop_NN_basic_properties`), verbatim: continuity of `N_{x₀,t₀}(τ)` for `τ ≥ 0`; and, if
`R(·, t₀ - τ) ≥ R_min`, for `τ > 0` the identities (5.3)–(5.6) and the two-sided comparison
(5.7).

The derivative identities use DG's `pointedWEntropy` for `W[g_{t₀-τ}, f_{t₀-τ}, τ]` and
`nashDissipationIntegrand` for the squared norm in (5.5).  The second line is the source's
`-n/(2τ) + R_min ≤ dN/dτ ≤ 0`; the last block is (5.7), with the domain condition
`0 < 1 - (2/n) R_min (τ₂ - τ₁)` making the logarithm's argument positive (the source's
logarithm is only defined there).  The `_hpot` hypothesis is an extra regularity witness, not a
source hypothesis; it is recorded in `the project notes`. -/
def BamEntropyProp5_2Statement [ConnectedSpace M] : Prop :=
  let _ : CompactSpace M := inferInstance
  let _ : BoundarylessManifold I M := inferInstance
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (_hpos : IsHeatKernelPositive D K),
  ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x₀ : M), ∀ (t₀ : ℝ), ∀ (_ht₀ : t₀ ∈ D.carrier),
  ∀ (_hn : 0 < Module.finrank ℝ E),
  ∀ (_hpot : (∀ (τ : ℝ), 0 < τ → t₀ - τ ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞
        (conjHeatKernelPotentialFamily (I := I) S K x₀ t₀ τ))),
    (pointedNashEntropy (I := I) S K x₀ t₀ 0 = 0) ∧
    (∀ (τ : ℝ), 0 ≤ τ → t₀ - τ ∈ D.carrier →
      ContinuousWithinAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ')
        {τ' : ℝ | 0 ≤ τ' ∧ t₀ - τ' ∈ D.carrier} τ) ∧
    (∀ (Rmin : ℝ),
      (∀ τ : ℝ, 0 < τ → t₀ - τ ∈ D.carrier →
        ∀ y : M, Rmin ≤ S.scalar (t₀ - τ) y) →
      (∀ (τ : ℝ), ∀ (hτ : 0 < τ), ∀ (hreg : t₀ - τ ∈ D.regular),
        have hmem : t₀ - τ ∈ D.carrier := D.regular_subset hreg
        (pointedNashEntropy (I := I) S K x₀ t₀ 0 = 0) ∧
        HasDerivAt (fun τ' : ℝ => τ' * pointedNashEntropy (I := I) S K x₀ t₀ τ')
          (pointedWEntropy (I := I) S K x₀ t₀ τ) τ ∧
        pointedWEntropy (I := I) S K x₀ t₀ τ ≤ 0 ∧
        HasDerivAt
          (fun τ' : ℝ =>
            deriv (fun τ'' : ℝ => τ'' * pointedNashEntropy (I := I) S K x₀ t₀ τ'') τ')
          (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ
              (_hpot τ hτ hmem) y
            ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) τ ∧
        (-2 * τ * ∫ y, nashDissipationIntegrand (I := I) S K x₀ t₀ τ
            (_hpot τ hτ hmem) y
          ∂conjHeatKernelMeasure (I := I) S K x₀ t₀ (t₀ - τ)) ≤ 0 ∧
        (∃ dN : ℝ,
          HasDerivAt (fun τ' : ℝ => pointedNashEntropy (I := I) S K x₀ t₀ τ') dN τ ∧
          -((Module.finrank ℝ E : ℝ) / (2 * τ)) + Rmin ≤ dN ∧ dN ≤ 0)) ∧
      (∀ (τ₁ τ₂ : ℝ), 0 < τ₁ → τ₁ ≤ τ₂ →
        t₀ - τ₁ ∈ D.carrier → t₀ - τ₂ ∈ D.carrier →
        (∀ u : ℝ, u ∈ D.carrier → t₀ - τ₂ ≤ u → u ≤ t₀ - τ₁ →
          ∀ y : M, Rmin ≤ S.scalar u y) →
        0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ₁) →
        pointedNashEntropy (I := I) S K x₀ t₀ τ₁ -
            (Module.finrank ℝ E : ℝ) / 2 *
              Real.log (τ₂ / τ₁ *
                (1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (τ₂ - τ₁))) ≤
          pointedNashEntropy (I := I) S K x₀ t₀ τ₂ ∧
        pointedNashEntropy (I := I) S K x₀ t₀ τ₂ ≤
          pointedNashEntropy (I := I) S K x₀ t₀ τ₁))

end FixedManifold

/-! ## Upper bounds on the heat kernel (Theorems 7.1 and 7.2) -/

/-- Theorem 7.1 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 1297, label
`Thm_HK_Linfty_bound`): if `[s,t] ⊂ I` and `R ≥ R_min` on `M × [s,t]`, then
`K(x,t;y,s) ≤ C(R_min(t-s)) (t-s)^{-n/2} exp(-N_{x,t}(t-s))`, with
`C(R_min(t-s)) = C₀ (n - R_min(t-s))^{n/2}` for a dimensional constant `C₀(n) < ∞`.

The existential `C₀` precedes all manifold and flow binders, so it depends only on the
dimension `n`.  The nonnegative-base hypothesis `0 ≤ n - R_min*(t-s)` is an explicit
real-power domain condition. -/
def BamEntropyThm7_1LinftyStatement (n : ℕ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (_hpos : IsHeatKernelPositive D K), ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x : M), ∀ (t : ℝ), ∀ (_ht : t ∈ D.carrier),
  ∀ (y : M), ∀ (s : ℝ), ∀ (_hs : s ∈ D.carrier), ∀ (_hst : s < t),
  ∀ (Rmin : ℝ),
    (∀ u : ℝ, u ∈ D.carrier → s ≤ u → u ≤ t → ∀ z : M, Rmin ≤ S.scalar u z) →
    (0 ≤ (Module.finrank ℝ E : ℝ) - Rmin * (t - s)) →
    K x t y s ≤
      C₀ * Real.rpow ((Module.finrank ℝ E : ℝ) - Rmin * (t - s))
        ((Module.finrank ℝ E : ℝ) / 2) /
      Real.rpow (t - s) ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-pointedNashEntropy (I := I) S K x t (t - s))

section Helpers72

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

/-- The real Riemannian distance at time `t`, used in the Gaussian bound of Theorem 7.2. -/
def riemannianDistReal {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x y : M) : ℝ :=
  (riemannianEDistOf (I := I) (S.base.metric t) x y).toReal

/-- The pointwise Gaussian bound (7.3) of Theorem 7.2, with the constant `C` and the
`H_n`-center `z` as parameters. -/
def heatKernelGaussianBound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → ℝ → M → ℝ → ℝ)
    (x : M) (t : ℝ) (y : M) (s : ℝ) (z : M) (ε C : ℝ) : Prop :=
  K x t y s ≤ C * Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) /
    Real.rpow (t - s) ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-(riemannianDistReal (I := I) S s z y) ^ 2 / ((8 + ε) * (t - s)))

/-- The product Gaussian bound (7.4) of Theorem 7.2, with the constant `C` as a parameter. -/
def heatKernelGaussianProductBound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → ℝ → M → ℝ → ℝ)
    (x : M) (t : ℝ) (y y' : M) (s : ℝ) (ε C : ℝ) : Prop :=
  K x t y s * K x t y' s ≤
    C * Real.exp (-2 * pointedNashEntropy (I := I) S K x t (t - s)) /
      Real.rpow (t - s) (Module.finrank ℝ E : ℝ) *
      Real.exp (-(riemannianDistReal (I := I) S s y y') ^ 2 / ((8 + ε) * (t - s)))

/-- The pointwise Gaussian bound (7.3) with `N_{x,t}(t-s)` replaced by `N_{y₀,s₀}(r²)`, as in
the "Moreover" clause of Theorem 7.2. -/
def heatKernelGaussianBoundAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → ℝ → M → ℝ → ℝ)
    (y₀ : M) (s₀ r : ℝ) (x : M) (t : ℝ) (y : M) (s : ℝ) (z : M) (ε C : ℝ) : Prop :=
  K x t y s ≤ C * Real.exp (-pointedNashEntropy (I := I) S K y₀ s₀ (r ^ 2)) /
    Real.rpow (t - s) ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-(riemannianDistReal (I := I) S s z y) ^ 2 / ((8 + ε) * (t - s)))

/-- The product Gaussian bound (7.4) with `N_{x,t}(t-s)` replaced by `N_{y₀,s₀}(r²)`. -/
def heatKernelGaussianProductBoundAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : M → ℝ → M → ℝ → ℝ)
    (y₀ : M) (s₀ r : ℝ) (x : M) (t : ℝ) (y y' : M) (s : ℝ) (ε C : ℝ) : Prop :=
  K x t y s * K x t y' s ≤
    C * Real.exp (-2 * pointedNashEntropy (I := I) S K y₀ s₀ (r ^ 2)) /
      Real.rpow (t - s) (Module.finrank ℝ E : ℝ) *
      Real.exp (-(riemannianDistReal (I := I) S s y y') ^ 2 / ((8 + ε) * (t - s)))

end Helpers72

/-- Theorem 7.2 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 1308, label
`Thm_HK_pointwise_Gaussian`): the pointwise Gaussian bound (7.3) and the product bound (7.4)
around an `H_n`-center `(z,s)`, and the replacement of `N_{x,t}(t-s)` by `N_{y,s}(r²)` when
`[s-r²,t] ⊂ I` and `r² ≥ ε(t-s)`.

The constant function `Cfun(R_min(t-s), ε)` precedes all manifold and flow binders, so it
depends only on the dimension `n`, `R_min(t-s)`, and `ε`. -/
def BamEntropyThm7_2Statement (n : ℕ) : Prop :=
  ∃ Cfun : ℝ → ℝ → ℝ, (∀ a b : ℝ, 0 < Cfun a b) ∧
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (_hpos : IsHeatKernelPositive D K), ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (s : ℝ), ∀ (_hs : s ∈ D.carrier),
  ∀ (t : ℝ), ∀ (_ht : t ∈ D.carrier), ∀ (_hst : s < t),
  ∀ (Rmin : ℝ),
    (∀ u : ℝ, u ∈ D.carrier → s ≤ u → u ≤ t → ∀ w : M, Rmin ≤ S.scalar u w) →
    ∀ (ε : ℝ), 0 < ε →
      (∀ (x : M), ∀ (y y' : M), ∀ (z : M),
        IsHnCenter (I := I) S K _hK _hpos _hmass x t z s _hs _ht _hst.le →
        heatKernelGaussianBound (I := I) S K x t y s z ε (Cfun (Rmin * (t - s)) ε) ∧
        heatKernelGaussianProductBound (I := I) S K x t y y' s ε
          (Cfun (Rmin * (t - s)) ε)) ∧
      (∀ (r : ℝ), ε * (t - s) ≤ r ^ 2 →
        (∀ u : ℝ, s - r ^ 2 ≤ u → u ≤ t → u ∈ D.carrier) →
        ∀ (x : M), ∀ (y y' : M), ∀ (z : M),
          IsHnCenter (I := I) S K _hK _hpos _hmass x t z s _hs _ht _hst.le →
          heatKernelGaussianBoundAt (I := I) S K y s r x t y s z ε
            (Cfun (Rmin * (t - s)) ε) ∧
          heatKernelGaussianProductBoundAt (I := I) S K y s r x t y y' s ε
            (Cfun (Rmin * (t - s)) ε))

/-- The packet-named `BamEntropyThm7_1Statement`: exactly Theorem 7.1 `L∞`
(`BamEntropyThm7_1LinftyStatement`).  Theorem 7.2 is separate and also combined under
`BamEntropyThm7_1And7_2Statement`. -/
def BamEntropyThm7_1Statement (n : ℕ) : Prop :=
  BamEntropyThm7_1LinftyStatement.{uE, uH, u} n

/-- Separate combined preview of exact Theorem 7.1 and exact Theorem 7.2. -/
def BamEntropyThm7_1And7_2Statement (n : ℕ) : Prop :=
  BamEntropyThm7_1LinftyStatement.{uE, uH, u} n ∧
  BamEntropyThm7_2Statement.{uE, uH, u} n

/-! ## The `ε`-regularity theorem (Theorems 10.2 and 10.3) -/

section Helpers10

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

/-- The Riemannian norm `|Rm|(x,t)`, computed from `metricRm04At` with `normSq0S`. -/
def rmNormAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4
    (metricRm04At (I := I) (M := M) (S.base.metric t) x))

/-- The conventional parabolic neighborhood
`P(x,t; A, -T⁻, T⁺) = B(x,t,A) × ([t - T⁻, t + T⁺] ∩ I)` of arXiv:2008.07093v3
(`HK08-arxiv-3.tex`, equation after line 1844).  The ball is the time-`t` ball, as in the source. -/
def parabolicNeighborhood {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (x : M) (t A Tm Tp : ℝ) : Set (M × ℝ) :=
  {q | q.2 ∈ D.carrier ∧ t - Tm ≤ q.2 ∧ q.2 ≤ t + Tp ∧
    riemannianEDistOf (I := I) (S.base.metric t) x q.1 < ENNReal.ofReal A}

/-- The curvature scale radius `rrm(x,t) = sup {r > 0 : |Rm| ≤ r^{-2} on P(x,t;r)}` of
arXiv:2008.07093v3, Definition 10.1 (`HK08-arxiv-3.tex`, lines 2199–2202).  The source's
`P(x,t;r)` is the **two-sided** conventional parabolic ball
`P(x,t; r, -r², r²) = B(x,t,r) × ([t-r²,t+r²] ∩ I)`, as stated in `HK08-arxiv-3.tex:267`
and Definition 10.1. -/
def curvatureScaleRadius {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (x : M) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (r : {r : ℝ // 0 < r ∧
    ∀ q ∈ parabolicNeighborhood (I := I) S x t r (r ^ 2) (r ^ 2),
      rmNormAt (I := I) S q.2 q.1 ≤ (r ^ 2)⁻¹}), ENNReal.ofReal r

end Helpers10

/-- Theorem 10.2 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, line 2205, label
`Thm_simple_eps_regularity`): there is a dimensional constant `ε(n) > 0` (uniform across all
`n`-dimensional closed connected manifolds and Ricci flows) such that for `(x,t) ∈ M × I` and
`r > 0` with `[t-r²,t] ⊂ I`, the hypothesis `N_{x,t}(r²) ≥ -ε` implies `rrm(x,t) ≥ ε r`.

This is the exact Theorem 10.2; the stronger `|Rm| ≤ ε r^{-2}` statement is Theorem 10.3
(`Thm_eps_regularity`) below. -/
def BamEntropyThm10_2SimpleStatement (n : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (_hpos : IsHeatKernelPositive D K), ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x : M), ∀ (t : ℝ), ∀ (_ht : t ∈ D.carrier),
  ∀ (r : ℝ), 0 < r →
    (∀ u : ℝ, t - r ^ 2 ≤ u → u ≤ t → u ∈ D.carrier) →
    -ε ≤ pointedNashEntropy (I := I) S K x t (r ^ 2) →
    ENNReal.ofReal (ε * r) ≤ curvatureScaleRadius (I := I) S x t

/-- Theorem 10.3 of arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, lines 2213–2219, label
`Thm_eps_regularity`, with the literal quantifier `∀ ε > 0` on line 2214):
for every dimension `n` and `ε` in the reconciled range `0 < ε ≤ 1`
there is a dimensional constant `δ(n, ε) > 0` (uniform across all `n`-dimensional closed
connected manifolds and Ricci flows) such that `N_{x,t}(r²) ≥ -δ` implies
`|Rm| ≤ ε r^{-2}` on `P(x,t; ε^{-1}r, -(1-ε)r², ε^{-1}r²)` and `N*_{t-r²} ≥ -ε` on
`P(x,t; ε^{-1}r, -(1-ε)r²)`.

**Source domain reconciliation (recorded transparently).** The source states the theorem at
lines 2213–2219 (quantifier `∀ ε > 0` on line 2214) for every `ε > 0`, but its own definition
of the conventional parabolic neighborhood
at line 1846 (`eq_def_par_nbhd`) is
`P(x₀,t₀; A, -T⁻, T⁺) := B(x₀,t₀,A) × ([t₀ - T⁻, t₀ + T⁺] ∩ I)` with the explicit side
condition `T⁻ ≥ 0`.  At Theorem 10.3 the theorem substitutes `T⁻ = (1 - ε) r²`, which is
negative for `ε > 1`; then the displayed time interval is `[t + (ε-1)r², t + ε⁻¹r²]`, a
*forward* window that is empty once `ε > (1 + √5)/2`.  At `ε = 2` it is empty for every
`r > 0`; this is recorded formally by `parabolicNeighborhood_thm10_3_empty_at_two` below.
The proof of the theorem at line 2301 does not use a forward window: its Claim establishes the
one-time bound on `B(xᵢ,1,A) × [θ,1]` for `θ > 0`, i.e. on a *backward* parabolic window ending
at the base time (the time `1` in the normalized proof, corresponding to `t` here).  The
reconciled domain `0 < ε ≤ 1` is exactly the maximal range on which `T⁻ = (1 - ε) r²` is
nonnegative (line 1846).  On this range the backward extent `(1-ε)r²` is at most `r²` and the
forward extent `ε⁻¹r²` is at least `r²`, so both windows are genuine nonempty
backward-forward windows around `t` (see `parabolicNeighborhood_thm10_3_mem_self`), and the
`[θ,1]` Claim in the proof at line 2301 is precisely a backward-window estimate of the same
kind.  The `N*_{t-r²}` in the second conclusion is the one-time base argument of the
star-entropy (line 2219), kept exactly as in the source; it is not a second time coordinate
of `P`. -/
def BamEntropyThm10_3Statement (n : ℕ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ), ∀ (_hK : IsHeatKernel (I := I) S K),
  ∀ (_hsm : IsHeatKernelSmooth (I := I) D K),
  ∀ (_hpos : IsHeatKernelPositive D K), ∀ (_hmass : IsHeatKernelUnitMass (I := I) S K),
  ∀ (x : M), ∀ (t : ℝ), ∀ (_ht : t ∈ D.carrier),
  ∀ (r : ℝ), 0 < r →
    (∀ u : ℝ, t - r ^ 2 ≤ u → u ≤ t → u ∈ D.carrier) →
    -δ ≤ pointedNashEntropy (I := I) S K x t (r ^ 2) →
      (∀ q ∈ parabolicNeighborhood (I := I) S x t (ε⁻¹ * r) ((1 - ε) * r ^ 2)
          (ε⁻¹ * r ^ 2),
        rmNormAt (I := I) S q.2 q.1 ≤ ε * (r ^ 2)⁻¹) ∧
      (∀ q ∈ parabolicNeighborhood (I := I) S x t (ε⁻¹ * r) ((1 - ε) * r ^ 2) 0,
        -ε ≤ pointedNashEntropyStar (I := I) S K (t - r ^ 2) q.1 q.2)

/-- Sanity lemma recording the literal `ε = 2` domain failure of the source's Theorem 10.3
window: with `T⁻ = (1 - 2) r² = -r²` and `T⁺ = 0`, the time condition
`t + r² ≤ q.2 ≤ t` is contradictory, so the parabolic neighborhood is empty for every `r > 0`.
This makes explicit in Lean why the source's `∀ ε > 0` quantifier cannot be read literally
against the definition at `HK08-arxiv-3.tex:1846`; cf. the docstring of
`BamEntropyThm10_3Statement`. -/
theorem parabolicNeighborhood_thm10_3_empty_at_two
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (x : M) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    parabolicNeighborhood (I := I) S x t ((2 : ℝ)⁻¹ * r) ((1 - (2 : ℝ)) * r ^ 2) 0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro q hq
  have h1 : t + r ^ 2 ≤ q.2 := by
    have hcoef : (1 - (2 : ℝ)) * r ^ 2 = -r ^ 2 := by ring
    linarith [hq.2.1, hcoef]
  have h2 : q.2 ≤ t := by linarith [hq.2.2.1]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  linarith

/-- Sanity lemma for the reconciled domain `0 < ε ≤ 1`: both parabolic windows of
Theorem 10.3 are nonempty and contain the base point `(x,t)` whenever `t ∈ D.carrier` and
`r > 0`.  Here `T⁻ = (1-ε)r² ∈ [0, r²)` and `T⁺ = ε⁻¹r² > 0`. -/
theorem parabolicNeighborhood_thm10_3_mem_self
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (x : M) {t : ℝ} (ht : t ∈ D.carrier) {ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr : 0 < r) :
    (x, t) ∈ parabolicNeighborhood (I := I) S x t (ε⁻¹ * r) ((1 - ε) * r ^ 2)
        (ε⁻¹ * r ^ 2) ∧
      (x, t) ∈ parabolicNeighborhood (I := I) S x t (ε⁻¹ * r) ((1 - ε) * r ^ 2) 0 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hTm : 0 ≤ (1 - ε) * r ^ 2 := by nlinarith
  have hTp : 0 < ε⁻¹ * r ^ 2 := mul_pos (inv_pos.mpr hε0) hr2
  have hdist : riemannianEDistOf (I := I) (S.base.metric t) x x <
      ENNReal.ofReal (ε⁻¹ * r) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hε0) hr)
  constructor
  · exact ⟨ht, by linarith, by linarith, hdist⟩
  · exact ⟨ht, by linarith, by linarith, hdist⟩

/-- The packet-named `BamEntropyThm10_2Statement`: exactly PDF Theorem 10.2
(`BamEntropyThm10_2SimpleStatement`).  Exact PDF 10.3 (`Thm_eps_regularity`) is separate and also
combined under `BamEntropyThm10_2And10_3Statement`. -/
def BamEntropyThm10_2Statement (n : ℕ) : Prop :=
  BamEntropyThm10_2SimpleStatement.{uE, uH, u} n

/-- Separate combined preview of exact PDF 10.2 and exact PDF 10.3. -/
def BamEntropyThm10_2And10_3Statement (n : ℕ) : Prop :=
  BamEntropyThm10_2SimpleStatement.{uE, uH, u} n ∧
  BamEntropyThm10_3Statement.{uE, uH, u} n

/-- The strong `Thm_eps_regularity` body (exact PDF Theorem 10.3), under a descriptive name. -/
def BamEntropyThm_eps_regularityStatement (n : ℕ) : Prop :=
  BamEntropyThm10_3Statement.{uE, uH, u} n


end GenericTypeI.PendingPreview
