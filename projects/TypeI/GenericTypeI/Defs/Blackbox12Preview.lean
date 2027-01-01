module

public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Tangent
public import GenericTypeI.Defs.TerminalKernels
public import GenericTypeI.Defs.Blackbox4Preview
public import GenericTypeI.Defs.Blackbox5Preview

/-!
# Black Box 1 & 2 Statement Previews (`def ...Statement : Prop`, NO axioms)

This file records the exact statement shapes (`def ...Statement : Prop`, with **no** axiomatic
declarations) for **Black Box 1** and **Black Box 2** in `the project notes` (items 1 and 2), using the
metric flow pair, correspondence, $\mathbb{F}$-distance, tangent flow, regular part $\mathcal{R}$,
and smooth convergence set $\mathcal{R}^*$ vocabulary from
`DGExt.Geometry.Flow.RicciFlow.MetricFlow.Correspondence` and
`DGExt.Geometry.Flow.RicciFlow.MetricFlow.Tangent`:

## Black Box 1 (BamCompact Theorem 9.21, Invent. Math. 233 (2023), p. 1254)
* `BamCompactThm9_21Statement`: in arXiv:2008.09298v2 (`synthflow31-arxiv-2.tex`), this is
  **Theorem 9.31** (`Thm_smooth_convergence`, lines 5430--5455), where $\mathcal{R}^* :=
  \mathrm{smoothConvergenceSet}$ is defined by **Definition 9.30** (`Def_smooth_convergence`,
  lines 5413--5423; published Definition 9.20, p. 1253).
  Per the author rule (`the project notes` item 1 / Q2), this statement is formulated **strictly on the
  smooth convergence subset $\mathcal{R}^* \subseteq \mathcal{R}^\infty$ ONLY**: it states that
  $\mathcal{R}^*$ is open in $\mathcal{X}^\infty$, $\mathcal{R}^* \subseteq \mathcal{R}^\infty$,
  and the exhaustion time-preserving smooth diffeomorphisms $\psi_i : U_i \to V_i \subseteq
  \mathcal{R}^i$ satisfying the approved parts **(a) and (f)** exist on $\mathcal{R}^*$. The
  equality $\mathcal{R}^* = \mathcal{R}^\infty$ for non-collapsed limits of smooth Ricci flows is
  **not** part of Black Box 1; it is stated separately as `BamStructureThm2_5Statement` and
  `BamStructureThm2_14Statement` in Black Box 2.

## Black Box 2 (BamStructure Section 2, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 449--1140)
* `UpperMinkowskiDimLE`, `UpperParabolicMinkowskiDimLE`: the genuine ball-covering definition of
  upper Minkowski dimension $\dim_{\mathcal{M}} S \le d$ in a metric space and parabolic
  $*$-Minkowski dimension $\dim_{\mathcal{M}^*} S \le d$ in a metric flow, together with the real
  ball-covering theorems `UpperMinkowskiDimLE.eq_empty_of_le_neg_one` and
  `UpperMinkowskiDimLE.compl_eq_univ_of_codim_four_le_three` proving that $\dim_{\mathcal{M}} S \le
  n - 4$ implies $S = \emptyset$ when $n \le 3$.
* `IsClosedRicciFlowPairRepresentation`, `IsNoncollapsedSmoothFLimit`,
  `IsGeneralNoncollapsedSmoothFLimit`: faithful smooth closed Ricci flow hypothesis bundles for
  Section 2.1 (eqs. (2.1)--(2.2), lines 464--476) and Section 2.3 (eqs. (2.11)--(2.13),
  lines 640--657).
* `BamStructureThm2_5Statement` (Theorem 2.5, `Thm_R_RR_star_intro`, lines 534--537): for a
  non-collapsed $\mathbb{F}$-limit of closed $n$-dimensional Ricci flows within a correspondence
  $\mathfrak{C}$, the $\mathbb{F}$-convergence is smooth on all of $\mathcal{R}$, so
  $\mathcal{R}^* = \mathcal{R}$.
* `BamStructureThm2_10Statement` (Theorem 2.10, `Thm_NN_pass_to_limit`, lines 616--622):
  continuity of pointed Nash entropy $\lim_{i \to \infty} \mathcal{N}_{x'_i, t'_i}(\tau) =
  \mathcal{N}_{x'_\infty}(\tau)$ under point convergence $(x'_i, t'_i) \xrightarrow{\mathfrak{C}}
  x'_\infty$, and monotonicity of $\tau \mapsto \mathcal{N}_{x'_\infty}(\tau)$.
* `BamStructureThm2_14Statement` (Theorem 2.14, `Thm_more_general_F_limit`, lines 666--671):
  extension of Theorems 2.1--2.11 (including $\dim_{\mathcal{M}^*} \mathcal{S} \le n - 2$,
  density of $\mathcal{R}$, $\mathcal{R}^* = \mathcal{R}$, and
  Nash entropy limit $\mathcal{N}_{x_\infty}(\tau) = \lim_{i \to \infty}
  \mathcal{N}_{(\mu_{i, t})}(\tau)$) to flows on open intervals $(-T_i, 0)$ with conjugate heat
  flows $(\mu_{i, t})_{t \in (-T_i, 0)}$ satisfying
  $\lim_{t \nearrow 0} \operatorname{Var}(\mu_{i, t}) = 0$ and
  $\mathcal{N}_{(\mu_{i, t})}(\tau_0) \ge -Y_0$.
* `IsSingularSpace`, `SingularSpaceStaticModel`, `BamStructureThm2_16dStatement` (Definition 2.15,
  Theorem 2.16 and part (d), `Thm_static_limit_main` and `Thm_static_limit_main_d`, lines 690--733):
  for a static $\mathbb{F}$-limit $\mathcal{X}_{<0}$ ($\operatorname{Ric} \equiv 0$ on
  $\mathcal{R}$), $\mathcal{X}_{<0}$ is modeled on an $n$-dimensional singular space
  $(X, d, \mathcal{R}_X, g_X)$ satisfying Definition 2.15(1)--(4), properties (a)--(c), and the
  Minkowski dimension bound $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$
  (`UpperMinkowskiDimLE (regXᶜ) ((n : ℝ) - 4)`).
* `SingularSpaceSolitonModel`, `BamStructureThm2_18Statement` (Theorem 2.18,
  `Thm_metric_soliton_limit_main`, lines 746--771): if $\mathcal{N}_{x_\infty}(\tau) \equiv W$ is
  constant on $(0, T_\infty)$, then $(\mathcal{X}_{<0}, (\nu_{x_\infty; t})_{t \in (-T_\infty, 0)})$
  is a metric soliton satisfying all three gradient shrinking soliton equations
  $\operatorname{Ric} + \nabla^2 f - \frac{1}{2\tau} g = 0$,
  $-\tau(R + |\nabla f|^2) + f = W$, $\partial_{\mathfrak{t}} f = |\nabla f|^2$ on $\mathcal{R}$,
  splits as $X \times (-T_\infty, 0)$ along $\partial_{\mathfrak{t}} - \nabla f$ with properties
  (a)--(d), $\mu(\mathcal{S}_X) = 0$, $d\mu = (4\pi)^{-n/2} e^{-f'} dg_X$ on $\mathcal{R}_X$,
  $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$, and $(X, d)$ is either a metric cone or $R > 0$ on
  $\mathcal{R}_X$.
* `BamStructureThm2_37Statement` (Theorem 2.37, `Thm_first_sing_time_intro`, lines 1012--1024):
  for any closed $3$-dimensional Ricci flow $(M, (g_t)_{t \in [0, T)})$ and any terminal point
  $x \in M_T$ (`TerminalKernel`), $\mathcal{N}_{x, T}(\tau)$ is non-increasing with limit
  $\mathcal{N}_{x, T}(0) \in (-\infty, 0]$, any sequence $\tau_i \to 0$ has a subsequence along
  which the parabolically rescaled flows over $(-\tau_i^{-1} T, 0)$ uniformly $\mathbb{F}$-converge
  on compact time-intervals within some correspondence $\mathfrak{C}$ to a metric soliton
  $(\mathcal{X}, (\mu^\infty_t)_{t < 0})$
  with constant Nash entropy $\mathcal{N}_{(\mu^\infty_t)}(\tau) = \mathcal{N}_{x, T}(0)$
  uniformly on compact time-intervals over the **whole** limit interval `P_lim.I`; the
  smooth-regular-set identification and the `SingularSpaceSolitonModel` consequence are **not**
  bundled into the statement but derived from the separate approved results Theorems 2.14 and
  2.18 in `bamStructureThm2_37TangentLimit_unbundled`. There is $\varepsilon_3 > 0$ such that
  $\mathcal{N}_{x, T}(0) \ge -\varepsilon_3$ implies $\mathcal{N}_{x, T}(0) = 0$ and smooth local
  extension of $(g_t|_U)_{t \in [0, T)}$ to $[0, T]$ containing $x$.
* `BamStructureThm2_43Statement` (Theorem 2.43 and Section 2.9, `Thm_SS_empty`, lines 1105--1120):
  in dimension $n \le 3$, for any non-collapsed $\mathbb{F}$-limit $\mathcal{X}$ over
  $(-\infty, 0)$ not isometric to the constant flow on Euclidean space, $\mathcal{R}$ has
  non-negative sectional curvature, all tangent flows at singular points are smooth non-compact
  gradient shrinking solitons with non-negative sectional curvature (isometric to the round
  shrinking cylinder or its $\mathbb{Z}_2$-quotient), $\mathcal{S}_{<0} = \emptyset$
  ($\mathcal{R}_{<0} = \mathcal{X}_{<0}$ and $\mathcal{R}^* = \mathcal{X}_{<0}$), and trajectories
  of $\partial_{\mathfrak{t}}$ are defined on maximal intervals $(-T, 0)$ for $T \in (0, \infty]$.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace GenericTypeI

universe u uE uH

/-! ### Real Minkowski dimension and parabolic $*$-Minkowski dimension -/

/-- Upper Minkowski dimension bound $\dim_{\mathcal{M}} S \le d$ for a subset $S \subseteq X$ of a
pseudo-metric space $(X, \mathrm{dist})$ (Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
Theorem 2.16(d) line 726 and Theorem 2.21 lines 870--873):
for every compact subset $K \subseteq X$ and every exponent $m > d$, there exists $C \ge 0$ such
that for every radius $\sigma \in (0, 1)$, $S \cap K$ can be covered by $N \le C \sigma^{-m}$ metric
balls of radius $\sigma$. -/
def UpperMinkowskiDimLE {X : Type u} [PseudoMetricSpace X] (S : Set X) (d : ℝ) : Prop :=
  ∀ (K : Set X), IsCompact K →
    ∀ m : ℝ, d < m →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ σ ∈ Ioo (0 : ℝ) 1,
          ∃ (N : ℕ) (c : Fin N → X),
            (N : ℝ) ≤ C * σ ^ (-m) ∧
            S ∩ K ⊆ ⋃ j : Fin N, Metric.ball (c j) σ

/-- The empty set $\emptyset \subseteq X$ has upper Minkowski dimension $\le d$ for every
$d \in \mathbb{R}$. -/
theorem upperMinkowskiDimLE_empty {X : Type u} [PseudoMetricSpace X] (d : ℝ) :
    UpperMinkowskiDimLE (∅ : Set X) d := by
  intro _ _ m _
  refine ⟨0, le_rfl, fun σ _ => ⟨0, Fin.elim0, ?_, by simp⟩⟩
  simp

/-- Real ball-covering theorem: if a subset $S \subseteq X$ of a pseudo-metric space satisfies
$\dim_{\mathcal{M}} S \le d$ (`UpperMinkowskiDimLE S d`) with $d \le -1$, then $S = \emptyset$. -/
theorem UpperMinkowskiDimLE.eq_empty_of_le_neg_one
    {X : Type u} [PseudoMetricSpace X] {S : Set X} {d : ℝ}
    (h : UpperMinkowskiDimLE S d) (hd : d ≤ -1) :
    S = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hxS
  have hdm : d < -(1 / 2 : ℝ) := by linarith
  obtain ⟨C, hC_nonneg, hcov⟩ := h {x} isCompact_singleton (-(1 / 2 : ℝ)) hdm
  let a : ℝ := 2 * (C + 1)
  have ha_ge : 2 ≤ a := by dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  have ha2_ge : 4 ≤ a ^ 2 := by nlinarith
  have ha2_pos : 0 < a ^ 2 := by positivity
  let σ : ℝ := (a ^ 2)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr ha2_pos
  have hσ_lt_one : σ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  obtain ⟨N, c, hN_le, hsub⟩ := hcov σ ⟨hσ_pos, hσ_lt_one⟩
  have hx_mem : x ∈ ⋃ j : Fin N, Metric.ball (c j) σ := hsub ⟨hxS, mem_singleton x⟩
  rcases mem_iUnion.mp hx_mem with ⟨j, _⟩
  have hN_pos : 1 ≤ N := Nat.succ_le_of_lt ((Nat.zero_le (j : ℕ)).trans_lt j.isLt)
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  have hpow : σ ^ (-(-(1 / 2 : ℝ))) = a⁻¹ := by
    rw [neg_neg, ← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq ha_pos.le]
  rw [hpow] at hN_le
  have hCa_lt : C * a⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one ha_pos]
    dsimp [a]
    linarith
  linarith

/-- In dimension $n \le 3$, the Minkowski codimension-4 bound
$\dim_{\mathcal{M}}(X \setminus \mathcal{R}_X) \le n - 4$ implies that the singular set
$\mathcal{S}_X = X \setminus \mathcal{R}_X$ is empty, i.e. $\mathcal{R}_X = X$. -/
theorem UpperMinkowskiDimLE.compl_eq_univ_of_codim_four_le_three
    {X : Type u} [PseudoMetricSpace X] {regX : Set X} {n : ℕ}
    (h : UpperMinkowskiDimLE (regXᶜ) ((n : ℝ) - 4)) (hn : n ≤ 3) :
    regX = univ := by
  have hd : (n : ℝ) - 4 ≤ -1 := by
    have hn' : (n : ℝ) ≤ 3 := Nat.cast_le.mpr hn
    linarith
  exact compl_empty_iff.mp (h.eq_empty_of_le_neg_one hd)

/-- Upper parabolic $*$-Minkowski dimension bound $\dim_{\mathcal{M}^*} S \le d$ for a subset
$S \subseteq \mathcal{X}$ of a metric flow $\mathcal{X}$ using $P^*$-parabolic balls
`X.pStarBall (c j) σ` (Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.1,
`Thm_XX_reg_sing_dec_main`, lines 496--501). -/
def UpperParabolicMinkowskiDimLE (X : MetricFlow.{u}) (S : Set X.X) (d : ℝ) : Prop :=
  ∀ (K : Set X.X), @IsCompact X.X X.naturalTopology K →
    ∀ m : ℝ, d < m →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ σ ∈ Ioo (0 : ℝ) 1,
          ∃ (N : ℕ) (c : Fin N → X.X),
            (N : ℝ) ≤ C * σ ^ (-m) ∧
            S ∩ K ⊆ ⋃ j : Fin N, X.pStarBall (c j) σ

/-! ### Black Box 1: BamCompact Theorem 9.21 (Invent. Math. 233 (2023), p. 1254) -/

/-- **Black Box 1** (`the project notes` item 1):
R. H. Bamler, *Compactness theory of the space of Super Ricci flows*, Invent. Math. 233 (2023),
Theorem 9.21(a) and (f), p. 1254 (= arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`,
**Theorem 9.31**, `Thm_smooth_convergence`, lines 5430--5455), where the standing Section 9.4
hypotheses (`BamCompactSec9_4Hypotheses`, lines 5397--5411) hold and
$\mathcal{R}^* := \mathrm{smoothConvergenceSet}$ is defined by **Definition 9.30**
(`Def_smooth_convergence`, lines 5413--5423; published Definition 9.20, p. 1253):
1. $\mathcal{R}^* \subseteq \mathcal{X}^\infty$ is open in `P_lim.X.naturalTopology` and
   $\mathcal{R}^* \subseteq \mathcal{R}^\infty = P_{\lim}.X.\mathrm{regularPartOfDim}\,n$
   (`R_lim.regSet`) (line 5431);
2. `HasExhaustionSmoothConvergence C J R_seq R_lim` holds on $\mathcal{R}^*$ (lines 5432--5439,
   5449--5454): there exists an increasing open exhaustion $U_1 \subseteq U_2 \subseteq \dots
   \subseteq \mathcal{R}^*$ with $\bigcup_{i=1}^\infty U_i = \mathcal{R}^*$, open subsets
   $V_i \subseteq \mathcal{R}^i = (P_i).X.\mathrm{regularPartOfDim}\,n$, time-preserving smooth
   diffeomorphisms $\psi_i : U_i \to V_i$, and $\varepsilon_i \to 0$ satisfying strictly the
   approved parts **(a) and (f)** of Theorem 9.21/9.31 on $\mathcal{R}^*$.

Note: Per `the project notes` item 1 / Q2, this statement is formulated strictly on $\mathcal{R}^*$,
contains only the approved clauses (a) and (f), and does **not** claim $\mathcal{R}^* =
\mathcal{R}^\infty$. -/
def BamCompactThm9_21Statement : Prop :=
  ∀ (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n),
    BamCompactSec9_4Hypotheses n P P_lim C J R_seq R_lim →
      P_lim.X.IsNaturalOpen (smoothConvergenceSet C J R_seq R_lim) ∧
      smoothConvergenceSet C J R_seq R_lim ⊆ P_lim.X.regularPartOfDim n ∧
      smoothConvergenceSet C J R_seq R_lim ⊆ R_lim.regSet ∧
      HasExhaustionSmoothConvergence C J R_seq R_lim

/-! ### Black Box 2: BamStructure Section 2 (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`) -/

/-- Dimensional concentration constant $H_n := \frac{(n - 1)\pi^2}{2} + 4$
(Bamler, Invent. Math. 233 (2023), Theorem 3.36, p. 1154; arXiv:2008.09298v2, line 1559). -/
def hnConcentrationConst (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) * Real.pi ^ 2 / 2 + 4

/-- A metric flow pair $(P, R)$ is represented on its non-zero time domain $P.X.I \setminus \{0\}$
by a smooth closed $n$-dimensional Ricci flow $(M, (g_t)_{t \in D})$ if
$\mathcal{R} = \{x \in \mathcal{X} \mid \mathfrak{t}(x) \neq 0\}$
(`R.regSet = {x : P.X.X | P.X.tf x ≠ 0}`), $P.X$ is $H_n$-concentrated, and there exists a global
chart $C : \mathrm{RegularPointChart}\,P.X\,n\,x_0$ covering all of $\mathcal{R}$
(`C.model.D.carrier = P.X.I \ {0}` and `C.U = R.regSet`) whose spatial manifold `C.model.M` is
compact and connected and whose slice maps
$\phi_t : (C.\mathrm{model}.M, d_{g_t}) \to (\mathcal{X}_t, d_t)$ are global isometries for every
$t \in P.X.I \setminus \{0\}$ (Bamler, arXiv:2008.09298v2, lines 1540--1554 and 4818;
arXiv:2009.03243v2, lines 464--469, 486, and 640--647).

When $0 \notin P.X.I$ (e.g. open intervals $(-T_i, 0)$ in Section 2.3 or $(0, T)$ in Section 2.7),
$P.X.I \setminus \{0\} = P.X.I$ and `R.regSet = univ`. When $0 = \max P.I \in P.X.I$ with
`P.IsPointedAtMax {0} 0` (Section 2.1, `RF-30-arxiv-2.tex` line 486),
$P.X.I \setminus \{0\} = P.X.I \cap \mathrm{Iio}\,0 = (-T_i, 0)$ and
$\mathcal{R} = \mathcal{X}_{<0}$, while $\mathcal{X}_0 = \{x_i\}$ is the pointed final
time-slice. -/
def IsClosedRicciFlowPairRepresentation (n : ℕ)
    (P : MetricFlowPair.{u}) (R : RegularSpacetimePairData P n) : Prop :=
  R.regSet = {x : P.X.X | P.X.tf x ≠ 0} ∧
  P.X.IsHConcentrated (hnConcentrationConst n) ∧
  ∃ (x₀ : P.X.X) (hx₀ : x₀ ∈ R.regSet),
    let C := R.chartAt x₀ hx₀
    @CompactSpace C.model.M C.model.top ∧
    @ConnectedSpace C.model.M C.model.top ∧
    C.model.D.carrier = P.X.I \ {0} ∧
    C.U = R.regSet ∧
    ∀ (t : ℝ) (ht : t ∈ C.model.D.carrier),
      Function.Bijective (C.phiSlice t ht) ∧
      ∀ p₁ p₂ : C.model.M,
        ENNReal.ofReal
          (@dist (P.X.Slice t) (P.X.metric t).toDist
            (C.phiSlice t ht p₁) (C.phiSlice t ht p₂)) =
          riemannianEDistOf (I := C.model.I) (C.model.S.base.metric t) p₁ p₂

/-- Standing hypothesis bundle for Section 2.1--2.2 of R. H. Bamler,
*Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2
(`RF-30-arxiv-2.tex`, lines 464--488):
* each $(P_i, R_i)$ ($i \in \mathbb{N}$) is a smooth closed $n$-dimensional Ricci flow over a
  left-open interval $(-T_i, 0]$ pointed at time $0$ (`IsClosedRicciFlowPairRepresentation`,
  `(P i).X.I = (P i).I`, `IsLeftOpenInterval (P i).I`, `IsGreatest (P i).I 0`,
  `(P i).IsPointedAtMax {0} 0`);
* $(P_i)$ $\mathbb{F}$-converges on compact time-intervals to $P_\infty$ within $\mathfrak{C}$,
  uniform at time $0$ (`0 ∈ J`, eq. (2.1), `eq_F_conv_intro`, line 467), where $P_\infty$ is
  defined over a left-open interval $(-T_\infty, 0]$ and pointed at time $0$
  (`P_lim.X.I = P_lim.I`, `IsLeftOpenInterval P_lim.I`, `IsGreatest P_lim.I 0`,
  `P_lim.IsPointedAtMax {0} 0`);
* $P_\infty.X$ is $H_n$-concentrated and $R_{\lim}.\mathrm{regSet} =
  P_{\lim}.X.\mathrm{regularPartOfDim}\,n$;
* uniform pointed Nash entropy non-collapsing bound $\mathcal{N}_{x_i, 0}(\tau_0) \ge -Y_0$ at scale
  $\tau_0 > 0$ with $-\tau_0 \in P_{\lim}.X.I$ (eq. (2.2), `eq_intro_non_collapsing`, line 474). -/
structure IsNoncollapsedSmoothFLimit (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n) : Prop where
  /-- Each approximating flow $(P_i, R_i)$ is a smooth closed $n$-dimensional Ricci flow on
  $(-T_i, 0) = (P_i).X.I \setminus \{0\}$. -/
  closed_flow_seq : ∀ i : ℕ, IsClosedRicciFlowPairRepresentation n (P i) (R_seq i)
  /-- Each $(P_i)$ is fully defined over its interval $(P_i).I$. -/
  fullyDefined_seq : ∀ i : ℕ, (P i).X.I = (P i).I
  /-- Each $(P_i).I = (-T_i, 0]$ is a left-open interval (line 464). -/
  leftOpen_seq : ∀ i : ℕ, IsLeftOpenInterval (P i).I
  /-- Each $(P_i)$ has maximum time $0$ (`IsGreatest (P i).I 0`, line 464). -/
  isGreatest_zero_seq : ∀ i : ℕ, IsGreatest (P i).I 0
  /-- Each $(P_i)$ is pointed at time $0$ with $\mu_{i, t} = \nu_{x_i, 0; t}$ (lines 464--465). -/
  pointed_zero_seq : ∀ i : ℕ, (P i).IsPointedAtMax {0} 0
  /-- $P_\infty$ is fully defined over its interval $P_{\lim}.I$. -/
  fullyDefined_lim : P_lim.X.I = P_lim.I
  /-- $P_{\lim}.I = (-T_\infty, 0]$ is a left-open interval (line 466). -/
  leftOpen_lim : IsLeftOpenInterval P_lim.I
  /-- The limit flow pair $P_\infty$ has maximum time $0$ (`IsGreatest P_lim.I 0`, line 466). -/
  isGreatest_zero_lim : IsGreatest P_lim.I 0
  /-- The limit flow pair $P_\infty$ is pointed at time $0$ with $\mu^\infty_t = \nu_{x_\infty; t}$
  (line 466). -/
  pointed_zero_lim : P_lim.IsPointedAtMax {0} 0
  /-- The $\mathbb{F}$-convergence (2.1) is uniform at time $0$ (`0 ∈ J`, line 466). -/
  zero_mem_J : (0 : ℝ) ∈ J
  /-- $\mathbb{F}$-convergence on compact time-intervals within $\mathfrak{C}$ (eq. (2.1),
  line 467). -/
  fConverges : FConvergesOnCompactIntervalsWithin P P_lim C J
  /-- The limit metric flow $P_\infty.X$ is $H_n$-concentrated (line 470). -/
  hConcentrated_lim : P_lim.X.IsHConcentrated (hnConcentrationConst n)
  /-- $R_{\lim}.\mathrm{regSet}$ is the $n$-dimensional regular part of $P_\infty.X$. -/
  regSet_lim_eq : R_lim.regSet = P_lim.X.regularPartOfDim n
  /-- Uniform Nash entropy non-collapsing bound $\mathcal{N}_i(\tau_0) \ge -Y_0$ at scale
  $\tau_0 > 0$ (eq. (2.2), line 474). -/
  noncollapsed : ∃ (τ₀ Y₀ : ℝ), 0 < τ₀ ∧ 0 < Y₀ ∧ -τ₀ ∈ P_lim.X.I ∧
    ∀ i : ℕ, NoncollapsedMetricFlowPair (P i) n (R_seq i) 0 τ₀ Y₀

open Classical in
/-- Standing hypothesis bundle for Section 2.3--2.4 (Theorems 2.14, 2.16(d), 2.18) of R. H. Bamler,
*Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2
(`RF-30-arxiv-2.tex`, eqs. (2.11)--(2.13), lines 640--657, 680, 746):
* each $(P_i, R_i)$ ($i \in \mathbb{N}$) is a smooth closed $n$-dimensional Ricci flow defined on
  an open negative time-interval $(-T_i, 0)$ (`(P i).X.I = (P i).I`,
  `IsLeftOpenInterval (P i).X.I`, `(P i).X.I ⊆ Iio 0`, `IsLUB (P i).X.I 0`) with conjugate heat
  flow $(\mu_{i, t})_{t \in (-T_i, 0)}$ satisfying
  $\lim_{t \nearrow 0} \operatorname{Var}(\mu_{i, t}) = 0$ (lines 640--641);
* $(P_i)$ $\mathbb{F}$-converges on compact time-intervals to $P_\infty$ within $\mathfrak{C}$
  (eq. (2.11), `eq_F_conv_intro_open_t_i`, line 645), where $P_\infty$ is defined over an open
  negative time-interval $(-T_\infty, 0)$ (`P_lim.X.I = P_lim.I`, `IsLeftOpenInterval P_lim.X.I`,
  `P_lim.X.I ⊆ Iio 0`, `IsLUB P_lim.X.I 0`, `(0 : ℝ) ∉ P_lim.X.I`, lines 647, 680, 746);
* $P_\infty.X$ is $H_n$-concentrated and $R_{\lim}.\mathrm{regSet} =
  P_{\lim}.X.\mathrm{regularPartOfDim}\,n$;
* uniform Nash entropy non-collapsing bound $\mathcal{N}_{(\mu_{i, t})}(\tau_0) \ge -Y_0$ at scale
  $\tau_0 > 0$ with $-\tau_0 \in P_{\lim}.X.I$ (eq. (2.13),
  `eq_intro_non_collapsing_more_general`, line 656). -/
structure IsGeneralNoncollapsedSmoothFLimit (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n) : Prop where
  /-- Each approximating flow $(P_i, R_i)$ is a smooth closed $n$-dimensional Ricci flow. -/
  closed_flow_seq : ∀ i : ℕ, IsClosedRicciFlowPairRepresentation n (P i) (R_seq i)
  /-- Each $P_i$ is fully defined over its interval $(P_i).I$ (line 640). -/
  fullyDefined_seq : ∀ i : ℕ, (P i).X.I = (P i).I
  /-- Each $(P_i).X.I = (-T_i, 0)$ is a left-open interval (line 640). -/
  leftOpen_seq : ∀ i : ℕ, IsLeftOpenInterval (P i).X.I
  /-- Each $(P_i).X.I = (-T_i, 0) \subseteq (-\infty, 0)$ (line 640). -/
  subset_Iio_zero_seq : ∀ i : ℕ, (P i).X.I ⊆ Iio 0
  /-- $\sup (P_i).X.I = 0$ for each $i \in \mathbb{N}$ (line 640). -/
  lub_I_seq : ∀ i : ℕ, IsLUB (P i).X.I 0
  /-- $P_\infty$ is fully defined over its interval $P_{\lim}.I$ (line 647). -/
  fullyDefined_lim : P_lim.X.I = P_lim.I
  /-- The limit time domain $P_{\lim}.X.I = (-T_\infty, 0)$ is a left-open interval (line 647). -/
  leftOpen_lim : IsLeftOpenInterval P_lim.X.I
  /-- The limit time domain satisfies $P_{\lim}.X.I = (-T_\infty, 0) \subseteq (-\infty, 0)$
  (lines 647, 680). -/
  subset_Iio_zero_lim : P_lim.X.I ⊆ Iio 0
  /-- $\sup P_{\lim}.X.I = 0$ (`IsLUB P_lim.X.I 0`, lines 647, 746). -/
  lub_I_lim : IsLUB P_lim.X.I 0
  /-- $(0 : \mathbb{R}) \notin P_{\lim}.X.I$ (so $P_{\lim}$ is defined strictly over negative
  times $(-T_\infty, 0)$, lines 647, 680, 746). -/
  zero_not_mem_I_lim : (0 : ℝ) ∉ P_lim.X.I
  /-- Asymptotically vanishing variance $\lim_{t \nearrow 0} \operatorname{Var}(\mu_{i, t}) = 0$
  for each $i \in \mathbb{N}$ (line 641). -/
  tendsto_var_zero : ∀ i : ℕ,
    Tendsto (fun t : ℝ =>
      if ht : t ∈ (P i).X.I then
        variance ((P i).mu t ht) ((P i).mu t ht)
      else 0) (𝓝[<] 0) (𝓝 0)
  /-- $\mathbb{F}$-convergence on compact time-intervals within $\mathfrak{C}$ (eq. (2.11),
  line 645). -/
  fConverges : FConvergesOnCompactIntervalsWithin P P_lim C J
  /-- The limit metric flow $P_\infty.X$ is $H_n$-concentrated (line 647). -/
  hConcentrated_lim : P_lim.X.IsHConcentrated (hnConcentrationConst n)
  /-- $R_{\lim}.\mathrm{regSet}$ is the $n$-dimensional regular part of $P_\infty.X$. -/
  regSet_lim_eq : R_lim.regSet = P_lim.X.regularPartOfDim n
  /-- Uniform Nash entropy non-collapsing bound $\mathcal{N}_{(\mu_{i, t})}(\tau_0) \ge -Y_0$
  (eq. (2.13), line 656). -/
  noncollapsed : ∃ (τ₀ Y₀ : ℝ), 0 < τ₀ ∧ 0 < Y₀ ∧ -τ₀ ∈ P_lim.X.I ∧
    ∀ i : ℕ, NoncollapsedMetricFlowPair (P i) n (R_seq i) 0 τ₀ Y₀

/-- **Black Box 2 (a): BamStructure Theorem 2.5**
(R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Theorem 2.5, `Thm_R_RR_star_intro`, lines 534--537):
"The $\mathbb{F}$-convergence (2.1) is smooth on all of $\mathcal{R}$. So, using the terminology
from [BamCompact], we have $\mathcal{R}^* = \mathcal{R}$." -/
def BamStructureThm2_5Statement : Prop :=
  ∀ (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n),
    IsNoncollapsedSmoothFLimit n P P_lim C J R_seq R_lim →
      smoothConvergenceSet C J R_seq R_lim = R_lim.regSet

/-- **Black Box 2 (b): BamStructure Theorem 2.10**
(R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Theorem 2.10, `Thm_NN_pass_to_limit`, lines 616--622):
For any sequence $(x'_i, t'_i) \in M_i \times (-T_i, 0]$ and $x'_\infty \in \mathcal{X}_{t'_\infty}$
such that $(x'_i, t'_i) \xrightarrow{\mathfrak{C}} x'_\infty$ (`PointConvergesWithin`), for any
$\tau > 0$ with $t'_\infty - \tau \in P_{\lim}.X.I$ (i.e. $t'_\infty - \tau > -T_\infty$), we have
$$\lim_{i \to \infty} \mathcal{N}_{x'_i, t'_i}(\tau) = \mathcal{N}_{x'_\infty}(\tau),$$
and in particular $\tau \mapsto \mathcal{N}_{x'_\infty}(\tau)$ is non-increasing in $\tau$. -/
def BamStructureThm2_10Statement : Prop :=
  ∀ (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n),
    IsNoncollapsedSmoothFLimit n P P_lim C J R_seq R_lim →
      (∀ (x' : ∀ i : ℕ, (P i).X.X) (x'_lim : P_lim.X.X),
        PointConvergesWithin C.toSeqCorrespondence J x' x'_lim →
        ∀ τ : ℝ, 0 < τ → P_lim.X.tf x'_lim - τ ∈ P_lim.X.I →
          Tendsto (fun i : ℕ => (R_seq i).toRegularSpacetimeData.pointedNashEntropy (x' i) τ)
            atTop (𝓝 (R_lim.toRegularSpacetimeData.pointedNashEntropy x'_lim τ))) ∧
      (∀ (x'_lim : P_lim.X.X) (τ₁ τ₂ : ℝ),
        0 < τ₁ → τ₁ ≤ τ₂ →
        P_lim.X.tf x'_lim - τ₁ ∈ P_lim.X.I →
        P_lim.X.tf x'_lim - τ₂ ∈ P_lim.X.I →
          R_lim.toRegularSpacetimeData.pointedNashEntropy x'_lim τ₂ ≤
            R_lim.toRegularSpacetimeData.pointedNashEntropy x'_lim τ₁)

/-- **Black Box 2 (c): BamStructure Theorem 2.14**
(R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Theorem 2.14, `Thm_more_general_F_limit`, lines 666--671):
Under `IsGeneralNoncollapsedSmoothFLimit` (open time-intervals $(-T_i, 0)$ with conjugate heat
flows $(\mu_{i, t})_{t \in (-T_i, 0)}$ satisfying
$\lim_{t \nearrow 0} \operatorname{Var}(\mu_{i, t}) = 0$ and
$\mathcal{N}_{(\mu_{i, t})}(\tau_0) \ge -Y_0$), all theorems of Sections 2.1--2.2 hold:
* Theorem 2.1 (`Thm_XX_reg_sing_dec_main`, line 496): $\dim_{\mathcal{M}^*} \mathcal{S} \le n - 2$
  (`UpperParabolicMinkowskiDimLE P_lim.X P_lim.X.singularPart ((n : ℝ) - 2)`);
* Theorem 2.3(a),(b) (`Thm_XX_reg_determines_XX_intro`, lines 515--516): $\mathcal{R}$ is dense in
  $(\mathcal{X}, \mathcal{T})$ and $\mu^\infty_t(\mathcal{S}_t) = 0$ for all $t \in P_{\lim}.X.I$;
* Theorem 2.5 (`Thm_R_RR_star_intro`, lines 534--537): $\mathcal{R}^* = \mathcal{R}$;
* Theorem 2.10 (`Thm_NN_pass_to_limit`, lines 616--620, 669--671): pointed Nash entropy passes to
  the limit along converging point sequences, and for every $\tau > 0$ with
  $-\tau \in P_{\lim}.X.I$,
  $$\mathcal{N}_{(\mu^\infty_t)}(\tau) = \lim_{i \to \infty} \mathcal{N}_{(\mu_{i, t})}(\tau).$$ -/
def BamStructureThm2_14Statement : Prop :=
  ∀ (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n),
    IsGeneralNoncollapsedSmoothFLimit n P P_lim C J R_seq R_lim →
      UpperParabolicMinkowskiDimLE P_lim.X P_lim.X.singularPart ((n : ℝ) - 2) ∧
      @Dense P_lim.X.X P_lim.X.naturalTopology R_lim.regSet ∧
      (∀ (t : ℝ) (ht : t ∈ P_lim.X.I),
        ((P_lim.mu t ht : Measure (P_lim.X.Slice t)) (P_lim.X.singularSlice t)) = 0) ∧
      smoothConvergenceSet C J R_seq R_lim = R_lim.regSet ∧
      (∀ (x' : ∀ i : ℕ, (P i).X.X) (x'_lim : P_lim.X.X),
        PointConvergesWithin C.toSeqCorrespondence J x' x'_lim →
        ∀ τ : ℝ, 0 < τ → P_lim.X.tf x'_lim - τ ∈ P_lim.X.I →
          Tendsto (fun i : ℕ => (R_seq i).toRegularSpacetimeData.pointedNashEntropy (x' i) τ)
            atTop (𝓝 (R_lim.toRegularSpacetimeData.pointedNashEntropy x'_lim τ))) ∧
      (∀ τ : ℝ, 0 < τ → -τ ∈ P_lim.X.I →
        Tendsto (fun i : ℕ => (R_seq i).pairNashEntropy 0 τ)
          atTop (𝓝 (R_lim.pairNashEntropy 0 τ)))

local instance instMeasurableSpaceOfTopologicalSpace {α : Type*} [TopologicalSpace α] :
    MeasurableSpace α :=
  borel α

local instance instBorelSpaceOfTopologicalSpace {α : Type*} [TopologicalSpace α] :
    BorelSpace α :=
  ⟨rfl⟩

/-- An $n$-dimensional singular space structure on a metric space $(X, d)$ equipped with an open
regular part $\mathcal{R}_X \subseteq X$ parametrized by an injective open embedding
$\iota_X : \mathrm{RegX} \to X$ (with $\mathrm{range}\,\iota_X = \mathcal{R}_X$) from a smooth
$n$-dimensional Riemannian manifold $(\mathrm{RegX}, g_X)$ (Bamler, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Definition 2.15, lines 684--700):
1. $(X, d)$ is a complete metric length space (line 693): $(X, d)$ is complete and the distance
   between any two points $a, b \in X$ is the infimum of the lengths (`eVariationOn`) of continuous
   curves connecting $a$ and $b$;
2. the regular part $\mathcal{R}_X \subseteq X$ is open and dense in $(X, d)$ (lines 686, 694);
3. the restriction of $d$ to $\mathcal{R}_X$ is equal to the Riemannian length metric $d_{g_X}$
   (line 695);
4. for any compact subset $K \subseteq X$ and any $0 < D < \infty$, there exist constants
   $0 < \kappa_1 < \kappa_2 < \infty$ such that for all $x \in K$ and $0 < r < D$,
   $$\kappa_1 r^n < |B(x, r) \cap \mathcal{R}_X|_{g_X} < \kappa_2 r^n$$
   (lines 697--698). -/
structure IsSingularSpace (n : ℕ)
    (X : Type u) (mX : MetricSpace X) (regX : Set X)
    (RegX : Type u) [TopologicalSpace RegX]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) RegX]
    [IsManifold (𝓡 n) ∞ RegX] [T2Space RegX] [SigmaCompactSpace RegX]
    (iotaX : RegX → X) (gX : SmoothRiemannianMetric (𝓡 n) RegX) : Prop where
  /-- $\mathcal{R}_X$ is open in $(X, d)$ (line 686). -/
  isOpen_regX : @IsOpen X mX.toUniformSpace.toTopologicalSpace regX
  /-- $\iota_X : \mathrm{RegX} \to X$ is injective with image $\mathcal{R}_X$ (line 686). -/
  inj_iotaX : Function.Injective iotaX
  /-- $\mathrm{range}\,\iota_X = \mathcal{R}_X$ (line 686). -/
  range_iotaX : range iotaX = regX
  /-- (1) $(X, d)$ is a complete metric space (Definition 2.15(1), line 693). -/
  complete_X : @CompleteSpace X mX.toUniformSpace
  /-- (1) $(X, d)$ is a metric length space: for any $a, b \in X$ and $\varepsilon > 0$, there is a
  continuous curve $\gamma : [0, 1] \to X$ from $a$ to $b$ of metric length
  $\mathrm{eVariationOn}\,\gamma\,[0, 1] < d(a, b) + \varepsilon$ (Definition 2.15(1), line 693). -/
  lengthSpace_X :
    letI : MetricSpace X := mX
    ∀ (a b : X) (ε : ℝ), 0 < ε →
      ∃ γ : ℝ → X,
        ContinuousOn γ (Icc (0 : ℝ) 1) ∧
        γ 0 = a ∧ γ 1 = b ∧
        eVariationOn γ (Icc (0 : ℝ) 1) < ENNReal.ofReal (dist a b + ε)
  /-- (2) The regular part $\mathcal{R}_X \subseteq X$ is dense in $(X, d)$
  (Definition 2.15(2), line 694). -/
  dense_regX : @Dense X mX.toUniformSpace.toTopologicalSpace regX
  /-- (3) The restriction of $d$ to $\mathcal{R}_X$ equals the Riemannian length metric $d_{g_X}$
  (Definition 2.15(3), line 695). -/
  dist_iotaX_eq : ∀ p₁ p₂ : RegX,
    ENNReal.ofReal (@dist X mX.toDist (iotaX p₁) (iotaX p₂)) =
      riemannianEDistOf (I := 𝓡 n) gX p₁ p₂
  /-- (4) Volume comparison on compact subsets (Definition 2.15(4), lines 697--698):
  for any compact subset $K \subseteq X$ and any $0 < D < \infty$, there exist constants
  $0 < \kappa_1 < \kappa_2 < \infty$ such that for all $x \in K$ and $0 < r < D$,
  $\kappa_1 r^n < |B(x, r) \cap \mathcal{R}_X|_{g_X} < \kappa_2 r^n$. -/
  volume_comparison :
    letI : MetricSpace X := mX
    ∀ (K : Set X), IsCompact K →
      ∀ (D : ℝ), 0 < D →
        ∃ (κ₁ κ₂ : ℝ), 0 < κ₁ ∧ κ₁ < κ₂ ∧
          ∀ x ∈ K, ∀ r ∈ Ioo (0 : ℝ) D,
            ENNReal.ofReal (κ₁ * r ^ n) <
              riemannianVolumeMeasure (I := 𝓡 n) (M := RegX) gX
                (iotaX ⁻¹' Metric.ball x r) ∧
            riemannianVolumeMeasure (I := 𝓡 n) (M := RegX) gX
                (iotaX ⁻¹' Metric.ball x r) <
              ENNReal.ofReal (κ₂ * r ^ n)

/-- An $n$-dimensional singular space static model $(X, d, \mathcal{R}_X, g_X, \phi)$ for a static
non-collapsed $\mathbb{F}$-limit $P_{\lim}$ (Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
Definition 2.15 and Theorem 2.16, `Thm_static_limit_main`, lines 690--733):
* `staticModel : StaticModel P_lim.X` provides the complete metric length space $(X, d)$,
  probability measures $(\nu'_{x; t})$, and identification $\phi : \mathcal{X}_{<0} \to X$ such that
  **(a)** $(\mathcal{X}_t, d_t) \cong (X \times \{t\}, d)$ via $\phi_t$
  (`slice_isometry`, line 715);
* `isSingularSpace : IsSingularSpace n staticModel.M staticModel.metric regX RegX iotaX gX`
  records all four conditions (1)--(4) of Definition 2.15 (completeness, length-space property,
  open dense regular part $\mathcal{R}_X$, distance compatibility $d|_{\mathcal{R}_X} = d_{g_X}$,
  and volume comparison $\kappa_1 r^n < |B(x, r) \cap \mathcal{R}_X|_{g_X} < \kappa_2 r^n$);
* **(b)** $\mathcal{R} = \mathcal{R}_X \times (-T_\infty, 0)$ (`x ∈ R_lim.regSet ↔ phi x ∈ regX`)
  and $\partial_{\mathfrak{t}}$ corresponds to the standard vector field on the second factor
  (`phi (R_lim.timeFlow x s) = phi x`, line 716);
* **(c)** $(\mathcal{R}_t, g_t) = (\mathcal{R}_X \times \{t\}, g_X)$ (and
  $\operatorname{Ric}_{g_X} = 0$ on $\mathcal{R}_X$, line 717);
* **(d)** (`Thm_static_limit_main_d`, lines 725--726): the singular set
  $\mathcal{S}_X := X \setminus \mathcal{R}_X$ satisfies the Minkowski dimension bound
  $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$
  (`UpperMinkowskiDimLE (regXᶜ) ((n : ℝ) - 4)`). -/
structure SingularSpaceStaticModel (n : ℕ)
    (P_lim : MetricFlowPair.{u}) (R_lim : RegularSpacetimePairData P_lim n) where
  /-- The underlying `StaticModel` $(X, d, (\nu'_{x; t}), \phi)$ (giving (a), line 715). -/
  staticModel : StaticModel P_lim.X
  /-- The regular subset $\mathcal{R}_X \subseteq X$. -/
  regX : Set staticModel.M
  /-- The regular manifold $\mathcal{R}_X$ as a smooth $n$-dimensional manifold type. -/
  RegX : Type u
  /-- Topology on $\mathcal{R}_X$. -/
  [topRegX : TopologicalSpace RegX]
  /-- Smooth $n$-dimensional chart structure on $\mathcal{R}_X$. -/
  [chartRegX : ChartedSpace (EuclideanSpace ℝ (Fin n)) RegX]
  /-- Smooth manifold instance on $\mathcal{R}_X$. -/
  [smoothRegX : IsManifold (𝓡 n) ∞ RegX]
  /-- Hausdorff separation on $\mathcal{R}_X$. -/
  [t2RegX : T2Space RegX]
  /-- $\sigma$-compactness of $\mathcal{R}_X$. -/
  [sigmaCompactRegX : SigmaCompactSpace RegX]
  /-- Open embedding $\iota_X : \mathcal{R}_X \to X$ with image `regX`. -/
  iotaX : RegX → staticModel.M
  /-- Projection $\phi_{\mathcal{R}} : \mathcal{X} \to \mathcal{R}_X$ on `R_lim.regSet`. -/
  phiReg : P_lim.X.X → RegX
  /-- Compatibility $\iota_X(\phi_{\mathcal{R}}(x)) = \phi(x)$ on `R_lim.regSet`. -/
  iotaX_phiReg : ∀ x ∈ R_lim.regSet, iotaX (phiReg x) = staticModel.phi x
  /-- The time-independent smooth Riemannian metric $g_X$ on $\mathcal{R}_X$. -/
  gX : SmoothRiemannianMetric (𝓡 n) RegX
  /-- $(X, d, \mathcal{R}_X, g_X)$ is an $n$-dimensional singular space satisfying
  Definition 2.15(1)--(4) (`RF-30-arxiv-2.tex` lines 690--700). -/
  isSingularSpace :
    IsSingularSpace n staticModel.M staticModel.metric regX RegX iotaX gX
  /-- (b) $\mathcal{R} = \mathcal{R}_X \times (-T_\infty, 0)$ (line 716). -/
  mem_regSet_iff : ∀ x : P_lim.X.X, x ∈ R_lim.regSet ↔ staticModel.phi x ∈ regX
  /-- (b) $\partial_{\mathfrak{t}}$ corresponds to the standard vector field on $(-T_\infty, 0)$:
  $\phi(x(s)) = \phi(x)$ along trajectories of $\partial_{\mathfrak{t}}$ (line 716). -/
  phi_timeFlow : ∀ x ∈ R_lim.regSet, ∀ s ∈ P_lim.X.I, R_lim.survivesTo x s →
    staticModel.phi (R_lim.timeFlow x s) = staticModel.phi x
  /-- (c) $(\mathcal{R}_t, g_t) = (\mathcal{R}_X \times \{t\}, g_X)$ and $g_X$ is Ricci-flat on
  $\mathcal{R}_X$ (lines 712, 717). -/
  ricci_gX_zero : ∀ (p : RegX) (u w : TangentSpace (𝓡 n) p),
    ricciTensor (I := 𝓡 n) gX p u w = 0
  /-- (d) Minkowski dimension bound $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$ on the singular set
  $\mathcal{S}_X = X \setminus \mathcal{R}_X$ (lines 725--726). -/
  minkowski_codim_four :
    @UpperMinkowskiDimLE staticModel.M staticModel.metric.toPseudoMetricSpace
      (regXᶜ) ((n : ℝ) - 4)

attribute [instance] SingularSpaceStaticModel.topRegX SingularSpaceStaticModel.chartRegX
  SingularSpaceStaticModel.smoothRegX SingularSpaceStaticModel.t2RegX
  SingularSpaceStaticModel.sigmaCompactRegX

/-- **Black Box 2 (d): BamStructure Theorem 2.16(d)**
(R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Theorem 2.16 and part (d), `Thm_static_limit_main` and
`Thm_static_limit_main_d`, lines 711--733):
If $\operatorname{Ric} \equiv 0$ on $\mathcal{R} \subset \mathcal{X}$, then $\mathcal{X}_{<0}$ is
static and admits a `SingularSpaceStaticModel n P_lim R_lim` satisfying (a)--(c) and the Minkowski
dimension bound **(d)** $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$. -/
def BamStructureThm2_16dStatement : Prop :=
  ∀ (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n),
    IsGeneralNoncollapsedSmoothFLimit n P P_lim C J R_seq R_lim →
    (∀ x ∈ R_lim.regSet, R_lim.ricNorm x = 0) →
      Nonempty (SingularSpaceStaticModel n P_lim R_lim)

/-- An $n$-dimensional singular space metric soliton model
$(X, d, \mu, (\nu'_{x; \tau}), \mathcal{R}_X, g_X, f', \phi)$ for a non-collapsed $\mathbb{F}$-limit
$P_{\lim}$ with constant Nash entropy $\mathcal{N}_{x_\infty}(\tau) \equiv W$
(Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, `Thm_metric_soliton_limit_main`,
lines 746--771):
* `solitonModel : MetricSolitonModel P_lim.X P_lim.mu` provides the complete metric space $(X, d)$,
  probability measure $\mu \in \mathcal{P}(X)$, kernels $(\nu'_{x; \tau})$, and identification
  $\phi : \mathcal{X}_{<0} \to X$ satisfying:
  - **(a)** (`Thm_metric_soliton_limit_main_a`, line 757):
    $(\mathcal{X}_t, d_t) = (X \times \{t\}, |t|^{1/2} d)$ (`solitonModel.slice_dist_eq` and
    `solitonModel.slice_surjective`);
  - **(d)** (`Thm_metric_soliton_limit_main_d`, line 760):
    $(\phi_t)_* \nu_{x_\infty; t} = \mu$ (`solitonModel.map_mu`);
* `regX : Set solitonModel.M` is an open dense subset of $X$ carrying a smooth $n$-dimensional
  Riemannian manifold structure $(\mathcal{R}_X, g_X)$ and smooth potential function
  $f' := f_{-1} \in C^\infty(\mathcal{R}_X)$ such that:
  - **(b)** (`Thm_metric_soliton_limit_main_b`, line 758):
    $\mathcal{R} = \mathcal{R}_X \times (-T_\infty, 0)$ (`x ∈ R_lim.regSet ↔ phi x ∈ regX`) and
    $\partial_{\mathfrak{t}} - \nabla f$ corresponds to the standard vector field on the second
    factor;
  - **(c)** (`Thm_metric_soliton_limit_main_c`, line 759):
    $(\mathcal{R}_t, g_t) = (\mathcal{R}_X \times \{t\}, |t| g_X)$ (`R_lim.scalarCurv x =
    (-P_lim.X.tf x)⁻¹ * metricScalarAt gX (phi x)`);
  - **All three soliton identities (eq. (2.19), `eq_sol_id_met_sol_limit_thm`, lines 750--754)**
    hold on $\mathcal{R}$ (with $\tau = -t$ and $v(x) = (4\pi\tau)^{-n/2} e^{-f(x)}$ where
    $f(x) = f'(\phi(x))$):
    1. $\operatorname{Ric}_{g_X} + \nabla^2_{g_X} f' - \frac{1}{2} g_X = 0$ on $\mathcal{R}_X$
       (and $\operatorname{Ric}_{g_t} + \nabla^2_{g_t} f - \frac{1}{2\tau} g_t = 0$ on
       $\mathcal{R}_t$),
    2. $-\tau(R_{g_t} + |\nabla_{g_t} f|^2_{g_t}) + f = W$ (equivalently
       $-(R_{g_X} + |\nabla_{g_X} f'|^2_{g_X}) + f' = W$ on $\mathcal{R}_X$),
    3. $\partial_{\mathfrak{t}} f = |\nabla_{g_t} f|^2_{g_t}$ on $\mathcal{R}$;
  - $\mu(\mathcal{S}_X) = 0$ (`(solitonModel.mu : Measure _) (regXᶜ) = 0`) and
    $d\mu|_{\mathcal{R}_X} = (4\pi)^{-n/2} e^{-f'} dg_X$ (line 768);
  - Theorem 2.16(d) Minkowski dimension bound $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$
    (`UpperMinkowskiDimLE (regXᶜ) ((n : ℝ) - 4)`, line 769);
  - $(X, d)$ is either a metric cone or $R_{g_X} > 0$ on $\mathcal{R}_X$ (line 770). -/
structure SingularSpaceSolitonModel (n : ℕ)
    (P_lim : MetricFlowPair.{u}) (R_lim : RegularSpacetimePairData P_lim n) (W : ℝ) where
  /-- The underlying `MetricSolitonModel` $(X, d, \mu, (\nu'_{x; \tau}), \phi)$ (giving (a) and
  (d), lines 757, 760, 762--765). -/
  solitonModel : MetricSolitonModel P_lim.X P_lim.mu
  /-- The regular part $\mathcal{R}_X \subseteq X$. -/
  regX : Set solitonModel.M
  /-- The regular manifold $\mathcal{R}_X$ as a smooth $n$-dimensional manifold type. -/
  RegX : Type u
  /-- Topology on $\mathcal{R}_X$. -/
  [topRegX : TopologicalSpace RegX]
  /-- Smooth $n$-dimensional chart structure on $\mathcal{R}_X$. -/
  [chartRegX : ChartedSpace (EuclideanSpace ℝ (Fin n)) RegX]
  /-- Smooth manifold instance on $\mathcal{R}_X$. -/
  [smoothRegX : IsManifold (𝓡 n) ∞ RegX]
  /-- Hausdorff separation on $\mathcal{R}_X$. -/
  [t2RegX : T2Space RegX]
  /-- $\sigma$-compactness of $\mathcal{R}_X$. -/
  [sigmaCompactRegX : SigmaCompactSpace RegX]
  /-- Open embedding $\iota_X : \mathcal{R}_X \to X$ with image `regX`. -/
  iotaX : RegX → solitonModel.M
  /-- Projection $\phi_{\mathcal{R}} : \mathcal{X} \to \mathcal{R}_X$ on `R_lim.regSet`. -/
  phiReg : P_lim.X.X → RegX
  /-- Compatibility $\iota_X(\phi_{\mathcal{R}}(x)) = \phi(x)$ on `R_lim.regSet`. -/
  iotaX_phiReg : ∀ x ∈ R_lim.regSet, iotaX (phiReg x) = solitonModel.phi x
  /-- The model Riemannian metric $g_X = g_{-1}$ on $\mathcal{R}_X$ (line 759). -/
  gX : SmoothRiemannianMetric (𝓡 n) RegX
  /-- $(X, d, \mathcal{R}_X, g_X)$ is an $n$-dimensional singular space satisfying
  Definition 2.15(1)--(4) (`RF-30-arxiv-2.tex` lines 690--700, 756). -/
  isSingularSpace :
    IsSingularSpace n solitonModel.M solitonModel.metric regX RegX iotaX gX
  /-- The smooth potential function $f' := f_{-1} : \mathcal{R}_X \to \mathbb{R}$ (line 768). -/
  f' : RegX → ℝ
  /-- Smoothness $f' \in C^\infty(\mathcal{R}_X)$ (line 768). -/
  smooth_f' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f'
  /-- The spacetime potential $f : \mathcal{X}_{<0} \to \mathbb{R}$ defined by
  $v(x) = (4\pi\tau)^{-n/2} e^{-f(x)}$ for $\tau = -\mathfrak{t}(x)$ (line 749). -/
  fSpacetime : P_lim.X.X → ℝ
  /-- Relation $v(x) = (4\pi(-\mathfrak{t}(x)))^{-n/2} e^{-f(x)}$ on $\mathcal{R}$ (line 749). -/
  conjHeatDensity_eq : ∀ x ∈ R_lim.regSet, P_lim.X.tf x < 0 →
    R_lim.conjHeatDensity x =
      (4 * Real.pi * (-P_lim.X.tf x)) ^ (-((n : ℝ) / 2)) * Real.exp (-fSpacetime x)
  /-- (b) $\mathcal{R} = \mathcal{R}_X \times (-T_\infty, 0)$ (line 758). -/
  mem_regSet_iff : ∀ x : P_lim.X.X, x ∈ R_lim.regSet ↔ solitonModel.phi x ∈ regX
  /-- (b) Under the identification $\mathcal{R} = \mathcal{R}_X \times (-T_\infty, 0)$ where
  $\partial_{\mathfrak{t}} - \nabla f$ is the standard vector field on $(-T_\infty, 0)$,
  $f(x) = f'(\phi_{\mathcal{R}}(x))$ on $\mathcal{R}$ (lines 758, 768). -/
  fSpacetime_eq_f' : ∀ x ∈ R_lim.regSet, fSpacetime x = f' (phiReg x)
  /-- (c) $(\mathcal{R}_t, g_t) = (\mathcal{R}_X \times \{t\}, |t| g_X)$, so
  $R_{g_t}(x) = |t|^{-1} R_{g_X}(\phi_{\mathcal{R}}(x))$ on $\mathcal{R}_t$ (line 759). -/
  scalarCurv_eq : ∀ x ∈ R_lim.regSet, P_lim.X.tf x < 0 →
    R_lim.scalarCurv x = (-P_lim.X.tf x)⁻¹ * metricScalarAt (I := 𝓡 n) gX (phiReg x)
  /-- Soliton equation 1 (eq. (2.19), line 751):
  $\operatorname{Ric}_{g_X} + \nabla^2_{g_X} f' - \frac{1}{2} g_X = 0$ on $\mathcal{R}_X$
  (and hence $\operatorname{Ric}_{g_t} + \nabla^2_{g_t} f - \frac{1}{2\tau} g_t = 0$ on
  $\mathcal{R}_t$ for $\tau = -t$). -/
  soliton_tensor_eq : ∀ (p : RegX) (u w : TangentSpace (𝓡 n) p),
    ricciTensor (I := 𝓡 n) gX p u w +
      abstractHessian (I := 𝓡 n) gX f' p u w -
      (1 / 2 : ℝ) * gX.inner p u w = 0
  /-- Soliton equation 2 (eq. (2.19), line 752):
  $-(R_{g_X} + |\nabla_{g_X} f'|^2_{g_X}) + f' = W$ on $\mathcal{R}_X$
  (and hence $-\tau(R_{g_t} + |\nabla_{g_t} f|^2_{g_t}) + f = W$ on $\mathcal{R}_t$). -/
  soliton_scalar_eq : ∀ p : RegX,
    -(metricScalarAt (I := 𝓡 n) gX p +
      gX.inner p (gradientFun (I := 𝓡 n) gX f' p) (gradientFun (I := 𝓡 n) gX f' p)) + f' p = W
  /-- Soliton equation 3 (eq. (2.19), line 753):
  $\partial_{\mathfrak{t}} f = |\nabla_{g_t} f|^2_{g_t} = \tau^{-1} |\nabla_{g_X} f'|^2_{g_X}$
  along the trajectories of $\partial_{\mathfrak{t}}$ on $\mathcal{R}$. -/
  soliton_dt_f_eq : ∀ x ∈ R_lim.regSet, P_lim.X.tf x < 0 →
    HasDerivAt (fun s : ℝ => fSpacetime (R_lim.timeFlow x s))
      ((-P_lim.X.tf x)⁻¹ *
        gX.inner (phiReg x)
          (gradientFun (I := 𝓡 n) gX f' (phiReg x))
          (gradientFun (I := 𝓡 n) gX f' (phiReg x)))
      (P_lim.X.tf x)
  /-- $\mu(\mathcal{S}_X) = 0$ (line 768). -/
  mu_singular_zero :
    ((solitonModel.mu : @ProbabilityMeasure solitonModel.M solitonModel.measurable) :
      @Measure solitonModel.M solitonModel.measurable) (regXᶜ) = 0
  /-- On $\mathcal{R}_X$, $d\mu = (4\pi)^{-n/2} e^{-f'} \, dg_X$ (line 768). -/
  mu_density_on_regX :
    ∀ A : Set RegX, MeasurableSet A →
      ((solitonModel.mu : @ProbabilityMeasure solitonModel.M solitonModel.measurable) :
        @Measure solitonModel.M solitonModel.measurable) (iotaX '' A) =
      ((riemannianVolumeMeasure (I := 𝓡 n) (M := RegX) gX).withDensity
        (fun p : RegX =>
          ENNReal.ofReal ((4 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.exp (-f' p)))) A
  /-- Theorem 2.16(d) Minkowski dimension bound $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$
  (line 769). -/
  minkowski_codim_four :
    @UpperMinkowskiDimLE solitonModel.M solitonModel.metric.toPseudoMetricSpace
      (regXᶜ) ((n : ℝ) - 4)
  /-- Dichotomy (line 770): either $(X, d)$ is isometric to a metric cone or $R_{g_X} > 0$ on
  $\mathcal{R}_X$. -/
  cone_or_scalar_pos :
    (∃ (Y : Type u) (mY : MetricSpace Y),
      Nonempty (@IsometryEquiv solitonModel.M (Metric.EuclideanCone Y)
        solitonModel.metric.toPseudoMetricSpace.toPseudoEMetricSpace
        (@Metric.EuclideanCone.instMetricSpace Y mY).toPseudoMetricSpace.toPseudoEMetricSpace)) ∨
    (∀ p : RegX, 0 < metricScalarAt (I := 𝓡 n) gX p)

attribute [instance] SingularSpaceSolitonModel.topRegX SingularSpaceSolitonModel.chartRegX
  SingularSpaceSolitonModel.smoothRegX SingularSpaceSolitonModel.t2RegX
  SingularSpaceSolitonModel.sigmaCompactRegX

/-- **Black Box 2 (e): BamStructure Theorem 2.18**
(R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Theorem 2.18, `Thm_metric_soliton_limit_main`, lines 746--771):
If $\mathcal{N}_{x_\infty}(\tau) = W$ for all $\tau \in (0, T_\infty)$, then
$(\mathcal{X}_{<0}, (\nu_{x_\infty; t})_{t \in (-T_\infty, 0)})$ is a metric soliton and admits a
`SingularSpaceSolitonModel n P_lim R_lim W` satisfying all three soliton identities (2.19),
splittings (a)--(d), $\mu(\mathcal{S}_X) = 0$, $\dim_{\mathcal{M}} \mathcal{S}_X \le n - 4$, and the
metric-cone / positive-scalar-curvature dichotomy. -/
def BamStructureThm2_18Statement : Prop :=
  ∀ (n : ℕ)
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
    (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
    (R_lim : RegularSpacetimePairData P_lim n)
    (W : ℝ),
    IsGeneralNoncollapsedSmoothFLimit n P P_lim C J R_seq R_lim →
    (∀ τ : ℝ, 0 < τ → -τ ∈ P_lim.X.I → R_lim.pairNashEntropy 0 τ = W) →
      P_lim.IsMetricSolitonOnNeg ∧
      Nonempty (SingularSpaceSolitonModel n P_lim R_lim W)

/-- The metric-flow pair `P` is the terminal-kernel flow of `(S, K, z)` on the half-open
spacetime `[0, T) × M` (Bamler, *Structure theory of non-collapsed limits of Ricci flows*,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.37, `Thm_first_sing_time_intro`,
lines 1016--1021 and eq. (2.35)).

The field `exists_equiv` is the essential identification missing from the earlier statement: a
time-preserving bijection `e : P.X.X ≃ {q : ℝ × M // q.1 ∈ Ico 0 T}` such that
* the time function is the first coordinate of `e`;
* every slice distance is the Riemannian distance of `S.base.metric t` transported by `e`;
* the distinguished measures `P.mu t` are the terminal-kernel measures `z.measureVal t`
  transported by `e`;
* the conjugate heat kernel measures `P.X.nu x t` are Bamler's `conjHeatKernelMeasure` of `K`
  based at `(e x).1.2` and time `P.X.tf x`, transported by `e`;
* every point of `P` with non-zero time is regular for `R`, the heat kernel of `R` is `K`
  under `e`, and the conjugate heat density of `R` is the density of `z.measureVal` under `e`.

Together these clauses pin `P` and `R` to the pair constructed from `S`, `K`, and `z`; in
particular they exclude the earlier defect where an unrelated witness `P_z` could be rescaled. -/
structure IsTerminalKernelPair
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (z : TerminalKernel S K) (P : MetricFlowPair.{u})
    (R : RegularSpacetimePairData P 3) : Prop where
  /-- The ambient time domain is the displayed half-open interval `[0, T)`. -/
  I_eq : P.X.I = Set.Ico 0 T
  /-- The pair's ambient interval is also `[0, T)`. -/
  I_ambient_eq : P.I = Set.Ico 0 T
  /-- The terminal measures have smooth positive densities on every slice. -/
  density_smooth : ∀ t ∈ Set.Ico 0 T,
    HasSmoothDensityAt (S := S) (K := K) z t
  /-- A time-preserving bijection `e` to the product spacetime which transports the metric-flow
  distances, the distinguished measures, the conjugate heat kernel measures, the heat kernel,
  and the conjugate heat density. -/
  exists_equiv : ∃ e : P.X.X ≃ {q : ℝ × M // q.1 ∈ Set.Ico 0 T},
    (∀ x : P.X.X, P.X.tf x = (e x).1.1) ∧
    (∀ (t : ℝ) (x y : P.X.Slice t),
      ENNReal.ofReal (dist x y) =
        riemannianEDistOf (I := I) (S.base.metric t) (e x.1).1.2 (e y.1).1.2) ∧
    (∀ (t : ℝ) (ht : t ∈ P.X.I),
      Measure.map (fun x : P.X.Slice t => (e x.1).1.2)
          (P.mu t ht : Measure (P.X.Slice t)) =
        (z.measureVal t : Measure M)) ∧
    (∀ (x : P.X.X) (t : ℝ) (ht : t ∈ P.X.I) (hxt : t ≤ P.X.tf x),
      Measure.map (fun y : P.X.Slice t => (e y.1).1.2)
          (P.X.nu x t ht hxt : Measure (P.X.Slice t)) =
        DifferentialGeometry.RicciFlow.conjHeatKernelMeasure (S := S) (K := K)
          (e x).1.2 (P.X.tf x) t) ∧
    (∀ x : P.X.X, P.X.tf x ≠ 0 → x ∈ R.regSet) ∧
    (∀ (x y : P.X.X), (e y).1.1 < (e x).1.1 →
      R.heatKernel x y = K (e x).1.2 (P.X.tf x) (e y).1.2 (P.X.tf y)) ∧
    (∀ x : P.X.X, R.conjHeatDensity x =
      terminalKernelDensity (S := S) (K := K) z (P.X.tf x) (e x).1.2) ∧
    -- Explicit chart-level metric agreement: on every chart of `R`, the chart metric is the
    -- Riemannian metric of `S` transported through `e`.
    (∀ (x₀ : P.X.X) (hx₀ : x₀ ∈ R.regSet)
      (t : ℝ) (_ht : t ∈ (R.chartAt x₀ hx₀).model.D.carrier)
      (p q : (R.chartAt x₀ hx₀).model.M),
      riemannianEDistOf (I := (R.chartAt x₀ hx₀).model.I)
        ((R.chartAt x₀ hx₀).model.S.base.metric t) p q =
      riemannianEDistOf (I := I) (S.base.metric t)
        (e ((R.chartAt x₀ hx₀).phi p t)).1.2
        (e ((R.chartAt x₀ hx₀).phi q t)).1.2) ∧
    -- The Riemannian slice volume of `R` is the volume of `S.base.metric t` transported by `e`.
    (∀ (t : ℝ) (ht : t ∈ P.X.I),
      Measure.map (fun x : P.X.Slice t => (e x.1).1.2) (R.sliceVolume t ht) =
        riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t))

/-- The **tangent-limit clause (2)** of Theorem 2.37, isolated so that its consequences can be
derived from the separate approved results Theorems 2.5/2.14 and 2.18 (`RF-30-arxiv-2.tex`
lines 1016--1021, 666--671, 746--771).  It states uniform $\mathbb{F}$-convergence on compact
time-intervals within some correspondence on the **whole** limit interval `P_lim.I`, and the
constant-entropy metric-soliton conclusion.  The sequence `P_seq` uses
`MetricFlowPair.parabolicRescaleOpen`, the open interior of the displayed half-open rescaling
`Ico (-(λ²T)) 0`; only the moving left endpoint is removed, and the convergence predicate tests
only compact subintervals, all of which eventually lie strictly inside the displayed interval.
It bundles neither the smooth-regular-set
identification (`smoothConvergenceSet = R_lim.regSet`) nor the singular-space soliton model; those
are derived in `bamStructureThm2_37TangentLimit_unbundled` below. -/
def BamStructureThm2_37TangentLimit
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (_z : TerminalKernel S K) (W₀ : ℝ)
    (P_z : MetricFlowPair.{u}) (_R_z : RegularSpacetimePairData P_z 3) : Prop :=
  ∀ (τseq : ℕ → ℝ) (hτ_pos : ∀ i : ℕ, 0 < τseq i ∧ τseq i < T),
    Tendsto τseq atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      let lam : ℕ → ℝ := fun k => (τseq (φ k)) ^ (-(1 / 2 : ℝ));
      have hlam : ∀ k : ℕ, 0 < lam k := fun k =>
        Real.rpow_pos_of_pos (hτ_pos (φ k)).1 _;
      let P_seq : ℕ → MetricFlowPair.{u} :=
        fun k => P_z.parabolicRescaleOpen (lam k) (hlam k) T;
      ∃ (P_lim : MetricFlowPair.{u})
        (R_seq : ∀ k : ℕ, RegularSpacetimePairData (P_seq k) 3)
        (R_lim : RegularSpacetimePairData P_lim 3)
        (C : SeqPairCorrespondence P_seq P_lim),
        P_lim.X.I = Iio 0 ∧
        IsGeneralNoncollapsedSmoothFLimit 3 P_seq P_lim C P_lim.I R_seq R_lim ∧
        P_lim.IsMetricSolitonOnNeg ∧
        (∀ τ : ℝ, 0 < τ → R_lim.pairNashEntropy 0 τ = W₀)

/-- **Black Box 2 (f): BamStructure Theorem 2.37**
(R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Theorem 2.37, `Thm_first_sing_time_intro`, lines 1012--1024, specialized to
dimension $n = 3$ matching `TerminalKernel` and `terminalNashEntropy` in
`GenericTypeI.Defs.TerminalKernels`):
Let $(M, (g_t)_{t \in [0, T)})$ be a smooth closed $3$-dimensional Ricci flow
(`Module.finrank ℝ E = 3`) and let $z \in M_T$ (`TerminalKernel S K`, Definition 2.32, line 981).
Then:
1. (lines 1013--1015): $\tau \mapsto \mathcal{N}_{z, T}(\tau)$ is non-increasing in
   $\tau \in (0, T)$ and $\mathcal{N}_{z, T}(0) := \lim_{\tau \searrow 0} \mathcal{N}_{z, T}(\tau)
   \in (-\infty, 0]$ exists;
2. (lines 1016--1021, 640): for any sequence $\tau_i \to 0$ ($0 < \tau_i < T$) there is a
   subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ such that the parabolically rescaled flows
   $(M, (\tau_{\varphi(i)}^{-1} g_{\tau_{\varphi(i)} t + T})_{t \in (-\tau_{\varphi(i)}^{-1} T, 0)},
   (\nu_{z, T; \tau_{\varphi(i)} t + T}))$ over the open time-intervals
   $(-\tau_{\varphi(i)}^{-1} T, 0)$ uniformly $\mathbb{F}$-converge within some
   correspondence $\mathfrak{C}$ on compact time-intervals to a metric soliton
   $(\mathcal{X}, (\mu^\infty_t)_{t < 0})$ over $(-\infty, 0)$ with constant Nash entropy
   $\mathcal{N}_{(\mu^\infty_t)}(\tau) = \mathcal{N}_{z, T}(0)$ for all $\tau > 0$. The
   uniformity set is the whole limit interval `P_lim.I`; the smooth-regular-set equality and
   `SingularSpaceSolitonModel 3 P_lim R_lim W₀` are **not** bundled here, but are derived from
   `BamStructureThm2_14Statement` and `BamStructureThm2_18Statement` in
   `bamStructureThm2_37TangentLimit_unbundled`;
3. (lines 1022--1024): there is a dimensional constant $\varepsilon_3 > 0$ such that if
   $\mathcal{N}_{z, T}(0) \ge -\varepsilon_3$, then $\mathcal{N}_{z, T}(0) = 0$ and there exist an
   open neighborhood $U \subseteq M$, a point $x_0 \in U$, and a smooth extension of
   $(g_t|_U)_{t \in [0, T)}$ to a smooth metric family $(g^{\mathrm{ext}}_t)_{t \in [0, T]}$ on $U$
   such that $z$ corresponds to $x_0$ under the map (2.35) (`eq_map_U_MT`, line 1001), i.e.,
   $\lim_{t \nearrow T} d^{g_t}_{W_1}(\delta_{x_0}, \nu_{z, T; t}) = 0$. -/
def BamStructureThm2_37Statement
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] : Prop :=
  Module.finrank ℝ E = 3 →
    ∃ ε_3 : ℝ, 0 < ε_3 ∧
      ∀ (T : ℝ) (hT : 0 < T)
        (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
        (K : M → ℝ → M → ℝ → ℝ)
        (_hK : IsClosedRicciFlowHeatKernel (S := S) (K := K))
        (z : TerminalKernel S K),
        -- (1) Monotonicity of N_{z, T}(\tau) and existence of N_{z, T}(0) \in (-\infty, 0]
        (∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < T →
          terminalNashEntropy (S := S) (K := K) z τ₂ ≤
            terminalNashEntropy (S := S) (K := K) z τ₁) ∧
        ∃ W₀ : ℝ,
          W₀ ≤ 0 ∧
          Tendsto (terminalNashEntropy (S := S) (K := K) z) (𝓝[>] 0) (𝓝 W₀) ∧
          -- (2) Subsequential F-convergence of parabolic blow-ups over (-\tau_k^{-1} T, 0)
          -- to a metric soliton
          (∃ (P_z : MetricFlowPair.{u}) (R_z : RegularSpacetimePairData P_z 3),
            IsTerminalKernelPair (T := T) (hT := hT) (S := S) (K := K) z P_z R_z ∧
            IsClosedRicciFlowPairRepresentation 3 P_z R_z ∧
            (∀ τ : ℝ, 0 < τ → τ < T →
              R_z.pairNashEntropy T τ = terminalNashEntropy (S := S) (K := K) z τ) ∧
            BamStructureThm2_37TangentLimit (T := T) (hT := hT) (S := S) (K := K)
              z W₀ P_z R_z) ∧
          -- (3) \varepsilon_3-regularity at the first singular time (lines 1022--1024)
          (-ε_3 ≤ W₀ →
            W₀ = 0 ∧
            ∃ (U : Set M) (x₀ : M) (g_ext : ℝ → SmoothRiemannianMetric I M),
              IsOpen U ∧ x₀ ∈ U ∧
              (∀ t ∈ Ico 0 T, ∀ y ∈ U, (g_ext t).inner y = (S.base.metric t).inner y) ∧
              (∀ (v w : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
                  (fun q : ℝ × M => (g_ext q.1).inner q.2 (v q.2) (w q.2))
                  (Icc 0 T ×ˢ U)) ∧
              Tendsto (fun t : ℝ =>
                @wassersteinOne M (inducedMetricSpace (S.base.metric t)).toPseudoMetricSpace _
                  (diracProba x₀) (z.measureVal t))
                (𝓝[<] T) (𝓝 0))

/-- **Unbundling Theorem 2.37** (review of `46b8b40` finding 3): the tangent-limit clause of
Theorem 2.37 gives, together with the separate approved results Theorem 2.14
(`BamStructureThm2_14Statement`) and Theorem 2.18 (`BamStructureThm2_18Statement`), both the
smooth-regular-set identification `smoothConvergenceSet C P_lim.I R_seq R_lim = R_lim.regSet`
(Theorem 2.5/2.14) and the singular-space metric-soliton structure
`SingularSpaceSolitonModel 3 P_lim R_lim W₀` (Theorem 2.18).  No additional hypothesis is needed:
`BamStructureThm2_14Statement` and `BamStructureThm2_18Statement` take the same
`IsGeneralNoncollapsedSmoothFLimit 3 P_seq P_lim C P_lim.I R_seq R_lim`, and the entropy
hypothesis of Theorem 2.18 is the constant-entropy clause of Theorem 2.37 restricted to
`-τ ∈ P_lim.X.I`. -/
theorem bamStructureThm2_37TangentLimit_unbundled
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {z : TerminalKernel S K} {W₀ : ℝ}
    {P_z : MetricFlowPair.{u}} {R_z : RegularSpacetimePairData P_z 3}
    (hlim : BamStructureThm2_37TangentLimit (T := T) (hT := hT) (S := S) (K := K)
      z W₀ P_z R_z)
    (h14 : BamStructureThm2_14Statement.{u})
    (h18 : BamStructureThm2_18Statement.{u}) :
    ∀ (τseq : ℕ → ℝ) (hτ_pos : ∀ i : ℕ, 0 < τseq i ∧ τseq i < T),
      Tendsto τseq atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧
        let lam : ℕ → ℝ := fun k => (τseq (φ k)) ^ (-(1 / 2 : ℝ));
        have hlam : ∀ k : ℕ, 0 < lam k := fun k =>
          Real.rpow_pos_of_pos (hτ_pos (φ k)).1 _;
        let P_seq : ℕ → MetricFlowPair.{u} :=
          fun k => P_z.parabolicRescaleOpen (lam k) (hlam k) T;
        ∃ (P_lim : MetricFlowPair.{u})
          (R_seq : ∀ k : ℕ, RegularSpacetimePairData (P_seq k) 3)
          (R_lim : RegularSpacetimePairData P_lim 3)
          (C : SeqPairCorrespondence P_seq P_lim),
          P_lim.X.I = Iio 0 ∧
          IsGeneralNoncollapsedSmoothFLimit 3 P_seq P_lim C P_lim.I R_seq R_lim ∧
          P_lim.IsMetricSolitonOnNeg ∧
          smoothConvergenceSet C P_lim.I R_seq R_lim = R_lim.regSet ∧
          Nonempty (SingularSpaceSolitonModel 3 P_lim R_lim W₀) ∧
          (∀ τ : ℝ, 0 < τ → R_lim.pairNashEntropy 0 τ = W₀) := by
  intro τseq hτ_pos hτ0
  obtain ⟨φ, hφ, hclause⟩ := hlim τseq hτ_pos hτ0
  refine ⟨φ, hφ, ?_⟩
  dsimp only at hclause ⊢
  obtain ⟨P_lim, R_seq, R_lim, C, hI, hgen, hsoliton, hentropy⟩ := hclause
  refine ⟨P_lim, R_seq, R_lim, C, hI, hgen, hsoliton, ?_, ?_, hentropy⟩
  · exact (h14 3 _ P_lim C P_lim.I R_seq R_lim hgen).2.2.2.1
  · exact (h18 3 _ P_lim C P_lim.I R_seq R_lim W₀ hgen
      (fun τ hτ _ => hentropy τ hτ)).2

/-- Predicate asserting that a metric flow $\mathcal{X}$ over $(-\infty, 0)$ is flow-isometric to
the constant Ricci flow on $n$-dimensional Euclidean space $\mathbb{R}^n$
(Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 1109). -/
def IsIsometricToEuclideanStaticFlow (n : ℕ) (X : MetricFlow.{u}) : Prop :=
  ∃ M_st : StaticModel X,
    let mE : MetricSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
    Nonempty (@IsometryEquiv M_st.M (EuclideanSpace ℝ (Fin n))
      M_st.metric.toPseudoMetricSpace.toPseudoEMetricSpace
      mE.toPseudoMetricSpace.toPseudoEMetricSpace)

/-- Non-negative sectional curvature on the regular spacetime $(\mathcal{R}, g)$ of a metric flow
(Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 1111): in every chart
$C = R.\mathrm{chartAt}\,x_0\,hx_0$ and at every time $t \in C.\mathrm{model}.D.\mathrm{carrier}$,
the sectional curvature tensor satisfies $R_{g'_t}(u, w, w, u) \ge 0$ for all tangent vectors
$u, w$. -/
def HasNonnegativeSectionalCurvatureOnReg {X : MetricFlow.{u}} {n : ℕ}
    (R : RegularSpacetimeData X n) : Prop :=
  ∀ (x₀ : X.X) (hx₀ : x₀ ∈ R.regSet),
    let C := R.chartAt x₀ hx₀
    ∀ (t : ℝ), t ∈ C.model.D.carrier →
      ∀ (p : C.model.M) (u w : TangentSpace C.model.I p),
        0 ≤ metricRm04StandardAt (I := C.model.I) (C.model.S.base.metric t) p u w w u

/-- **Black Box 2 (g): BamStructure Theorem 2.43 and Section 2.9**
(R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, Section 2.9 and Theorem 2.43, `Thm_SS_empty`, lines 1105--1120):
Assume $n \le 3$ and let $P_\infty$ be a metric flow pair over $(-\infty, 0)$ (`P_lim.X.I = Iio 0`)
obtained as a non-collapsed $\mathbb{F}$-limit of smooth closed $n$-dimensional Ricci flows
$(M_i, (g_{i, t})_{t \in (-T_i, 0)})$ as in Section 2.3 (`IsGeneralNoncollapsedSmoothFLimit`), and
assume that $P_\infty.X$ is not isometric to the constant flow on Euclidean space (line 1109).
Then:
1. (line 1111): the metric $g$ on the regular part $\mathcal{R}$ of $P_\infty.X$ has non-negative
   sectional curvature (`HasNonnegativeSectionalCurvatureOnReg R_lim.toRegularSpacetimeData`);
2. (lines 1113--1115): every tangent flow at a singular point of $P_\infty.X$ is a non-trivial
   smooth non-compact gradient shrinking soliton with non-negative sectional curvature (isometric
   to the round shrinking cylinder or its $\mathbb{Z}_2$-quotient);
3. **Theorem 2.43 (`Thm_SS_empty`, lines 1118--1120)**:
   - $\mathcal{S}_{<0} = \emptyset$ (`P_lim.X.singularPart = ∅`, `R_lim.regSet = univ`, and
     `smoothConvergenceSet C J R_seq R_lim = univ`),
   - and the trajectories of $\partial_{\mathfrak{t}}$ are defined on maximal time-intervals of the
     form $(-T_x, 0)$ for $T_x \in (0, \infty]$ (i.e. for every $x \in \mathcal{X}_{<0}$, the set
     of times $s \in (-\infty, 0)$ to which $x$ survives is an open interval of the form
     $Ioo (-T_x) 0$ or $Iio 0$ containing $[\mathfrak{t}(x), 0)$). -/
def BamStructureThm2_43Statement : Prop :=
  ∀ (n : ℕ), n ≤ 3 →
    ∀ (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
      (C : SeqPairCorrespondence P P_lim) (J : Set ℝ)
      (R_seq : ∀ i : ℕ, RegularSpacetimePairData (P i) n)
      (R_lim : RegularSpacetimePairData P_lim n),
      P_lim.X.I = Iio 0 →
      IsGeneralNoncollapsedSmoothFLimit n P P_lim C J R_seq R_lim →
      ¬ IsIsometricToEuclideanStaticFlow n P_lim.X →
        HasNonnegativeSectionalCurvatureOnReg R_lim.toRegularSpacetimeData ∧
        (∀ x ∈ P_lim.X.singularPart, ∀ P_tan : MetricFlowPair.{u},
          IsTangentFlow P_lim.X x P_tan →
            P_tan.IsMetricSolitonOnNeg ∧
            P_tan.X.singularPart = ∅ ∧
            ∃ (R_tan : RegularSpacetimePairData P_tan n) (W_tan : ℝ)
              (M_sol : SingularSpaceSolitonModel n P_tan R_tan W_tan),
              R_tan.regSet = univ ∧
              M_sol.regX = univ ∧
              ¬ @CompactSpace M_sol.RegX M_sol.topRegX ∧
              HasNonnegativeSectionalCurvatureOnReg R_tan.toRegularSpacetimeData) ∧
        P_lim.X.singularPart = ∅ ∧
        R_lim.regSet = univ ∧
        smoothConvergenceSet C J R_seq R_lim = univ ∧
        (∀ t < 0, @CompleteSpace (P_lim.X.Slice t) (P_lim.X.metric t).toUniformSpace) ∧
        (∀ x : P_lim.X.X,
          (∀ s ∈ Ico (P_lim.X.tf x) 0, R_lim.survivesTo x s) ∧
          ((∀ s < 0, R_lim.survivesTo x s) ∨
            ∃ T_x : ℝ, 0 < T_x ∧ -T_x < P_lim.X.tf x ∧
              ∀ s : ℝ, R_lim.survivesTo x s ↔ s ∈ Ioo (-T_x) 0))

/-! ### Non-vacuity and sanity theorems -/

/-- Sanity theorem: in dimension $n \le 3$, any `SingularSpaceSolitonModel n P_lim R_lim W` from
Theorem 2.18 (and hence any 3D tangent flow soliton from Theorem 2.37) has empty singular set
($\mathcal{R}_X = X$ and `R_lim.regSet = univ`) by the real ball-covering theorem
`UpperMinkowskiDimLE.compl_eq_univ_of_codim_four_le_three`. -/
theorem SingularSpaceSolitonModel.regX_and_regSet_eq_univ_of_le_three
    {n : ℕ} {P_lim : MetricFlowPair.{u}}
    {R_lim : RegularSpacetimePairData P_lim n} {W : ℝ}
    (M_sol : SingularSpaceSolitonModel n P_lim R_lim W) (hn : n ≤ 3) :
    M_sol.regX = univ ∧ R_lim.regSet = univ := by
  let _ : MetricSpace M_sol.solitonModel.M := M_sol.solitonModel.metric
  have hregX : M_sol.regX = univ :=
    M_sol.minkowski_codim_four.compl_eq_univ_of_codim_four_le_three hn
  refine ⟨hregX, eq_univ_of_forall fun x => ?_⟩
  rw [M_sol.mem_regSet_iff, hregX]
  trivial

/-- Sanity theorem: in dimension $n \le 3$, any `SingularSpaceStaticModel n P_lim R_lim` from
Theorem 2.16(d) has empty singular set ($\mathcal{R}_X = X$ and `R_lim.regSet = univ`). -/
theorem SingularSpaceStaticModel.regX_and_regSet_eq_univ_of_le_three
    {n : ℕ} {P_lim : MetricFlowPair.{u}}
    {R_lim : RegularSpacetimePairData P_lim n}
    (M_st : SingularSpaceStaticModel n P_lim R_lim) (hn : n ≤ 3) :
    M_st.regX = univ ∧ R_lim.regSet = univ := by
  let _ : MetricSpace M_st.staticModel.M := M_st.staticModel.metric
  have hregX : M_st.regX = univ :=
    M_st.minkowski_codim_four.compl_eq_univ_of_codim_four_le_three hn
  refine ⟨hregX, eq_univ_of_forall fun x => ?_⟩
  rw [M_st.mem_regSet_iff, hregX]
  trivial

/-- Concrete non-vacuity check (degenerate $n = 0$ static Euclidean case): for the constant sequence
of static 0D Euclidean metric flow pairs $P_i = \mathrm{staticEuclideanZeroFlowPair}$
($\mathcal{X} = \mathbb{R}^0 \times \mathbb{R}$) over $\mathbb{R}$ within the identity
correspondence `SeqPairCorrespondence.reflOver`, `FConvergesWithin` and `PointConvergesWithin` hold,
the flow is a `StaticMetricFlow` and a `NoncollapsedMetricFlow`, and the smooth convergence set
$\mathcal{R}^* := \mathrm{smoothConvergenceSet}$ (defined by Definition 9.30) is **nonempty**
($\mathcal{R}^* = \mathrm{univ} \neq \emptyset$) and open in the natural topology. -/
theorem staticEuclideanZero_nonvacuity_check :
    let P := staticEuclideanZeroFlowPair
    let C := SeqPairCorrespondence.reflOver P
    let R := staticEuclideanZeroSpacetimePairData
    FConvergesWithin (fun _ : ℕ => P) P C ∅ ∧
    PointConvergesWithin C.toSeqCorrespondence ∅
      (fun _ : ℕ => pointUnivPoint 0) (pointUnivPoint 0) ∧
    IsStaticMetricFlow P.X ∧
    NoncollapsedMetricFlow P.X 0 R.toRegularSpacetimeData 1 |Real.log euclideanZeroTotalVol| ∧
    (smoothConvergenceSet C ∅ (fun _ => R) R).Nonempty ∧
    P.X.IsNaturalOpen (smoothConvergenceSet C ∅ (fun _ => R) R) := by
  dsimp only
  refine ⟨fConvergesWithin_const staticEuclideanZeroFlowPair (empty_subset _),
    pointConvergesWithin_pairReflOver staticEuclideanZeroFlowPair (pointUnivPoint 0),
    staticEuclideanZeroStaticMetricFlow.isStaticMetricFlow,
    staticEuclideanZero_noncollapsedMetricFlow zero_lt_one,
    smoothConvergenceSet_staticEuclideanZero_nonempty,
    isNaturalOpen_smoothConvergenceSet_staticEuclideanZero.1⟩

end GenericTypeI

end
