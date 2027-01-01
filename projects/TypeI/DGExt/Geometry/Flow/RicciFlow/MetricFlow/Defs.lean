module

public import DGExt.Analysis.Measure.Wasserstein.Defs
public import DGExt.Analysis.Measure.Wasserstein.Variance
public import DGExt.Analysis.Measure.GromovProkhorov.Defs
public import DifferentialGeometry.Geometry.Metric.EuclideanCone
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Metric flows, heat and conjugate heat flows, `H`-concentration, `P*`-neighborhoods, and solitons

This file formalizes the definitions of Section 3 (`\section{Metric Flows}`) of R. H. Bamler,
*Compactness theory of the space of Super Ricci flows*, Invent. Math. 233 (2023), 1121--1277
(pp. 1141--1162; arXiv:2008.09298v2, lines 904--1820):

* `bamlerErf`: the heat-kernel error function $\Phi : \mathbb{R} \to (0, 1)$ satisfying
  $\Phi'(x) = (4\pi)^{-1/2} e^{-x^2/4}$, $\lim_{x \to -\infty} \Phi(x) = 0$, and
  $\lim_{x \to \infty} \Phi(x) = 1$ (equation (3.1), p. 1141; arXiv line 911), together with its
  positivity, upper bound by `1`, derivative, and limits at `-\infty` and `+\infty`.
* `MetricFlow`: a metric flow over a time subset $I \subseteq \mathbb{R}$ (Definition 3.1, p. 1142;
  arXiv Definition 3.2, lines 918--945).
* `MetricFlow.restrict`: restriction $\mathcal{X}_{I'}$ of a metric flow to $I' \subseteq I$
  (Definition 3.5, p. 1143; arXiv Definition 3.8, lines 990--996).
* `IsTimePreserving`, `IsTimeEquivariant`, `IsTimeSlicePreserving`, `IsFlowIsometry`,
  `IsFlowIsometryOver`, `IsAEFlowIsometry`, `IsFlowIsometricEmbedding`: maps and isometries between
  metric flows (Definitions 3.6--3.7, pp. 1143--1144; arXiv lines 1004--1029).
* `IsHeatFlow` and `IsConjHeatFlow`: heat flows and conjugate heat flows on a metric flow
  (Definitions 3.8 and 3.13, pp. 1144--1145; arXiv Definitions 3.6 and 3.10, lines 1037--1042 and
  1101--1106).
* `IsHConcentrated` and `IsHCenter`: $H$-concentration and $H$-centers (Definitions 3.21 and 3.24,
  pp. 1148--1149; arXiv Definitions 3.19 and 3.21, lines 1238--1243 and 1281--1284).
* `pStarNbhd`, `pStarBall`, `pStarBallMinus`, `pStarBallPlus`: $P^*$-parabolic neighborhoods and
  balls (Definitions 3.27--3.28, p. 1150; arXiv lines 1323--1341).
* `IsNaturalOpen` and `naturalTopology`: the natural topology on a metric flow (Definition 3.32,
  p. 1152; arXiv Definition 3.31, lines 1395--1397).
* `MetricFlow.prod`: Cartesian product of two metric flows over $I$ with the $L^2$ Euclidean product
  metric $d^{12}_t = \sqrt{(d^1_t)^2 + (d^2_t)^2}$ and product conjugate heat kernels
  $\nu^1_{x_1; s} \otimes \nu^2_{x_2; s}$ (Definition 3.38, p. 1157; arXiv lines 1608--1613).
* `StaticModel`, `IsStaticMetricFlow`, `MetricSolitonModel`, `IsMetricSoliton`, `StaticConeModel`,
  `IsStaticCone`: static metric flows, metric solitons (using the corrected published scale
  $\sqrt{|t|} d = \sqrt{-t} d$ from Definition 3.42(1), p. 1158, fixing the arXiv line 1657 typo
  $\sqrt{t} d$), and static cones reusing `Metric.EuclideanCone` from DGprod (Definitions 3.40,
  3.42, 3.46, pp. 1157--1159; arXiv lines 1631--1661, 1715--1723).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow

universe u

/-! ### Bamler's error function $\Phi$ -/

/-- The integrand $(4\pi)^{-1/2} e^{-y^2/4}$ of Bamler's error function $\Phi$
(Invent. Math. 233 (2023), eq. (3.1), p. 1141; arXiv:2008.09298v2, eq. `eq_erf`, line 911). -/
def bamlerErfIntegrand (y : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)

/-- Bamler's antiderivative $\Phi : \mathbb{R} \to (0, 1)$,
$\Phi(x) = \int_{-\infty}^x (4\pi)^{-1/2} e^{-y^2/4} \, dy$
(Invent. Math. 233 (2023), eq. (3.1), p. 1141; arXiv:2008.09298v2, eq. `eq_erf`, line 911). -/
def bamlerErf (x : ℝ) : ℝ :=
  ∫ y in Iic x, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / 4)

theorem bamlerErf_eq_integral_Iic (x : ℝ) :
    bamlerErf x = ∫ y in Iic x, bamlerErfIntegrand y :=
  rfl

theorem bamlerErfIntegrand_pos (y : ℝ) : 0 < bamlerErfIntegrand y := by
  unfold bamlerErfIntegrand
  positivity

theorem bamlerErfIntegrand_nonneg (y : ℝ) : 0 ≤ bamlerErfIntegrand y :=
  (bamlerErfIntegrand_pos y).le

@[simp]
theorem support_bamlerErfIntegrand : Function.support bamlerErfIntegrand = univ := by
  ext y
  simp [(bamlerErfIntegrand_pos y).ne']

@[fun_prop]
theorem continuous_bamlerErfIntegrand : Continuous bamlerErfIntegrand := by
  unfold bamlerErfIntegrand
  fun_prop

theorem integrable_bamlerErfIntegrand : Integrable bamlerErfIntegrand := by
  have h : bamlerErfIntegrand =
      fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    ext y
    unfold bamlerErfIntegrand
    ring_nf
  rw [h]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

theorem integral_bamlerErfIntegrand : (∫ y : ℝ, bamlerErfIntegrand y) = 1 := by
  have h : bamlerErfIntegrand =
      fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    ext y
    unfold bamlerErfIntegrand
    ring_nf
  rw [h, integral_const_mul, integral_gaussian (1 / 4 : ℝ)]
  have hpi : 0 < 4 * Real.pi := by positivity
  have hdiv : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
  rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_add hpi]
  norm_num

/-- Sanity lemma: $0 < \Phi(x)$ for all $x \in \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), eq. (3.1), p. 1141; arXiv:2008.09298v2, line 909). -/
theorem bamlerErf_pos (x : ℝ) : 0 < bamlerErf x := by
  rw [bamlerErf_eq_integral_Iic]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ bamlerErfIntegrand_nonneg) integrable_bamlerErfIntegrand.integrableOn]
  simp [Real.volume_Iic]

/-- Sanity lemma: $\Phi(x) < 1$ for all $x \in \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), eq. (3.1), p. 1141; arXiv:2008.09298v2, line 909). -/
theorem bamlerErf_lt_one (x : ℝ) : bamlerErf x < 1 := by
  have hsum := integral_add_compl (s := Iic x) measurableSet_Iic integrable_bamlerErfIntegrand
  rw [integral_bamlerErfIntegrand, compl_Iic] at hsum
  have hpos : 0 < ∫ y in Ioi x, bamlerErfIntegrand y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ bamlerErfIntegrand_nonneg) integrable_bamlerErfIntegrand.integrableOn]
    simp [Real.volume_Ioi]
  rw [bamlerErf_eq_integral_Iic]
  linarith

/-- Sanity lemma: $\Phi'(x) = (4\pi)^{-1/2} e^{-x^2/4}$
(Bamler, Invent. Math. 233 (2023), eq. (3.1), p. 1141; arXiv:2008.09298v2, line 911). -/
theorem hasDerivAt_bamlerErf (x : ℝ) :
    HasDerivAt bamlerErf ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 4)) x := by
  have hsplit : bamlerErf = fun z => bamlerErf 0 + ∫ y in (0 : ℝ)..z, bamlerErfIntegrand y := by
    ext z
    have hsub := intervalIntegral.integral_Iic_sub_Iic
      (f := bamlerErfIntegrand) (a := 0) (b := z)
      integrable_bamlerErfIntegrand.integrableOn integrable_bamlerErfIntegrand.integrableOn
    simp only [bamlerErf_eq_integral_Iic] at hsub ⊢
    linarith
  rw [hsplit]
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (continuous_bamlerErfIntegrand.intervalIntegrable 0 x)
    (continuous_bamlerErfIntegrand.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_bamlerErfIntegrand.continuousAt
  simpa only [bamlerErfIntegrand] using hftc.const_add (bamlerErf 0)

/-- Continuity of Bamler's error function $\Phi$. -/
@[fun_prop]
theorem continuous_bamlerErf : Continuous bamlerErf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bamlerErf x).continuousAt

/-- Sanity lemma: $\lim_{x \to -\infty} \Phi(x) = 0$
(Bamler, Invent. Math. 233 (2023), eq. (3.1), p. 1141; arXiv:2008.09298v2, line 911). -/
theorem tendsto_bamlerErf_atBot : Tendsto bamlerErf atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

/-- Sanity lemma: $\lim_{x \to \infty} \Phi(x) = 1$
(Bamler, Invent. Math. 233 (2023), eq. (3.1), p. 1141; arXiv:2008.09298v2, line 911). -/
theorem tendsto_bamlerErf_atTop : Tendsto bamlerErf atTop (𝓝 1) := by
  rw [← integral_bamlerErfIntegrand]
  exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated
    integrable_bamlerErfIntegrand

/-! ### Definition of a metric flow -/

/-- The time-slice $\mathcal{X}_t := \mathfrak{t}^{-1}(t) =
\{x \in \mathcal{X} \mid \mathfrak{t}(x) = t\}$ of a point set `X` with time-function `tf : X → ℝ`
(Bamler, Invent. Math. 233 (2023), Definition 3.1(2), p. 1142; arXiv:2008.09298v2,
Definition 3.2(2), line 928). -/
abbrev MetricFlowSlice (X : Type u) (tf : X → ℝ) (t : ℝ) : Type u :=
  {x : X // tf x = t}

/-- The time-slab $\mathcal{X}_{I'} := \mathfrak{t}^{-1}(I') =
\{x \in \mathcal{X} \mid \mathfrak{t}(x) \in I'\}$ of a point set `X` with time-function
`tf : X → ℝ` (Bamler, Invent. Math. 233 (2023), Definition 3.1(2), p. 1142; arXiv:2008.09298v2,
Definition 3.2(2), line 928). -/
abbrev MetricFlowSlab (X : Type u) (tf : X → ℝ) (I' : Set ℝ) : Type u :=
  {x : X // tf x ∈ I'}

/-- A metric flow over a subset $I \subseteq \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), Definition 3.1, p. 1142; arXiv:2008.09298v2,
Definition 3.2, `Def_metric_flow`, lines 918--945).

Each time-slice $\mathcal{X}_t = \{x : X // \mathfrak{t}(x) = t\}$ carries a complete separable
metric space structure with its Borel $\sigma$-algebra. (For $t \notin I$, $\mathcal{X}_t$ is empty
by `tf_mem`, so extending the slice instances to all $t : \mathbb{R}$ carries no extra mathematical
assumption while allowing typeclass synthesis on `X.Slice t` without proof arguments.) -/
structure MetricFlow where
  /-- The time subset $I \subseteq \mathbb{R}$ (not required to be an interval; see Remark 3.2,
  arXiv line 962). -/
  I : Set ℝ
  /-- (1) The point set $\mathcal{X}$. -/
  X : Type u
  /-- (2) The time-function $\mathfrak{t} : \mathcal{X} \to \mathbb{R}$. -/
  tf : X → ℝ
  /-- (2) The time-function takes values in $I$: $\mathfrak{t} : \mathcal{X} \to I$. -/
  tf_mem : ∀ x : X, tf x ∈ I
  /-- (3) The metric $d_t$ on each time-slice $\mathcal{X}_t = \{x : X // \mathfrak{t}(x) = t\}$. -/
  metric : ∀ t : ℝ, MetricSpace (MetricFlowSlice X tf t)
  /-- (3) The Borel $\sigma$-algebra on each time-slice $\mathcal{X}_t$. -/
  measurable : ∀ t : ℝ, MeasurableSpace (MetricFlowSlice X tf t)
  /-- (3) The measurable space on $\mathcal{X}_t$ is the Borel $\sigma$-algebra of $d_t$. -/
  borel : ∀ t : ℝ,
    @BorelSpace (MetricFlowSlice X tf t)
      (metric t).toUniformSpace.toTopologicalSpace (measurable t)
  /-- (3) Completeness of $(\mathcal{X}_t, d_t)$. -/
  complete : ∀ t : ℝ, @CompleteSpace (MetricFlowSlice X tf t) (metric t).toUniformSpace
  /-- (3) Separability of $(\mathcal{X}_t, d_t)$. -/
  separable : ∀ t : ℝ,
    @TopologicalSpace.SeparableSpace (MetricFlowSlice X tf t)
      (metric t).toUniformSpace.toTopologicalSpace
  /-- (4) The conjugate heat kernel measures $\nu_{x; s} \in \mathcal{P}(\mathcal{X}_s)$ for
  $x \in \mathcal{X}$, $s \in I$, $s \le \mathfrak{t}(x)$. -/
  nu : ∀ (x : X) (s : ℝ) (_hs : s ∈ I) (_hst : s ≤ tf x),
    @ProbabilityMeasure (MetricFlowSlice X tf s) (measurable s)
  /-- (5) $\nu_{x; \mathfrak{t}(x)} = \delta_x$ for all $x \in \mathcal{X}$. -/
  nu_self : ∀ x : X,
    nu x (tf x) (tf_mem x) le_rfl =
      @diracProba (MetricFlowSlice X tf (tf x)) (measurable (tf x)) ⟨x, rfl⟩
  /-- (6) Bamler's $\Phi$-Lipschitz gradient property (Definition 3.1(6), p. 1142; arXiv
  Definition 3.2(6), lines 933--938): for all $s, t \in I$ with $s < t$, $T \ge 0$, and any
  measurable $u_s : \mathcal{X}_s \to [0, 1]$ such that if $T > 0$ then $u_s = \Phi \circ f_s$
  for some $T^{-1/2}$-Lipschitz $f_s : \mathcal{X}_s \to \mathbb{R}$, the induced function
  $u_t(x) = \int_{\mathcal{X}_s} u_s \, d\nu_{x; s}$ on $\mathcal{X}_t$ is either constant or of
  the form $u_t = \Phi \circ f_t$ for some $(t - s + T)^{-1/2}$-Lipschitz
  $f_t : \mathcal{X}_t \to \mathbb{R}$. -/
  phi_lipschitz :
    ∀ (s t : ℝ) (hs : s ∈ I) (_ht : t ∈ I) (hst : s < t) (T : ℝ), 0 ≤ T →
      ∀ u_s : MetricFlowSlice X tf s → ℝ,
        @Measurable (MetricFlowSlice X tf s) ℝ (measurable s) _ u_s →
        (∀ y : MetricFlowSlice X tf s, u_s y ∈ Icc (0 : ℝ) 1) →
        (0 < T → ∃ f_s : MetricFlowSlice X tf s → ℝ,
          @LipschitzWith (MetricFlowSlice X tf s) ℝ
            (metric s).toPseudoMetricSpace.toPseudoEMetricSpace _
            (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s ∧
          u_s = bamlerErf ∘ f_s) →
        (∃ c : ℝ, ∀ x : MetricFlowSlice X tf t,
          (∫ y : MetricFlowSlice X tf s, u_s y
            ∂((nu x.1 s hs (hst.le.trans_eq x.2.symm) :
                @ProbabilityMeasure (MetricFlowSlice X tf s) (measurable s)) :
              @Measure (MetricFlowSlice X tf s) (measurable s))) = c) ∨
        (∃ f_t : MetricFlowSlice X tf t → ℝ,
          @LipschitzWith (MetricFlowSlice X tf t) ℝ
            (metric t).toPseudoMetricSpace.toPseudoEMetricSpace _
            (Real.toNNReal ((t - s + T) ^ (-(1 : ℝ) / 2))) f_t ∧
          ∀ x : MetricFlowSlice X tf t,
            (∫ y : MetricFlowSlice X tf s, u_s y
              ∂((nu x.1 s hs (hst.le.trans_eq x.2.symm) :
                  @ProbabilityMeasure (MetricFlowSlice X tf s) (measurable s)) :
                @Measure (MetricFlowSlice X tf s) (measurable s))) = bamlerErf (f_t x))
  /-- (7) The reproduction formula (Definition 3.1(7), p. 1142; arXiv Definition 3.2(7),
  lines 939--942): for any $t_1, t_2, t_3 \in I$ with $t_1 \le t_2 \le t_3$,
  $x \in \mathcal{X}_{t_3}$, and any Borel set $S \subseteq \mathcal{X}_{t_1}$,
  $\nu_{x; t_1}(S) = \int_{\mathcal{X}_{t_2}} \nu_{y; t_1}(S) \, d\nu_{x; t_2}(y)$. -/
  reproduction :
    ∀ (t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (_ht₃ : t₃ ∈ I)
      (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) (x : MetricFlowSlice X tf t₃)
      (S : Set (MetricFlowSlice X tf t₁)),
      @MeasurableSet (MetricFlowSlice X tf t₁) (measurable t₁) S →
      (((nu x.1 t₁ ht₁ ((ht₁₂.trans ht₂₃).trans_eq x.2.symm) :
          @ProbabilityMeasure (MetricFlowSlice X tf t₁) (measurable t₁)) :
        @Measure (MetricFlowSlice X tf t₁) (measurable t₁)) S) =
      ∫⁻ y : MetricFlowSlice X tf t₂,
        (((nu y.1 t₁ ht₁ (ht₁₂.trans_eq y.2.symm) :
            @ProbabilityMeasure (MetricFlowSlice X tf t₁) (measurable t₁)) :
          @Measure (MetricFlowSlice X tf t₁) (measurable t₁)) S)
        ∂(((nu x.1 t₂ ht₂ (ht₂₃.trans_eq x.2.symm) :
            @ProbabilityMeasure (MetricFlowSlice X tf t₂) (measurable t₂)) :
          @Measure (MetricFlowSlice X tf t₂) (measurable t₂)))

namespace MetricFlow

/-- The time-slice $\mathcal{X}_t = \{x : \mathcal{X} // \mathfrak{t}(x) = t\}$ of a metric flow. -/
abbrev Slice (X : MetricFlow.{u}) (t : ℝ) : Type u :=
  MetricFlowSlice X.X X.tf t

/-- Lowercase alias for `MetricFlow.Slice`. -/
abbrev slice (X : MetricFlow.{u}) (t : ℝ) : Type u :=
  MetricFlowSlice X.X X.tf t

/-- The time-slab $\mathcal{X}_{I'} = \{x : \mathcal{X} // \mathfrak{t}(x) \in I'\}$ of a metric
flow. -/
abbrev Slab (X : MetricFlow.{u}) (I' : Set ℝ) : Type u :=
  MetricFlowSlab X.X X.tf I'

instance instMetricSpaceSlice (X : MetricFlow.{u}) (t : ℝ) : MetricSpace (X.Slice t) :=
  X.metric t

instance instMeasurableSpaceSlice (X : MetricFlow.{u}) (t : ℝ) : MeasurableSpace (X.Slice t) :=
  X.measurable t

instance instBorelSpaceSlice (X : MetricFlow.{u}) (t : ℝ) : BorelSpace (X.Slice t) :=
  X.borel t

instance instCompleteSpaceSlice (X : MetricFlow.{u}) (t : ℝ) : CompleteSpace (X.Slice t) :=
  X.complete t

instance instSeparableSpaceSlice (X : MetricFlow.{u}) (t : ℝ) :
    TopologicalSpace.SeparableSpace (X.Slice t) :=
  X.separable t

instance instSecondCountableTopologySlice (X : MetricFlow.{u}) (t : ℝ) :
    SecondCountableTopology (X.Slice t) :=
  UniformSpace.secondCountable_of_separable (X.Slice t)

/-- Helper lemma for Property (5) when the time parameter $t$ is given with an equality
$\mathfrak{t}(x) = t$: $\nu_{x; t} = \delta_x$. -/
theorem nu_eq_diracProba_of_tf_eq (X : MetricFlow.{u}) (x : X.X) (t : ℝ)
    (ht : t ∈ X.I) (hxt : X.tf x = t) :
    X.nu x t ht hxt.symm.le = diracProba ⟨x, hxt⟩ := by
  subst hxt
  exact X.nu_self x

/-- For any $s, t \in I$ with $s \le t$ and any Borel set $S \subseteq \mathcal{X}_s$, the map
$x \mapsto \nu_{x; s}(S)$ on $\mathcal{X}_t$ is measurable (by Property (5) when $s = t$ and
Property (6) with $T = 0$ applied to $\mathbf{1}_S$ when $s < t$). -/
theorem measurable_nu_apply (X : MetricFlow.{u}) (s t : ℝ) (hs : s ∈ X.I) (ht : t ∈ X.I)
    (hst : s ≤ t) (S : Set (X.Slice s)) (hS : MeasurableSet S) :
    Measurable (fun x : X.Slice t =>
      ((X.nu x.1 s hs (hst.trans_eq x.2.symm) : Measure (X.Slice s)) S)) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · have hcongr : (fun x : X.Slice s =>
        ((X.nu x.1 s hs (le_rfl.trans_eq x.2.symm) : Measure (X.Slice s)) S)) =
        S.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x
      have hself : X.nu x.1 s hs (le_rfl.trans_eq x.2.symm) = diracProba x :=
        X.nu_eq_diracProba_of_tf_eq x.1 s hs x.2
      rw [hself]
      exact Measure.dirac_apply' x hS
    rw [hcongr]
    exact measurable_const.indicator hS
  · let u_s : X.Slice s → ℝ := S.indicator (fun _ => (1 : ℝ))
    have hu_meas : Measurable u_s := measurable_const.indicator hS
    have hu_range : ∀ y : X.Slice s, u_s y ∈ Icc (0 : ℝ) 1 := by
      intro y
      by_cases hy : y ∈ S <;> simp [u_s, hy]
    have hint : ∀ x : X.Slice t,
        (∫ y : X.Slice s, u_s y
          ∂(X.nu x.1 s hs (hlt.le.trans_eq x.2.symm) : Measure (X.Slice s))) =
        (((X.nu x.1 s hs (hlt.le.trans_eq x.2.symm) : Measure (X.Slice s)) S)).toReal := by
      intro x
      simp [u_s, integral_indicator_const _ hS, Measure.real_def]
    have hreal_meas : Measurable (fun x : X.Slice t =>
        (((X.nu x.1 s hs (hlt.le.trans_eq x.2.symm) : Measure (X.Slice s)) S)).toReal) := by
      rcases X.phi_lipschitz s t hs ht hlt 0 le_rfl u_s hu_meas hu_range
          (fun h => False.elim (lt_irrefl 0 h)) with ⟨c, hc⟩ | ⟨f_t, hf_lip, hf_eq⟩
      · have hconst : (fun x : X.Slice t =>
            (((X.nu x.1 s hs (hlt.le.trans_eq x.2.symm) : Measure (X.Slice s)) S)).toReal) =
            fun _ => c := by
          ext x
          rw [← hint x, hc x]
        rw [hconst]
        exact measurable_const
      · have hfeq : (fun x : X.Slice t =>
            (((X.nu x.1 s hs (hlt.le.trans_eq x.2.symm) : Measure (X.Slice s)) S)).toReal) =
            bamlerErf ∘ f_t := by
          ext x
          rw [← hint x, hf_eq x, Function.comp_apply]
        rw [hfeq]
        exact (continuous_bamlerErf.comp hf_lip.continuous).measurable
    have hofReal : (fun x : X.Slice t =>
        ((X.nu x.1 s hs (hlt.le.trans_eq x.2.symm) : Measure (X.Slice s)) S)) =
        fun x : X.Slice t =>
          ENNReal.ofReal
            (((X.nu x.1 s hs (hlt.le.trans_eq x.2.symm) : Measure (X.Slice s)) S)).toReal := by
      ext x
      exact (ENNReal.ofReal_toReal (measure_ne_top _ S)).symm
    rw [hofReal]
    exact ENNReal.measurable_ofReal.comp hreal_meas

/-! ### Restriction of a metric flow -/

/-- The canonical injection from the time-$t$ slice of the restricted slab $\mathcal{X}_{I'}$ to
$\mathcal{X}_t$. -/
def restrictSliceToSlice (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ)
    (x : MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t) : X.Slice t :=
  ⟨x.1.1, x.2⟩

theorem restrictSliceToSlice_injective (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) :
    Function.Injective (X.restrictSliceToSlice I' t) := by
  intro x y hxy
  exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : X.Slice t → X.X) hxy))

/-- When $t \in I'$, the time-$t$ slice of $\mathcal{X}_{I'}$ is canonically equivalent to
$\mathcal{X}_t$. -/
def restrictSliceEquiv (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) (ht : t ∈ I') :
    MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t ≃ X.Slice t where
  toFun := X.restrictSliceToSlice I' t
  invFun y := ⟨⟨y.1, y.2.symm ▸ ht⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instMetricSpaceRestrictSlice (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) :
    MetricSpace (MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t) :=
  MetricSpace.induced (X.restrictSliceToSlice I' t) (X.restrictSliceToSlice_injective I' t)
    (X.metric t)

instance instMeasurableSpaceRestrictSlice (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) :
    MeasurableSpace (MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t) :=
  _root_.borel (MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t)

instance instBorelSpaceRestrictSlice (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) :
    BorelSpace (MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t) :=
  ⟨rfl⟩

theorem isClosedEmbedding_restrictSliceToSlice (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) :
    Topology.IsClosedEmbedding (X.restrictSliceToSlice I' t) := by
  refine ⟨⟨⟨rfl⟩, X.restrictSliceToSlice_injective I' t⟩, ?_⟩
  by_cases ht : t ∈ I'
  · have hrange : range (X.restrictSliceToSlice I' t) = univ :=
      (X.restrictSliceEquiv I' t ht).surjective.range_eq
    rw [hrange]
    exact isClosed_univ
  · have hrange : range (X.restrictSliceToSlice I' t) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨x, _⟩
      exact ht (x.2 ▸ x.1.2)
    rw [hrange]
    exact isClosed_empty

/-- When $t \in I'$, `restrictSliceEquiv` is a homeomorphism. -/
def restrictSliceHomeomorph (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) (ht : t ∈ I') :
    MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t ≃ₜ X.Slice t where
  toEquiv := X.restrictSliceEquiv I' t ht
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- When $t \in I'$, `restrictSliceEquiv` is a uniform equivalence. -/
def restrictSliceUniformEquiv (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) (ht : t ∈ I') :
    MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t ≃ᵤ X.Slice t where
  toEquiv := X.restrictSliceEquiv I' t ht
  uniformContinuous_toFun := uniformContinuous_comap
  uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id

/-- When $t \in I'$, `restrictSliceEquiv` is a measurable equivalence. -/
def restrictSliceMeasurableEquiv (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) (ht : t ∈ I') :
    MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t ≃ᵐ X.Slice t where
  toEquiv := X.restrictSliceEquiv I' t ht
  measurable_toFun := (X.restrictSliceHomeomorph I' t ht).continuous_toFun.measurable
  measurable_invFun := (X.restrictSliceHomeomorph I' t ht).continuous_invFun.measurable

/-- When $t \in I'$, `restrictSliceEquiv` is an isometric equivalence. -/
def restrictSliceIsometryEquiv (X : MetricFlow.{u}) (I' : Set ℝ) (t : ℝ) (ht : t ∈ I') :
    MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t ≃ᵢ X.Slice t where
  toEquiv := X.restrictSliceEquiv I' t ht
  isometry_toFun := fun _ _ => rfl

/-- Restriction $\mathcal{X}_{I'}$ of a metric flow $\mathcal{X}$ over $I$ to a subset
$I' \subseteq I$ (Bamler, Invent. Math. 233 (2023), Definition 3.5, p. 1143; arXiv:2008.09298v2,
Definition 3.8, eq. `eq_restriction_m_flow`, lines 990--996). -/
def restrict (X : MetricFlow.{u}) (I' : Set ℝ) (hI' : I' ⊆ X.I) : MetricFlow.{u} where
  I := I'
  X := X.Slab I'
  tf := fun x => X.tf x.1
  tf_mem := fun x => x.2
  metric := fun t => X.instMetricSpaceRestrictSlice I' t
  measurable := fun t => X.instMeasurableSpaceRestrictSlice I' t
  borel := fun t => X.instBorelSpaceRestrictSlice I' t
  complete := fun t => by
    by_cases ht : t ∈ I'
    · exact (X.restrictSliceUniformEquiv I' t ht).completeSpace_iff.mpr inferInstance
    · refine ⟨fun {f} hf => ?_⟩
      have : Filter.NeBot f := hf.1
      obtain ⟨x⟩ := Filter.nonempty_of_neBot f
      exact False.elim (ht (x.2 ▸ x.1.2))
  separable := fun t => by
    have : SecondCountableTopology (MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t) :=
      (X.isClosedEmbedding_restrictSliceToSlice I' t).toIsInducing.secondCountableTopology
    exact TopologicalSpace.SecondCountableTopology.to_separableSpace
  nu := fun x s hs hst =>
    let e := (X.restrictSliceMeasurableEquiv I' s hs).symm
    ⟨(X.nu x.1 s (hI' hs) hst : Measure (X.Slice s)).map e,
      ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  nu_self := fun x => by
    let e := (X.restrictSliceMeasurableEquiv I' (X.tf x.1) x.2).symm
    ext S hS
    simp only [ProbabilityMeasure.coe_mk, diracProba]
    rw [Measure.map_apply e.measurable hS]
    have hself : (X.nu x.1 (X.tf x.1) (hI' x.2) le_rfl : Measure (X.Slice (X.tf x.1))) =
        Measure.dirac ⟨x.1, rfl⟩ :=
      congrArg Subtype.val (X.nu_self x.1)
    rw [hself, Measure.dirac_apply' _ (e.measurable hS), Measure.dirac_apply' _ hS]
    rfl
  phi_lipschitz := fun s t hs ht hst T hT u_s hu_meas hu_range hu_lip => by
    let es := X.restrictSliceMeasurableEquiv I' s hs
    let et := X.restrictSliceMeasurableEquiv I' t ht
    let u_s' : X.Slice s → ℝ := u_s ∘ es.symm
    have hu_meas' : Measurable u_s' := hu_meas.comp es.symm.measurable
    have hu_range' : ∀ y : X.Slice s, u_s' y ∈ Icc (0 : ℝ) 1 := fun y => hu_range (es.symm y)
    have hu_lip' : 0 < T → ∃ f_s' : X.Slice s → ℝ,
        LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s' ∧ u_s' = bamlerErf ∘ f_s' := by
      intro hTpos
      obtain ⟨f_s, hf_lip, rfl⟩ := hu_lip hTpos
      refine ⟨f_s ∘ es.symm, ?_, rfl⟩
      have hlip : LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2)) * 1) (f_s ∘ es.symm) :=
        hf_lip.comp (X.restrictSliceIsometryEquiv I' s hs).symm.isometry.lipschitzWith
      simpa only [mul_one] using hlip
    have hint_eq : ∀ x : MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t,
        (∫ y, u_s y ∂((X.nu x.1.1 s (hI' hs) (hst.le.trans_eq x.2.symm) :
          Measure (X.Slice s)).map es.symm)) =
        ∫ y, u_s' y ∂(X.nu (et x).1 s (hI' hs) (hst.le.trans_eq (et x).2.symm) :
          Measure (X.Slice s)) := by
      intro x
      exact integral_map es.symm.measurable.aemeasurable hu_meas.aestronglyMeasurable
    rcases X.phi_lipschitz s t (hI' hs) (hI' ht) hst T hT u_s' hu_meas' hu_range' hu_lip' with
      ⟨c, hc⟩ | ⟨f_t', hf_lip', hf_eq'⟩
    · left
      refine ⟨c, fun x => ?_⟩
      change (∫ y, u_s y ∂((X.nu x.1.1 s (hI' hs) (hst.le.trans_eq x.2.symm) :
        Measure (X.Slice s)).map es.symm)) = c
      rw [hint_eq x]
      exact hc (et x)
    · right
      refine ⟨f_t' ∘ et, ?_, fun x => ?_⟩
      · have hlip :
            @LipschitzWith (MetricFlowSlice (X.Slab I') (fun z => X.tf z.1) t) ℝ
              (X.instMetricSpaceRestrictSlice I' t).toPseudoMetricSpace.toPseudoEMetricSpace _
              (Real.toNNReal ((t - s + T) ^ (-(1 : ℝ) / 2)) * 1) (f_t' ∘ et) :=
          hf_lip'.comp (X.restrictSliceIsometryEquiv I' t ht).isometry.lipschitzWith
        simpa only [mul_one] using hlip
      · change (∫ y, u_s y ∂((X.nu x.1.1 s (hI' hs) (hst.le.trans_eq x.2.symm) :
          Measure (X.Slice s)).map es.symm)) = bamlerErf (f_t' (et x))
        rw [hint_eq x]
        exact hf_eq' (et x)
  reproduction := fun t₁ t₂ t₃ ht₁ ht₂ ht₃ ht₁₂ ht₂₃ x S hS => by
    let e₁ := X.restrictSliceMeasurableEquiv I' t₁ ht₁
    let e₂ := X.restrictSliceMeasurableEquiv I' t₂ ht₂
    let e₃ := X.restrictSliceMeasurableEquiv I' t₃ ht₃
    have hS' : MeasurableSet (e₁.symm ⁻¹' S) := e₁.symm.measurable hS
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply e₁.symm.measurable hS]
    have hrep := X.reproduction t₁ t₂ t₃ (hI' ht₁) (hI' ht₂) (hI' ht₃) ht₁₂ ht₂₃ (e₃ x)
      (e₁.symm ⁻¹' S) hS'
    have hmap₂ :
        ∫⁻ y, ((X.nu y.1.1 t₁ (hI' ht₁) (ht₁₂.trans_eq y.2.symm) :
            Measure (X.Slice t₁)).map e₁.symm) S
          ∂((X.nu x.1.1 t₂ (hI' ht₂) (ht₂₃.trans_eq x.2.symm) :
            Measure (X.Slice t₂)).map e₂.symm) =
        ∫⁻ y : X.Slice t₂,
          ((X.nu y.1 t₁ (hI' ht₁) (ht₁₂.trans_eq y.2.symm) :
            Measure (X.Slice t₁)) (e₁.symm ⁻¹' S))
          ∂(X.nu (e₃ x).1 t₂ (hI' ht₂) (ht₂₃.trans_eq (e₃ x).2.symm) :
            Measure (X.Slice t₂)) := by
      rw [e₂.symm.measurableEmbedding.lintegral_map]
      congr 1
      ext y
      exact Measure.map_apply e₁.symm.measurable hS
    exact hrep.trans hmap₂.symm

end MetricFlow

/-! ### Maps and isometries between metric flows -/

/-- A map $\phi : U \to \mathcal{X}^2$ on a subset $U \subseteq \mathcal{X}^1$ is time-preserving on
$U$ if $\mathfrak{t}(\phi(x)) = \mathfrak{t}(x)$ for all $x \in U$ (Bamler, Invent. Math. 233
(2023), Definition 3.6(1), p. 1143; arXiv:2008.09298v2, lines 1004--1007). -/
def IsTimePreservingOn (X₁ X₂ : MetricFlow.{u}) (U : Set X₁.X) (φ : X₁.X → X₂.X) : Prop :=
  ∀ x ∈ U, X₂.tf (φ x) = X₁.tf x

/-- A map $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ is time-preserving if
$\mathfrak{t}(\phi(x)) = \mathfrak{t}(x)$ for all $x \in \mathcal{X}^1$ (Bamler, Invent. Math. 233
(2023), Definition 3.6(1), p. 1143; arXiv:2008.09298v2, lines 1004--1007). -/
def IsTimePreserving (X₁ X₂ : MetricFlow.{u}) (φ : X₁.X → X₂.X) : Prop :=
  ∀ x : X₁.X, X₂.tf (φ x) = X₁.tf x

/-- The induced map $\phi_t : \mathcal{X}^1_t \to \mathcal{X}^2_t$ on the time-$t$ slice of a
time-preserving map $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ (Bamler, Invent. Math. 233 (2023),
p. 1144; arXiv:2008.09298v2, line 1013). -/
def IsTimePreserving.sliceMap {X₁ X₂ : MetricFlow.{u}} {φ : X₁.X → X₂.X}
    (hφ : IsTimePreserving X₁ X₂ φ) (t : ℝ) (x : X₁.Slice t) : X₂.Slice t :=
  ⟨φ x.1, (hφ x.1).trans x.2⟩

/-- A map $\phi : U \to \mathcal{X}^2$ on $U \subseteq \mathcal{X}^1$ is $a$-time-equivariant on $U$
if there exists $t_0 \in \mathbb{R}$ such that $\mathfrak{t}(\phi(x)) = a \mathfrak{t}(x) + t_0$ for
all $x \in U$ (Bamler, Invent. Math. 233 (2023), Definition 3.6(2), p. 1144; arXiv:2008.09298v2,
line 1008). -/
def IsTimeEquivariantOn (X₁ X₂ : MetricFlow.{u}) (a : ℝ) (U : Set X₁.X)
    (φ : X₁.X → X₂.X) : Prop :=
  ∃ t₀ : ℝ, ∀ x ∈ U, X₂.tf (φ x) = a * X₁.tf x + t₀

/-- A map $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ is $a$-time-equivariant if there exists
$t_0 \in \mathbb{R}$ such that $\mathfrak{t}(\phi(x)) = a \mathfrak{t}(x) + t_0$ for all
$x \in \mathcal{X}^1$ (Bamler, Invent. Math. 233 (2023), Definition 3.6(2), p. 1144;
arXiv:2008.09298v2, line 1008). -/
def IsTimeEquivariant (X₁ X₂ : MetricFlow.{u}) (a : ℝ) (φ : X₁.X → X₂.X) : Prop :=
  ∃ t₀ : ℝ, ∀ x : X₁.X, X₂.tf (φ x) = a * X₁.tf x + t₀

/-- A map $\phi : U \to \mathcal{X}^2$ on $U \subseteq \mathcal{X}^1$ is time-slice-preserving on
$U$ if for every $t_1 \in I^1$ there is $t_2 \in I^2$ such that $\phi(x) \in \mathcal{X}^2_{t_2}$
(i.e. $\mathfrak{t}(\phi(x)) = t_2$) for all $x \in U \cap \mathcal{X}^1_{t_1}$ (Bamler, Invent.
Math. 233 (2023), Definition 3.6(3), p. 1144; arXiv:2008.09298v2, line 1009). -/
def IsTimeSlicePreservingOn (X₁ X₂ : MetricFlow.{u}) (U : Set X₁.X)
    (φ : X₁.X → X₂.X) : Prop :=
  ∀ t₁ ∈ X₁.I, ∃ t₂ ∈ X₂.I, ∀ x ∈ U, X₁.tf x = t₁ → X₂.tf (φ x) = t₂

/-- A map $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ is time-slice-preserving if for every
$t_1 \in I^1$ there is $t_2 \in I^2$ such that $\phi(x) \in \mathcal{X}^2_{t_2}$ for all
$x \in \mathcal{X}^1_{t_1}$ (Bamler, Invent. Math. 233 (2023), Definition 3.6(3), p. 1144;
arXiv:2008.09298v2, line 1009). -/
def IsTimeSlicePreserving (X₁ X₂ : MetricFlow.{u}) (φ : X₁.X → X₂.X) : Prop :=
  ∀ t₁ ∈ X₁.I, ∃ t₂ ∈ X₂.I, ∀ x : X₁.X, X₁.tf x = t₁ → X₂.tf (φ x) = t₂

/-- A flow isometry $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ between two metric flows over the same
time subset $I \subseteq \mathbb{R}$ (Bamler, Invent. Math. 233 (2023), Definition 3.7, p. 1144;
arXiv:2008.09298v2, lines 1019--1025):
(1) for every $t \in I$, $\phi_t : (\mathcal{X}^1_t, d^1_t) \to (\mathcal{X}^2_t, d^2_t)$ is a
metric isometry (distance-preserving bijection);
(2) $(\phi_s)_* \nu^1_{x; s} = \nu^2_{\phi(x); s}$ for all $x \in \mathcal{X}^1$, $s \in I$,
$s \le \mathfrak{t}(x)$. -/
structure IsFlowIsometry (X₁ X₂ : MetricFlow.{u}) (φ : X₁.X → X₂.X) : Prop where
  /-- The two metric flows are defined over the same time subset $I$. -/
  time_set_eq : X₁.I = X₂.I
  /-- The map $\phi$ is time-preserving, so it restricts to
  $\phi_t : \mathcal{X}^1_t \to \mathcal{X}^2_t$. -/
  time_preserving : IsTimePreserving X₁ X₂ φ
  /-- (1) Each slice map $\phi_t : (\mathcal{X}^1_t, d^1_t) \to (\mathcal{X}^2_t, d^2_t)$ is a
  metric isometry (isometric and surjective, hence bijective). -/
  slice_isometry : ∀ t ∈ X₁.I,
    Isometry (time_preserving.sliceMap t) ∧ Function.Surjective (time_preserving.sliceMap t)
  /-- (2) Pushforward of the conjugate heat kernel measures:
  $(\phi_s)_* \nu^1_{x; s} = \nu^2_{\phi(x); s}$. -/
  map_nu : ∀ (x : X₁.X) (s : ℝ) (hs : s ∈ X₁.I) (hst : s ≤ X₁.tf x),
    ((X₁.nu x s hs hst : Measure (X₁.Slice s)).map (time_preserving.sliceMap s)) =
      (X₂.nu (φ x) s (time_set_eq ▸ hs) (hst.trans_eq (time_preserving x).symm) :
        Measure (X₂.Slice s))

/-- A flow isometry between $\mathcal{X}^1, \mathcal{X}^2$ over a common time subset
$I' \subseteq I^1 \cap I^2$, i.e. a flow isometry $\phi : \mathcal{X}^1_{I'} \to \mathcal{X}^2_{I'}$
(Bamler, Invent. Math. 233 (2023), Definition 3.7, p. 1144; arXiv:2008.09298v2, line 1026). -/
def IsFlowIsometryOver (X₁ X₂ : MetricFlow.{u}) (I' : Set ℝ)
    (hI₁ : I' ⊆ X₁.I) (hI₂ : I' ⊆ X₂.I)
    (φ : (X₁.restrict I' hI₁).X → (X₂.restrict I' hI₂).X) : Prop :=
  IsFlowIsometry (X₁.restrict I' hI₁) (X₂.restrict I' hI₂) φ

/-- An almost everywhere flow isometry between $\mathcal{X}^1, \mathcal{X}^2$: a flow isometry
between $\mathcal{X}^1, \mathcal{X}^2$ over $I' \subseteq I^1 \cap I^2$ where $I^1 \setminus I'$
and $I^2 \setminus I'$ have Lebesgue measure zero (Bamler, Invent. Math. 233 (2023),
Definition 3.7, p. 1144; arXiv:2008.09298v2, line 1027). -/
structure IsAEFlowIsometry (X₁ X₂ : MetricFlow.{u}) (I' : Set ℝ)
    (hI₁ : I' ⊆ X₁.I) (hI₂ : I' ⊆ X₂.I)
    (φ : (X₁.restrict I' hI₁).X → (X₂.restrict I' hI₂).X) : Prop where
  /-- $I^1 \setminus I'$ has Lebesgue measure zero. -/
  measure_diff_left : volume (X₁.I \ I') = 0
  /-- $I^2 \setminus I'$ has Lebesgue measure zero. -/
  measure_diff_right : volume (X₂.I \ I') = 0
  /-- $\phi$ is a flow isometry between $\mathcal{X}^1_{I'}$ and $\mathcal{X}^2_{I'}$. -/
  isFlowIsometry : IsFlowIsometry (X₁.restrict I' hI₁) (X₂.restrict I' hI₂) φ

/-- A flow isometric embedding of $\mathcal{X}^1$ into $\mathcal{X}^2$ when $I^1 \subseteq I^2$:
a flow isometry between $\mathcal{X}^1$ and $\mathcal{X}^2_{I^1}$ (Bamler, Invent. Math. 233 (2023),
Definition 3.7, p. 1144; arXiv:2008.09298v2, line 1028). -/
def IsFlowIsometricEmbedding (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I ⊆ X₂.I)
    (φ : X₁.X → (X₂.restrict X₁.I hI).X) : Prop :=
  IsFlowIsometry X₁ (X₂.restrict X₁.I hI) φ

/-! ### Heat flows and conjugate heat flows on a metric flow -/

namespace MetricFlow

/-- A heat flow $(u_t : \mathcal{X}_t \to \mathbb{R})_{t \in I'}$ on a metric flow $\mathcal{X}$
over $I' \subseteq I$ (Bamler, Invent. Math. 233 (2023), Definition 3.8, p. 1144;
arXiv:2008.09298v2, Definition 3.6, `Def_heat_flow`, lines 1037--1042): for all $s, t \in I'$ with
$s \le t$ and $x \in \mathcal{X}_t$, $u_s$ is integrable with respect to $d\nu_{x; s}$ and
$u_t(x) = \int_{\mathcal{X}_s} u_s \, d\nu_{x; s}$. -/
structure IsHeatFlow (X : MetricFlow.{u}) (I' : Set ℝ) (u : ∀ t : ℝ, X.Slice t → ℝ) : Prop where
  /-- The time subset $I'$ is contained in $I$. -/
  subset : I' ⊆ X.I
  /-- Integrability of $u_s$ against $d\nu_{x; s}$ for all $s \le t$ in $I'$ and
  $x \in \mathcal{X}_t$. -/
  integrable : ∀ (s t : ℝ) (hs : s ∈ I') (_ht : t ∈ I') (hst : s ≤ t) (x : X.Slice t),
    Integrable (u s) (X.nu x.1 s (subset hs) (hst.trans_eq x.2.symm) : Measure (X.Slice s))
  /-- The heat flow identity $u_t(x) = \int_{\mathcal{X}_s} u_s \, d\nu_{x; s}$. -/
  integral_eq : ∀ (s t : ℝ) (hs : s ∈ I') (_ht : t ∈ I') (hst : s ≤ t) (x : X.Slice t),
    u t x = ∫ y : X.Slice s, u s y
      ∂(X.nu x.1 s (subset hs) (hst.trans_eq x.2.symm) : Measure (X.Slice s))

/-- A conjugate heat flow $(\mu_t \in \mathcal{P}(\mathcal{X}_t))_{t \in I'}$ on a metric flow
$\mathcal{X}$ over $I' \subseteq I$ (Bamler, Invent. Math. 233 (2023), Definition 3.13, p. 1145;
arXiv:2008.09298v2, Definition 3.10, `Def_conj_heat_flow`, lines 1101--1106): for all $s, t \in I'$
with $s \le t$, $\mu_s = \int_{\mathcal{X}_t} \nu_{x; s} \, d\mu_t(x)$. -/
structure IsConjHeatFlow (X : MetricFlow.{u}) (I' : Set ℝ)
    (μ : ∀ t : ℝ, t ∈ I' → ProbabilityMeasure (X.Slice t)) : Prop where
  /-- The time subset $I'$ is contained in $I$. -/
  subset : I' ⊆ X.I
  /-- Reproduction identity $\mu_s(S) = \int_{\mathcal{X}_t} \nu_{x; s}(S) \, d\mu_t(x)$ for every
  Borel set $S \subseteq \mathcal{X}_s$. -/
  reproduction : ∀ (s t : ℝ) (hs : s ∈ I') (ht : t ∈ I') (hst : s ≤ t)
    (S : Set (X.Slice s)), MeasurableSet S →
    ((μ s hs : Measure (X.Slice s)) S) =
      ∫⁻ x : X.Slice t,
        ((X.nu x.1 s (subset hs) (hst.trans_eq x.2.symm) : Measure (X.Slice s)) S)
        ∂(μ t ht : Measure (X.Slice t))

/-! ### $H$-Concentration and $H$-centers -/

/-- A metric flow $\mathcal{X}$ is $H$-concentrated if for all $s, t \in I$ with $s \le t$ and
$x_1, x_2 \in \mathcal{X}_t$,
$\mathrm{Var}(\nu_{x_1; s}, \nu_{x_2; s}) \le d_t^2(x_1, x_2) + H(t - s)$
(Bamler, Invent. Math. 233 (2023), Definition 3.21, p. 1148; arXiv:2008.09298v2, Definition 3.19,
`Def_H_Concentration`, lines 1238--1243). Reuses `DifferentialGeometry.variance`. -/
def IsHConcentrated (X : MetricFlow.{u}) (H : ℝ) : Prop :=
  ∀ (s t : ℝ) (hs : s ∈ X.I) (_ht : t ∈ X.I) (hst : s ≤ t) (x₁ x₂ : X.Slice t),
    variance (X.nu x₁.1 s hs (hst.trans_eq x₁.2.symm))
      (X.nu x₂.1 s hs (hst.trans_eq x₂.2.symm)) ≤
      ENNReal.ofReal (dist x₁ x₂ ^ 2 + H * (t - s))

/-- A point $z \in \mathcal{X}_s$ is an $H$-center of $x \in \mathcal{X}$ at time
$s \le \mathfrak{t}(x)$ ($s \in I$) if
$\mathrm{Var}(\delta_z, \nu_{x; s}) \le H(\mathfrak{t}(x) - s)$
(Bamler, Invent. Math. 233 (2023), Definition 3.24, p. 1149; arXiv:2008.09298v2, Definition 3.21,
lines 1281--1284). Reuses `DifferentialGeometry.variance` and `MeasureTheory.diracProba`. -/
def IsHCenter (X : MetricFlow.{u}) (H : ℝ) (x : X.X) {s : ℝ} (hs : s ∈ X.I)
    (hst : s ≤ X.tf x) (z : X.Slice s) : Prop :=
  variance (diracProba z) (X.nu x s hs hst) ≤ ENNReal.ofReal (H * (X.tf x - s))

/-! ### $P^*$-parabolic neighborhoods and balls -/

/-- The $P^*$-parabolic neighborhood $P^*(x; A, -T^-, T^+) \subseteq \mathcal{X}$ around
$x \in \mathcal{X}$ with spatial radius $A$ and backward/forward time durations $T^-, T^+ \ge 0$
(Bamler, Invent. Math. 233 (2023), Definition 3.27, p. 1150; arXiv:2008.09298v2, lines 1323--1328):
the set of points $x' \in \mathcal{X}$ with
$\mathfrak{t}(x') \in [\mathfrak{t}(x) - T^-, \mathfrak{t}(x) + T^+]$ and
$d^{\mathcal{X}_{\mathfrak{t}(x) - T^-}}_{W_1}(\nu_{x; \mathfrak{t}(x) - T^-},
\nu_{x'; \mathfrak{t}(x) - T^-}) < A$.
Here `T_minus` denotes the nonnegative backward duration $T^- \ge 0$ (so the comparison time is
$\mathfrak{t}(x) - T^-$). Reuses `DifferentialGeometry.wassersteinOne`. -/
def pStarNbhd (X : MetricFlow.{u}) (x : X.X) (A T_minus T_plus : ℝ) : Set X.X :=
  {x' : X.X |
    X.tf x' ∈ Icc (X.tf x - T_minus) (X.tf x + T_plus) ∧
    ∃ (hs : X.tf x - T_minus ∈ X.I) (hst : X.tf x - T_minus ≤ X.tf x)
      (hst' : X.tf x - T_minus ≤ X.tf x'),
      wassersteinOne (X.nu x (X.tf x - T_minus) hs hst)
        (X.nu x' (X.tf x - T_minus) hs hst') < ENNReal.ofReal A}

/-- The two-sided $P^*$-parabolic ball $P^*(x; r) := P^*(x; r, -r^2, r^2)$
(Bamler, Invent. Math. 233 (2023), Definition 3.28, p. 1150; arXiv:2008.09298v2,
lines 1333--1336). -/
def pStarBall (X : MetricFlow.{u}) (x : X.X) (r : ℝ) : Set X.X :=
  X.pStarNbhd x r (r ^ 2) (r ^ 2)

/-- The backward $P^*$-parabolic ball $P^{*-}(x; r) := P^*(x; r, -r^2, 0)$
(Bamler, Invent. Math. 233 (2023), Definition 3.28, p. 1150; arXiv:2008.09298v2,
lines 1337--1340). -/
def pStarBallMinus (X : MetricFlow.{u}) (x : X.X) (r : ℝ) : Set X.X :=
  X.pStarNbhd x r (r ^ 2) 0

/-- The forward $P^*$-parabolic ball $P^{*+}(x; r) := P^*(x; r, 0, r^2)$
(Bamler, Invent. Math. 233 (2023), Definition 3.28, p. 1150; arXiv:2008.09298v2,
lines 1337--1340). -/
def pStarBallPlus (X : MetricFlow.{u}) (x : X.X) (r : ℝ) : Set X.X :=
  X.pStarNbhd x r 0 (r ^ 2)

/-! ### The natural topology on a metric flow -/

/-- Openness predicate for the natural topology on a metric flow $\mathcal{X}$
(Bamler, Invent. Math. 233 (2023), Definition 3.32, p. 1152; arXiv:2008.09298v2, Definition 3.31,
`Def_topology`, lines 1395--1397): $U \subseteq \mathcal{X}$ is open iff for any $x \in U$ there is
$r > 0$ such that for all $r' \in (0, r]$, if $\mathfrak{t}(x) - (r')^2 \in I$, then
$P^*(x; r') \subseteq U$. -/
def IsNaturalOpen (X : MetricFlow.{u}) (U : Set X.X) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ∀ r' ∈ Ioc 0 r, X.tf x - r' ^ 2 ∈ X.I → X.pStarBall x r' ⊆ U

/-- The natural topology on a metric flow $\mathcal{X}$
(Bamler, Invent. Math. 233 (2023), Definition 3.32 and Proposition 3.34, p. 1152;
arXiv:2008.09298v2, Definition 3.31 and Proposition 3.32, lines 1395--1410). -/
@[instance_reducible]
def naturalTopology (X : MetricFlow.{u}) : TopologicalSpace X.X where
  IsOpen := X.IsNaturalOpen
  isOpen_univ := fun _ _ => ⟨1, zero_lt_one, fun _ _ _ => subset_univ _⟩
  isOpen_inter := fun U V hU hV x hx => by
    obtain ⟨r₁, hr₁, hU₁⟩ := hU x hx.1
    obtain ⟨r₂, hr₂, hV₂⟩ := hV x hx.2
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r' hr' hI => subset_inter ?_ ?_⟩
    · exact hU₁ r' ⟨hr'.1, hr'.2.trans (min_le_left r₁ r₂)⟩ hI
    · exact hV₂ r' ⟨hr'.1, hr'.2.trans (min_le_right r₁ r₂)⟩ hI
  isOpen_sUnion := fun s hs x hx => by
    rcases mem_sUnion.mp hx with ⟨U, hUs, hxU⟩
    obtain ⟨r, hr, hU⟩ := hs U hUs x hxU
    exact ⟨r, hr, fun r' hr' hI => (hU r' hr' hI).trans (subset_sUnion_of_mem hUs)⟩

/-! ### Cartesian product of metric flows -/

/-- The fiber product point set
$\mathcal{X}^{12} := \bigsqcup_{t \in I} \mathcal{X}^1_t \times \mathcal{X}^2_t =
\{(x_1, x_2) \in \mathcal{X}^1 \times \mathcal{X}^2 \mid
\mathfrak{t}_1(x_1) = \mathfrak{t}_2(x_2)\}$
of two metric flows (Bamler, Invent. Math. 233 (2023), Definition 3.38, p. 1157;
arXiv:2008.09298v2, lines 1608--1613). -/
abbrev ProdPoint (X₁ X₂ : MetricFlow.{u}) : Type u :=
  {p : X₁.X × X₂.X // X₁.tf p.1 = X₂.tf p.2}

/-- The time-function on $\mathcal{X}^{12}$: $\mathfrak{t}(x_1, x_2) = \mathfrak{t}_1(x_1)$. -/
abbrev prodTf (X₁ X₂ : MetricFlow.{u}) (p : ProdPoint X₁ X₂) : ℝ :=
  X₁.tf p.1.1

/-- The time-$t$ slice of $\mathcal{X}^{12}$. -/
abbrev ProdSlice (X₁ X₂ : MetricFlow.{u}) (t : ℝ) : Type u :=
  MetricFlowSlice (ProdPoint X₁ X₂) (prodTf X₁ X₂) t

/-- Equivalence between the time-$t$ slice of $\mathcal{X}^{12}$ and the $L^2$ product
`WithLp 2 (X₁.Slice t × X₂.Slice t)`. -/
def prodSliceEquivWithLp (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    ProdSlice X₁ X₂ t ≃ WithLp 2 (X₁.Slice t × X₂.Slice t) where
  toFun p := WithLp.toLp 2 (⟨p.1.1.1, p.2⟩, ⟨p.1.1.2, p.1.2.symm.trans p.2⟩)
  invFun q :=
    ⟨⟨((WithLp.ofLp q).1.1, (WithLp.ofLp q).2.1),
      (WithLp.ofLp q).1.2.trans (WithLp.ofLp q).2.2.symm⟩, (WithLp.ofLp q).1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between the time-$t$ slice of $\mathcal{X}^{12}$ and `X₁.Slice t × X₂.Slice t`. -/
def prodSliceEquiv (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    ProdSlice X₁ X₂ t ≃ X₁.Slice t × X₂.Slice t :=
  (prodSliceEquivWithLp X₁ X₂ t).trans (WithLp.equiv 2 (X₁.Slice t × X₂.Slice t))

/-- The $L^2$ product metric space structure on `ProdSlice X₁ X₂ t`, induced via
`WithLp 2 (X₁.Slice t × X₂.Slice t)` so that
$(d^{12}_t((x_1, x_2), (y_1, y_2)))^2 = (d^1_t(x_1, y_1))^2 + (d^2_t(x_2, y_2))^2$
(Bamler, Invent. Math. 233 (2023), Definition 3.38, p. 1157; arXiv:2008.09298v2,
lines 1611--1612). -/
instance instMetricSpaceProdSlice (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    MetricSpace (ProdSlice X₁ X₂ t) :=
  MetricSpace.induced (prodSliceEquivWithLp X₁ X₂ t)
    (prodSliceEquivWithLp X₁ X₂ t).injective inferInstance

/-- The Euclidean product distance formula on `ProdSlice X₁ X₂ t`:
$d^{12}_t((x_1, x_2), (y_1, y_2)) = \sqrt{d^1_t(x_1, y_1)^2 + d^2_t(x_2, y_2)^2}$. -/
theorem prodSlice_dist_eq (X₁ X₂ : MetricFlow.{u}) (t : ℝ) (p q : ProdSlice X₁ X₂ t) :
    dist p q =
      Real.sqrt (dist (prodSliceEquiv X₁ X₂ t p).1 (prodSliceEquiv X₁ X₂ t q).1 ^ 2 +
        dist (prodSliceEquiv X₁ X₂ t p).2 (prodSliceEquiv X₁ X₂ t q).2 ^ 2) := by
  change dist (prodSliceEquivWithLp X₁ X₂ t p) (prodSliceEquivWithLp X₁ X₂ t q) = _
  rw [WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  norm_cast

/-- The squared Euclidean product distance formula on `ProdSlice X₁ X₂ t`:
$(d^{12}_t((x_1, x_2), (y_1, y_2)))^2 = d^1_t(x_1, y_1)^2 + d^2_t(x_2, y_2)^2$. -/
theorem prodSlice_dist_sq (X₁ X₂ : MetricFlow.{u}) (t : ℝ) (p q : ProdSlice X₁ X₂ t) :
    dist p q ^ 2 =
      dist (prodSliceEquiv X₁ X₂ t p).1 (prodSliceEquiv X₁ X₂ t q).1 ^ 2 +
        dist (prodSliceEquiv X₁ X₂ t p).2 (prodSliceEquiv X₁ X₂ t q).2 ^ 2 := by
  rw [prodSlice_dist_eq, Real.sq_sqrt (by positivity)]

instance instMeasurableSpaceProdSlice (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    MeasurableSpace (ProdSlice X₁ X₂ t) :=
  _root_.borel (ProdSlice X₁ X₂ t)

instance instBorelSpaceProdSlice (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    BorelSpace (ProdSlice X₁ X₂ t) :=
  ⟨rfl⟩

/-- `prodSliceEquiv` as a homeomorphism to `X₁.Slice t × X₂.Slice t`. -/
def prodSliceHomeomorph (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    ProdSlice X₁ X₂ t ≃ₜ X₁.Slice t × X₂.Slice t :=
  { toEquiv := prodSliceEquiv X₁ X₂ t
    continuous_toFun :=
      (WithLp.prod_continuous_ofLp 2 (X₁.Slice t) (X₂.Slice t)).comp continuous_induced_dom
    continuous_invFun :=
      continuous_induced_rng.mpr (WithLp.prod_continuous_toLp 2 (X₁.Slice t) (X₂.Slice t)) }

/-- `prodSliceEquiv` as a uniform equivalence to `WithLp 2 (X₁.Slice t × X₂.Slice t)`. -/
def prodSliceUniformEquivWithLp (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    ProdSlice X₁ X₂ t ≃ᵤ WithLp 2 (X₁.Slice t × X₂.Slice t) where
  toEquiv := prodSliceEquivWithLp X₁ X₂ t
  uniformContinuous_toFun := uniformContinuous_comap
  uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id

/-- `prodSliceEquiv` as a measurable equivalence to `X₁.Slice t × X₂.Slice t`. -/
def prodSliceMeasurableEquiv (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    ProdSlice X₁ X₂ t ≃ᵐ X₁.Slice t × X₂.Slice t where
  toEquiv := prodSliceEquiv X₁ X₂ t
  measurable_toFun := (prodSliceHomeomorph X₁ X₂ t).continuous_toFun.measurable
  measurable_invFun := (prodSliceHomeomorph X₁ X₂ t).continuous_invFun.measurable

instance instCompleteSpaceProdSlice (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    CompleteSpace (ProdSlice X₁ X₂ t) :=
  (prodSliceUniformEquivWithLp X₁ X₂ t).completeSpace_iff.mpr inferInstance

instance instSeparableSpaceProdSlice (X₁ X₂ : MetricFlow.{u}) (t : ℝ) :
    TopologicalSpace.SeparableSpace (ProdSlice X₁ X₂ t) := by
  have : SecondCountableTopology (ProdSlice X₁ X₂ t) :=
    (prodSliceHomeomorph X₁ X₂ t).isInducing.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- The product conjugate heat kernel
$\nu^{12}_{(x_1, x_2); s} := \nu^1_{x_1; s} \otimes \nu^2_{x_2; s}$ on `ProdSlice X₁ X₂ s`
(Bamler, Invent. Math. 233 (2023), Definition 3.38, p. 1157; arXiv:2008.09298v2, line 1610). -/
def prodNu (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I)
    (p : ProdPoint X₁ X₂) (s : ℝ) (hs : s ∈ X₁.I) (hst : s ≤ prodTf X₁ X₂ p) :
    ProbabilityMeasure (ProdSlice X₁ X₂ s) :=
  let μ₁ : Measure (X₁.Slice s) := X₁.nu p.1.1 s hs hst
  let μ₂ : Measure (X₂.Slice s) := X₂.nu p.1.2 s (hI ▸ hs) (hst.trans_eq p.2)
  let e := (prodSliceMeasurableEquiv X₁ X₂ s).symm
  ⟨(μ₁.prod μ₂).map e,
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

/-- Property (5) for the product conjugate heat kernel:
$\nu^{12}_{(x_1, x_2); \mathfrak{t}(x_1, x_2)} = \delta_{(x_1, x_2)}$. -/
theorem prodNu_self (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I) (p : ProdPoint X₁ X₂) :
    prodNu X₁ X₂ hI p (prodTf X₁ X₂ p) (X₁.tf_mem p.1.1) le_rfl =
      diracProba ⟨p, rfl⟩ := by
  let e := (prodSliceMeasurableEquiv X₁ X₂ (prodTf X₁ X₂ p)).symm
  ext S hS
  simp only [prodNu, ProbabilityMeasure.coe_mk, diracProba]
  have h₁ : (X₁.nu p.1.1 (prodTf X₁ X₂ p) (X₁.tf_mem p.1.1) le_rfl :
      Measure (X₁.Slice (prodTf X₁ X₂ p))) = Measure.dirac ⟨p.1.1, rfl⟩ :=
    congrArg Subtype.val (X₁.nu_self p.1.1)
  have h₂ : (X₂.nu p.1.2 (prodTf X₁ X₂ p) (hI ▸ X₁.tf_mem p.1.1) (le_of_eq p.2) :
      Measure (X₂.Slice (prodTf X₁ X₂ p))) = Measure.dirac ⟨p.1.2, p.2.symm⟩ :=
    congrArg Subtype.val
      (X₂.nu_eq_diracProba_of_tf_eq p.1.2 (prodTf X₁ X₂ p) (hI ▸ X₁.tf_mem p.1.1) p.2.symm)
  rw [h₁, h₂, Measure.dirac_prod_dirac, Measure.map_apply e.measurable hS,
    Measure.dirac_apply' _ (e.measurable hS), Measure.dirac_apply' _ hS]
  rfl

/-- Property (6) ($\Phi$-Lipschitz condition) for the Cartesian product $\mathcal{X}^{12}$ of two
metric flows (Bamler, Invent. Math. 233 (2023), Proposition 3.39, p. 1157; arXiv:2008.09298v2,
line 1619). -/
def ProdPhiLipschitz (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I) : Prop :=
  ∀ (s t : ℝ) (hs : s ∈ X₁.I) (_ht : t ∈ X₁.I) (hst : s < t) (T : ℝ), 0 ≤ T →
    ∀ u_s : ProdSlice X₁ X₂ s → ℝ,
      Measurable u_s →
      (∀ y : ProdSlice X₁ X₂ s, u_s y ∈ Icc (0 : ℝ) 1) →
      (0 < T → ∃ f_s : ProdSlice X₁ X₂ s → ℝ,
        LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s ∧
        u_s = bamlerErf ∘ f_s) →
      (∃ c : ℝ, ∀ x : ProdSlice X₁ X₂ t,
        (∫ y : ProdSlice X₁ X₂ s, u_s y
          ∂(prodNu X₁ X₂ hI x.1 s hs (hst.le.trans_eq x.2.symm) :
            Measure (ProdSlice X₁ X₂ s))) = c) ∨
      (∃ f_t : ProdSlice X₁ X₂ t → ℝ,
        LipschitzWith (Real.toNNReal ((t - s + T) ^ (-(1 : ℝ) / 2))) f_t ∧
        ∀ x : ProdSlice X₁ X₂ t,
          (∫ y : ProdSlice X₁ X₂ s, u_s y
            ∂(prodNu X₁ X₂ hI x.1 s hs (hst.le.trans_eq x.2.symm) :
              Measure (ProdSlice X₁ X₂ s))) =
            bamlerErf (f_t x))

/-- Property (7) (reproduction formula) for the Cartesian product $\mathcal{X}^{12}$ of two metric
flows (Bamler, Invent. Math. 233 (2023), Proposition 3.39, p. 1157; arXiv:2008.09298v2,
line 1619). -/
def ProdReproduction (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I) : Prop :=
  ∀ (t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ∈ X₁.I) (ht₂ : t₂ ∈ X₁.I) (_ht₃ : t₃ ∈ X₁.I)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) (x : ProdSlice X₁ X₂ t₃)
    (S : Set (ProdSlice X₁ X₂ t₁)),
    MeasurableSet S →
    ((prodNu X₁ X₂ hI x.1 t₁ ht₁ ((ht₁₂.trans ht₂₃).trans_eq x.2.symm) :
      Measure (ProdSlice X₁ X₂ t₁)) S) =
    ∫⁻ y : ProdSlice X₁ X₂ t₂,
      ((prodNu X₁ X₂ hI y.1 t₁ ht₁ (ht₁₂.trans_eq y.2.symm) :
        Measure (ProdSlice X₁ X₂ t₁)) S)
      ∂(prodNu X₁ X₂ hI x.1 t₂ ht₂ (ht₂₃.trans_eq x.2.symm) :
        Measure (ProdSlice X₁ X₂ t₂))

/-- Proof of Property (7) (`ProdReproduction`) for the Cartesian product $\mathcal{X}^{12}$ of any
two metric flows $\mathcal{X}^1, \mathcal{X}^2$ over the same time subset $I$ (Bamler, Invent. Math.
233 (2023), Proposition 3.39, p. 1157; arXiv:2008.09298v2, line 1619), via Fubini's theorem and
$\pi$-$\lambda$ induction on the product $\sigma$-algebra. -/
theorem prodReproduction (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I) :
    ProdReproduction X₁ X₂ hI := by
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃ ht₁₂ ht₂₃ x S hS
  let e₁ := prodSliceMeasurableEquiv X₁ X₂ t₁
  let e₂ := prodSliceMeasurableEquiv X₁ X₂ t₂
  let e₃ := prodSliceMeasurableEquiv X₁ X₂ t₃
  have hS' : MeasurableSet (e₁.symm ⁻¹' S) := e₁.symm.measurable hS
  let x₁ : X₁.Slice t₃ := (e₃ x).1
  let x₂ : X₂.Slice t₃ := (e₃ x).2
  let μ₁ : Measure (X₁.Slice t₂) := X₁.nu x₁.1 t₂ ht₂ (ht₂₃.trans_eq x₁.2.symm)
  let μ₂ : Measure (X₂.Slice t₂) := X₂.nu x₂.1 t₂ (hI ▸ ht₂) (ht₂₃.trans_eq x₂.2.symm)
  let ν₁ : Measure (X₁.Slice t₁) :=
    X₁.nu x₁.1 t₁ ht₁ ((ht₁₂.trans ht₂₃).trans_eq x₁.2.symm)
  let ν₂ : Measure (X₂.Slice t₁) :=
    X₂.nu x₂.1 t₁ (hI ▸ ht₁) ((ht₁₂.trans ht₂₃).trans_eq x₂.2.symm)
  let κ : X₁.Slice t₂ × X₂.Slice t₂ → Measure (X₁.Slice t₁ × X₂.Slice t₁) :=
    fun y =>
      (X₁.nu y.1.1 t₁ ht₁ (ht₁₂.trans_eq y.1.2.symm) : Measure (X₁.Slice t₁)).prod
        (X₂.nu y.2.1 t₁ (hI ▸ ht₁) (ht₁₂.trans_eq y.2.2.symm) : Measure (X₂.Slice t₁))
  have hκ_meas : Measurable κ := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_prod.symm isPiSystem_prod ?_
    rintro _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩
    simp only [κ, Measure.prod_prod]
    have hm₁ : Measurable (fun y : X₁.Slice t₂ × X₂.Slice t₂ =>
        (X₁.nu y.1.1 t₁ ht₁ (ht₁₂.trans_eq y.1.2.symm) : Measure (X₁.Slice t₁)) S₁) :=
      (X₁.measurable_nu_apply t₁ t₂ ht₁ ht₂ ht₁₂ S₁ hS₁).comp measurable_fst
    have hm₂ : Measurable (fun y : X₁.Slice t₂ × X₂.Slice t₂ =>
        (X₂.nu y.2.1 t₁ (hI ▸ ht₁) (ht₁₂.trans_eq y.2.2.symm) : Measure (X₂.Slice t₁)) S₂) :=
      (X₂.measurable_nu_apply t₁ t₂ (hI ▸ ht₁) (hI ▸ ht₂) ht₁₂ S₂ hS₂).comp measurable_snd
    exact hm₁.mul hm₂
  have hbind : (μ₁.prod μ₂).bind κ = ν₁.prod ν₂ := by
    refine (Measure.ext_prod fun {S₁ S₂} hS₁ hS₂ => ?_).symm
    rw [Measure.bind_apply (hS₁.prod hS₂) hκ_meas.aemeasurable, Measure.prod_prod]
    simp only [κ, Measure.prod_prod]
    have hm₁ := X₁.measurable_nu_apply t₁ t₂ ht₁ ht₂ ht₁₂ S₁ hS₁
    have hm₂ := X₂.measurable_nu_apply t₁ t₂ (hI ▸ ht₁) (hI ▸ ht₂) ht₁₂ S₂ hS₂
    rw [lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable]
    rw [← X₁.reproduction t₁ t₂ t₃ ht₁ ht₂ ht₃ ht₁₂ ht₂₃ x₁ S₁ hS₁]
    rw [← X₂.reproduction t₁ t₂ t₃ (hI ▸ ht₁) (hI ▸ ht₂) (hI ▸ ht₃) ht₁₂ ht₂₃ x₂ S₂ hS₂]
  simp only [prodNu, ProbabilityMeasure.coe_mk]
  rw [Measure.map_apply e₁.symm.measurable hS, e₂.symm.measurableEmbedding.lintegral_map]
  have hcongr :
      (∫⁻ a : X₁.Slice t₂ × X₂.Slice t₂,
        (((X₁.nu (e₂.symm a).1.1.1 t₁ ht₁ (ht₁₂.trans_eq (e₂.symm a).2.symm) :
            Measure (X₁.Slice t₁)).prod
          (X₂.nu (e₂.symm a).1.1.2 t₁ (hI ▸ ht₁)
            ((ht₁₂.trans_eq (e₂.symm a).2.symm).trans_eq (e₂.symm a).1.2) :
            Measure (X₂.Slice t₁))).map e₁.symm) S
        ∂(μ₁.prod μ₂)) =
      ∫⁻ a : X₁.Slice t₂ × X₂.Slice t₂, κ a (e₁.symm ⁻¹' S) ∂(μ₁.prod μ₂) := by
    congr 1
    ext a
    exact Measure.map_apply e₁.symm.measurable hS
  change (ν₁.prod ν₂) (e₁.symm ⁻¹' S) =
    ∫⁻ a : X₁.Slice t₂ × X₂.Slice t₂,
      (((X₁.nu (e₂.symm a).1.1.1 t₁ ht₁ (ht₁₂.trans_eq (e₂.symm a).2.symm) :
          Measure (X₁.Slice t₁)).prod
        (X₂.nu (e₂.symm a).1.1.2 t₁ (hI ▸ ht₁)
          ((ht₁₂.trans_eq (e₂.symm a).2.symm).trans_eq (e₂.symm a).1.2) :
          Measure (X₂.Slice t₁))).map e₁.symm) S
      ∂(μ₁.prod μ₂)
  rw [hcongr, ← Measure.bind_apply hS' hκ_meas.aemeasurable, hbind]

/-- The Cartesian product $\mathcal{X}^{12}$ of two metric flows $\mathcal{X}^1, \mathcal{X}^2$
over the same subset $I \subseteq \mathbb{R}$, equipped with the $L^2$ Euclidean product metric
$d^{12}_t((x_1, x_2), (y_1, y_2)) = \sqrt{d^1_t(x_1, y_1)^2 + d^2_t(x_2, y_2)^2}$ and product
conjugate heat kernels $\nu^{12}_{(x_1, x_2); s} = \nu^1_{x_1; s} \otimes \nu^2_{x_2; s}$
(Bamler, Invent. Math. 233 (2023), Definition 3.38 and Proposition 3.39, p. 1157;
arXiv:2008.09298v2, lines 1608--1619). Property (5) (`prodNu_self`) and Property (7)
(`prodReproduction`) are proved unconditionally; Property (6) (`ProdPhiLipschitz`) is taken as an
explicit hypothesis `hphi` because it does not hold unconditionally for arbitrary discrete time
sets $I \subseteq \mathbb{R}$ (see the formalized counterexample `counterexampleFlow`,
`not_counterexampleFlow_prodPhiLipschitz`, and `not_forall_prodPhiLipschitz` over $I = \{0, 1\}$ in
`DGExt.Geometry.Flow.RicciFlow.MetricFlow.Basic`). -/
def prod (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I)
    (hphi : ProdPhiLipschitz X₁ X₂ hI) : MetricFlow.{u} where
  I := X₁.I
  X := ProdPoint X₁ X₂
  tf := prodTf X₁ X₂
  tf_mem := fun p => X₁.tf_mem p.1.1
  metric := instMetricSpaceProdSlice X₁ X₂
  measurable := instMeasurableSpaceProdSlice X₁ X₂
  borel := instBorelSpaceProdSlice X₁ X₂
  complete := instCompleteSpaceProdSlice X₁ X₂
  separable := instSeparableSpaceProdSlice X₁ X₂
  nu := prodNu X₁ X₂ hI
  nu_self := prodNu_self X₁ X₂ hI
  phi_lipschitz := hphi
  reproduction := prodReproduction X₁ X₂ hI

/-- Over any subsingleton time domain $I \subseteq \mathbb{R}$ (where no strict pair $s < t$ exists
in $I$), Property (6) (`ProdPhiLipschitz`) holds unconditionally for any two metric flows over
$I$. -/
theorem prodPhiLipschitz_of_subsingleton_I (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I)
    (hsub : X₁.I.Subsingleton) :
    ProdPhiLipschitz X₁ X₂ hI := by
  intro s t hs ht hst
  exact False.elim (hst.ne (hsub hs ht))

/-- Unconditional Cartesian product of two metric flows over a subsingleton time domain
$I \subseteq \mathbb{R}$. -/
def prodOfSubsingletonI (X₁ X₂ : MetricFlow.{u}) (hI : X₁.I = X₂.I)
    (hsub : X₁.I.Subsingleton) : MetricFlow.{u} :=
  X₁.prod X₂ hI (prodPhiLipschitz_of_subsingleton_I X₁ X₂ hI hsub)

end MetricFlow

/-! ### Static metric flows, metric solitons, and static cones -/

/-- A static model $(M, d, (\nu'_{x; t}))$ and identification map $\phi : \mathcal{X} \to M$ for a
metric flow $\mathcal{X}$ over an interval $I \subseteq \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), Definition 3.40, eq. (3.12), p. 1157; arXiv:2008.09298v2,
eq. `eq_Def_static_model`, lines 1631--1642). -/
structure StaticModel (X : MetricFlow.{u}) where
  /-- The model metric space type. -/
  M : Type u
  /-- The metric $d$ on $M$. -/
  metric : MetricSpace M
  /-- The Borel $\sigma$-algebra on $M$. -/
  measurable : MeasurableSpace M
  /-- The measurable space on $M$ is the Borel $\sigma$-algebra of $d$. -/
  borel : @BorelSpace M metric.toUniformSpace.toTopologicalSpace measurable
  /-- The family of probability measures $\nu'_{x; \tau} \in \mathcal{P}(M)$, totalized over
  all $\tau \in \mathbb{R}$ and constrained by `map_nu` on the active time-lag domain
  $\tau = t - s \ge 0$ for $s, t \in I$ with $s \le t$ (satisfying
  $I \cap (\tau + I) \neq \emptyset$, as in eq. (3.12) of Invent. Math. 233 (2023),
  Definition 3.40, p. 1157). -/
  nu' : M → ℝ → @ProbabilityMeasure M measurable
  /-- The identification map $\phi : \mathcal{X} \to M$. -/
  phi : X.X → M
  /-- The time domain $I$ is an interval (`OrdConnected`). -/
  ordConnected_I : Set.OrdConnected X.I
  /-- (1) For every $t \in I$, $\phi_t : (\mathcal{X}_t, d_t) \to (M, d)$ is a metric isometry
  (distance-preserving bijection). -/
  slice_isometry : ∀ t ∈ X.I,
    @Isometry (X.Slice t) M (X.metric t).toPseudoMetricSpace.toPseudoEMetricSpace
      metric.toPseudoMetricSpace.toPseudoEMetricSpace (fun x : X.Slice t => phi x.1) ∧
    Function.Surjective (fun x : X.Slice t => phi x.1)
  /-- (2) For every $t \in I$, $x \in \mathcal{X}_t$, and $s \in I$ with $s \le t$,
  $(\phi_s)_* \nu_{x; s} = \nu'_{\phi_t(x); t - s} \in \mathcal{P}(M)$. -/
  map_nu : ∀ (s t : ℝ) (hs : s ∈ X.I) (_ht : t ∈ X.I) (hst : s ≤ t) (x : X.Slice t),
    ((X.nu x.1 s hs (hst.trans_eq x.2.symm) : Measure (X.Slice s)).map
      (fun y : X.Slice s => phi y.1)) =
      ((nu' (phi x.1) (t - s) : @ProbabilityMeasure M measurable) : @Measure M measurable)

/-- A metric flow $\mathcal{X}$ over an interval $I \subseteq \mathbb{R}$ is static if it has a
static model (Bamler, Invent. Math. 233 (2023), Definition 3.40, p. 1157; arXiv:2008.09298v2,
lines 1631--1642). -/
def IsStaticMetricFlow (X : MetricFlow.{u}) : Prop :=
  Nonempty (StaticModel X)

/-- A metric soliton model $(M, d, \mu_{\mathrm{model}}, (\nu'_{x; \tau}))$ and identification map
$\phi : \mathcal{X} \to M$ for a metric flow $\mathcal{X}$ over an interval $I \subseteq \mathbb{R}$
with $\sup I = 0$, $0 \notin I$ and potential conjugate heat flow $(\mu_t)_{t \in I}$
(Bamler, Invent. Math. 233 (2023), Definition 3.42, pp. 1157--1158; arXiv:2008.09298v2,
Definition 3.57, `Def_metric_soliton`, lines 1652--1661; BamStructure Theorem 2.18,
arXiv:2009.03243v2, lines 746--765).

Source sign/domain corrections documented here:
1. In Condition (1), we use the published scaling $\sqrt{|t|} d = \sqrt{-t} d$
   (Invent. Math. 233 (2023), Definition 3.42(1), p. 1158; see also BamStructure Theorem 2.18(a),
   arXiv:2009.03243v2, line 757), which corrects the typo $\sqrt{t} d$ at line 1657 of
   arXiv:2008.09298v2 (where $t < 0$ for all $t \in I$ since $\sup I = 0$ and $0 \notin I$).
2. In Condition (2), Bamler writes $(\phi_s)_* \nu_{x; s} = \nu'_{\phi_t(x); \log(s / t)}$ for
   $s, t \in I$ with $s \le t < 0$ (arXiv:2008.09298v2, line 1658; Invent. Math. 233 (2023),
   Definition 3.42(2), p. 1158). Since $s \le t < 0$, we have $s / t = |s| / |t| \ge 1$ and thus
   the logarithmic time lag satisfies $\tau := \log(s / t) \ge 0$, which is inconsistent with the
   tuple display $(\nu'_{x; t})_{x \in X; t \le 0}$ at line 1654 of arXiv:2008.09298v2. In the
   companion paper BamStructure Theorem 2.18 (arXiv:2009.03243v2, lines 762--764), Bamler
   explicitly corrects the tuple index domain to $(\nu'_{x; \tau})_{x \in X, \tau \ge 0}$,
   confirming that $\log(s / t) \ge 0$ in Condition (2) is the intended formula (matching the
   non-negative time lag $t - s \ge 0$ of `StaticModel` under the logarithmic time change
   $-\log(-t)$). As in `StaticModel` and `StaticConeModel`, `nu'` is typed as a total function
   `M → ℝ → @ProbabilityMeasure M measurable` to avoid carrying proof arguments `0 ≤ τ` at call
   sites, with `map_nu` constraining `nu'` on the active domain $\tau = \log(s / t) \ge 0$. -/
structure MetricSolitonModel (X : MetricFlow.{u})
    (μ : ∀ t : ℝ, t ∈ X.I → ProbabilityMeasure (X.Slice t)) where
  /-- The model space $M$. -/
  M : Type u
  /-- The metric $d$ on $M$. -/
  metric : MetricSpace M
  /-- The Borel $\sigma$-algebra on $M$. -/
  measurable : MeasurableSpace M
  /-- The measurable space on $M$ is the Borel $\sigma$-algebra of $d$. -/
  borel : @BorelSpace M metric.toUniformSpace.toTopologicalSpace measurable
  /-- Completeness of $(M, d)$ as a metric measure space (Section 2.3, p. 1131). -/
  complete : @CompleteSpace M metric.toUniformSpace
  /-- Separability of $(M, d)$ as a metric measure space (Section 2.3, p. 1131). -/
  separable : @TopologicalSpace.SeparableSpace M metric.toUniformSpace.toTopologicalSpace
  /-- The model probability measure $\mu \in \mathcal{P}(M)$. -/
  mu : @ProbabilityMeasure M measurable
  /-- The family of probability measures $(\nu'_{x; \tau})$ on $M$, totalized over
  $\tau \in \mathbb{R}$ and constrained by `map_nu` at $\tau = \log(s / t) \ge 0$ for
  $s \le t < 0$ in $I$ (matching $(\nu'_{x; \tau})_{x \in X, \tau \ge 0}$ in BamStructure
  Theorem 2.18, arXiv:2009.03243v2, lines 762--764, which corrects the header typo $t \le 0$ in
  BamCompact Definition 3.42 / arXiv Definition 3.57, line 1654). -/
  nu' : M → ℝ → @ProbabilityMeasure M measurable
  /-- The identification map $\phi : \mathcal{X} \to M$. -/
  phi : X.X → M
  /-- $I$ is nonempty. -/
  nonempty_I : X.I.Nonempty
  /-- $I$ is an interval (`OrdConnected`). -/
  ordConnected_I : Set.OrdConnected X.I
  /-- $\sup I = 0$, expressed as `IsLUB X.I 0`. -/
  lub_I : IsLUB X.I 0
  /-- $0 \notin I$, so $t < 0$ for all $t \in I$. -/
  zero_not_mem_I : (0 : ℝ) ∉ X.I
  /-- The potential flow $(\mu_t)_{t \in I}$ is a conjugate heat flow on $\mathcal{X}$. -/
  isConjHeatFlow : X.IsConjHeatFlow X.I μ
  /-- (1a) For any $t \in I$, $\phi_t : (\mathcal{X}_t, d_t) \to (M, \sqrt{|t|} d)$ is a metric
  isometry: $d_t(x, y) = \sqrt{-t} \cdot d(\phi_t(x), \phi_t(y))$ for all
  $x, y \in \mathcal{X}_t$. -/
  slice_dist_eq : ∀ (t : ℝ) (_ht : t ∈ X.I) (x y : X.Slice t),
    dist x y = Real.sqrt (-t) * @dist M metric.toDist (phi x.1) (phi y.1)
  /-- (1b) For any $t \in I$, $\phi_t : \mathcal{X}_t \to M$ is surjective (hence bijective). -/
  slice_surjective : ∀ t ∈ X.I, Function.Surjective (fun x : X.Slice t => phi x.1)
  /-- (1c) For any $t \in I$, $(\phi_t)_* \mu_t = \mu$. -/
  map_mu : ∀ (t : ℝ) (ht : t ∈ X.I),
    ((μ t ht : Measure (X.Slice t)).map (fun x : X.Slice t => phi x.1)) =
      (mu : @Measure M measurable)
  /-- (2) For any $t \in I$, $x \in \mathcal{X}_t$, and $s \in I$ with $s \le t$ (so $s \le t < 0$
  and $\log(s / t) \ge 0$), $(\phi_s)_* \nu_{x; s} = \nu'_{\phi_t(x); \log(s / t)}$. -/
  map_nu : ∀ (s t : ℝ) (hs : s ∈ X.I) (_ht : t ∈ X.I) (hst : s ≤ t) (x : X.Slice t),
    ((X.nu x.1 s hs (hst.trans_eq x.2.symm) : Measure (X.Slice s)).map
      (fun y : X.Slice s => phi y.1)) =
      ((nu' (phi x.1) (Real.log (s / t)) : @ProbabilityMeasure M measurable) :
        @Measure M measurable)

/-- A pair $(\mathcal{X}, (\mu_t)_{t \in I})$ is a metric soliton if it has a
`MetricSolitonModel` (Bamler, Invent. Math. 233 (2023), Definition 3.42, pp. 1157--1158;
arXiv:2008.09298v2, Definition 3.57, `Def_metric_soliton`, lines 1652--1661). -/
def IsMetricSoliton (X : MetricFlow.{u})
    (μ : ∀ t : ℝ, t ∈ X.I → ProbabilityMeasure (X.Slice t)) : Prop :=
  Nonempty (MetricSolitonModel X μ)

/-- A static cone model for a metric flow $\mathcal{X}$ over an interval $I \subseteq \mathbb{R}$
with $\sup I = 0$, $0 \notin I$ (Bamler, Invent. Math. 233 (2023), Definition 3.46, p. 1159;
arXiv:2008.09298v2, lines 1715--1723): a static model whose model space is a metric cone
`Metric.EuclideanCone Y` over a metric space $(Y, d_Y)$ with vertex $x_0 = \mathrm{tip}$ and radial
dilation $\psi_\lambda = \mathrm{EuclideanCone.dilate}\,\lambda$ satisfying
$(\psi_\lambda)_* \nu'_{x; t} = \nu'_{\psi_\lambda(x); \lambda^2 t}$ for all $\lambda \in (0, 1]$.
Reuses `Metric.EuclideanCone`, `Metric.EuclideanCone.tip`, and `Metric.EuclideanCone.dilate` from
DGprod (`DifferentialGeometry.Geometry.Metric.EuclideanCone`). -/
structure StaticConeModel (X : MetricFlow.{u}) where
  /-- The link metric space $X'$ of the metric cone. -/
  Y : Type u
  /-- The metric $d_{X'}$ on $X'$. -/
  metricY : MetricSpace Y
  /-- The Borel $\sigma$-algebra on the metric cone `Metric.EuclideanCone Y`. -/
  measurable : MeasurableSpace (Metric.EuclideanCone Y)
  /-- The measurable space on `Metric.EuclideanCone Y` is the Borel $\sigma$-algebra of the cone
  metric. -/
  borel :
    @BorelSpace (Metric.EuclideanCone Y)
      (@Metric.EuclideanCone.instMetricSpace Y metricY).toUniformSpace.toTopologicalSpace
      measurable
  /-- The family of probability measures $(\nu'_{x; t})$ on `Metric.EuclideanCone Y`. -/
  nu' : Metric.EuclideanCone Y → ℝ → @ProbabilityMeasure (Metric.EuclideanCone Y) measurable
  /-- The identification map $\phi : \mathcal{X} \to \mathrm{EuclideanCone}(Y)$. -/
  phi : X.X → Metric.EuclideanCone Y
  /-- $I$ is nonempty. -/
  nonempty_I : X.I.Nonempty
  /-- $I$ is an interval (`OrdConnected`). -/
  ordConnected_I : Set.OrdConnected X.I
  /-- $\sup I = 0$, expressed as `IsLUB X.I 0`. -/
  lub_I : IsLUB X.I 0
  /-- $0 \notin I$. -/
  zero_not_mem_I : (0 : ℝ) ∉ X.I
  /-- (1) For every $t \in I$, $\phi_t : (\mathcal{X}_t, d_t) \to \mathrm{EuclideanCone}(Y)$ is a
  metric isometry (distance-preserving bijection). -/
  slice_isometry : ∀ t ∈ X.I,
    @Isometry (X.Slice t) (Metric.EuclideanCone Y)
      (X.metric t).toPseudoMetricSpace.toPseudoEMetricSpace
      (@Metric.EuclideanCone.instMetricSpace Y metricY).toPseudoMetricSpace.toPseudoEMetricSpace
      (fun x : X.Slice t => phi x.1) ∧
    Function.Surjective (fun x : X.Slice t => phi x.1)
  /-- (2) Static model kernel compatibility: $(\phi_s)_* \nu_{x; s} = \nu'_{\phi_t(x); t - s}$. -/
  map_nu : ∀ (s t : ℝ) (hs : s ∈ X.I) (_ht : t ∈ X.I) (hst : s ≤ t) (x : X.Slice t),
    ((X.nu x.1 s hs (hst.trans_eq x.2.symm) : Measure (X.Slice s)).map
      (fun y : X.Slice s => phi y.1)) =
      ((nu' (phi x.1) (t - s) :
          @ProbabilityMeasure (Metric.EuclideanCone Y) measurable) :
        @Measure (Metric.EuclideanCone Y) measurable)
  /-- Cone dilation equivariance (eq. (3.13), p. 1159; arXiv eq. `eq_psi_lambda_nu_p`, line 1720):
  for any $\lambda \in (0, 1]$, $x \in \mathrm{EuclideanCone}(Y)$, and $t \in \mathbb{R}$ with
  $I \cap (t + I) \neq \emptyset$,
  $(\psi_\lambda)_* \nu'_{x; t} = \nu'_{\psi_\lambda(x); \lambda^2 t}$. -/
  dilate_nu' :
    ∀ (lam : ℝ) (hlam : lam ∈ Ioc (0 : ℝ) 1) (x : Metric.EuclideanCone Y) (t : ℝ),
      (∃ s ∈ X.I, t + s ∈ X.I) →
      (((nu' x t : @ProbabilityMeasure (Metric.EuclideanCone Y) measurable) :
          @Measure (Metric.EuclideanCone Y) measurable).map
        (Metric.EuclideanCone.dilate ⟨lam, hlam.1.le⟩)) =
        ((nu' (Metric.EuclideanCone.dilate ⟨lam, hlam.1.le⟩ x) (lam ^ 2 * t) :
            @ProbabilityMeasure (Metric.EuclideanCone Y) measurable) :
          @Measure (Metric.EuclideanCone Y) measurable)

/-- The underlying `StaticModel` of a `StaticConeModel`. -/
def StaticConeModel.toStaticModel {X : MetricFlow.{u}} (C : StaticConeModel X) :
    StaticModel X where
  M := Metric.EuclideanCone C.Y
  metric := @Metric.EuclideanCone.instMetricSpace C.Y C.metricY
  measurable := C.measurable
  borel := C.borel
  nu' := C.nu'
  phi := C.phi
  ordConnected_I := C.ordConnected_I
  slice_isometry := C.slice_isometry
  map_nu := C.map_nu

/-- The vertex $x_0 = \mathrm{tip}$ of a `StaticConeModel`
(Bamler, Invent. Math. 233 (2023), Definition 3.46, p. 1159; arXiv:2008.09298v2, line 1722). -/
def StaticConeModel.vertex {X : MetricFlow.{u}} (C : StaticConeModel X) :
    Metric.EuclideanCone C.Y :=
  Metric.EuclideanCone.tip

/-- A metric flow $\mathcal{X}$ over an interval $I \subseteq \mathbb{R}$ with $\sup I = 0$,
$0 \notin I$ is a static cone if it has a `StaticConeModel`
(Bamler, Invent. Math. 233 (2023), Definition 3.46, p. 1159; arXiv:2008.09298v2,
lines 1715--1723). -/
def IsStaticCone (X : MetricFlow.{u}) : Prop :=
  Nonempty (StaticConeModel X)

end DifferentialGeometry.RicciFlow
