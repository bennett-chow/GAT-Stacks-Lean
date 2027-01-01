module

public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Defs
public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Basic
public import DGExt.Analysis.Measure.Wasserstein.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Metric flow pairs, correspondences, $\mathbb{F}$-distance, convergence, and tangent flows

This file formalizes Sections 5 and 6 (`\section{The space of metric flow pairs}` and
`\section{Convergence within a correspondence}`) of R. H. Bamler,
*Compactness theory of the space of Super Ricci flows*, Invent. Math. 233 (2023), 1121--1277
(arXiv:2008.09298v2, lines 2852--4166):

* `IsCoupling`, `prodCoupling`, `diagCoupling`: couplings between Borel probability measures on
  complete separable metric spaces (Section 2.1, p. 1129; arXiv lines 361--363).
* `MetricFlowPair`: a metric flow pair $(\mathcal{X}, (\mu_t)_{t \in I'})$ over $I \subseteq
  \mathbb{R}$ with $I' \subseteq I$, $|I \setminus I'| = 0$, and $\operatorname{supp} \mu_t =
  \mathcal{X}_t$ for all $t \in I'$ (Definition 5.1, p. 1179; arXiv `Def_metric_flow_pair`,
  lines 2865--2877), together with restriction, almost-always isometries, and pointed pairs in
  $\mathbb{F}_I^{J,*}$ (Definition 5.2, lines 2882--2888).
* `Correspondence`, `BinaryCorrespondence`, `SeqCorrespondence`: an indexed correspondence
  $\mathfrak{C} = ((Z_t, d^Z_t)_{t \in I''},
  (\varphi^i_t)_{t \in I^{\prime\prime, i}, i \in \mathcal{I}})$ of isometric embeddings into
  complete separable metric spaces $(Z_t, d^Z_t)$ (Definition 5.4, p. 1180; arXiv lines 2901--2918).
* `IsDistFWithinBound`, `distFWithin`, `distFWithinPair`, `distF`, `distF₀`: the
  $\mathbb{F}$-distance within a correspondence $d_{\mathbb{F}}^{\mathfrak{C}, J}$ and the
  $\mathbb{F}$-distance $d_{\mathbb{F}}^J$ (Definitions 5.6 and 5.8, pp. 1180--1181; arXiv
  `Def_IF_dist_within_CF` and `Def_IF_dist`, lines 2929--2966), together with reflexivity and
  monotonicity sanity lemmas.
* `FConvergesWithin`, `FConvergesOnCompactIntervalsWithin`: $\mathbb{F}$-convergence of metric
  flow pairs within a correspondence $\mathfrak{C}$ (uniform over $J$, and on compact time
  intervals; Definition 6.2, p. 1192; arXiv `Def_IF_conv_within_CF`, lines 3484--3504).
* `ConjHeatFlowConvergesWithin`, `ConjHeatFlowConvergesOnCompactIntervalsWithin`,
  `PointConvergesWithin`, `PointStrictlyConvergesWithin`: convergence of conjugate heat flows and
  points $x_i \xrightarrow{\mathfrak{C}, J} x_\infty$ within a correspondence (Definitions 6.13,
  6.17, 6.19, pp. 1195--1196; arXiv `Def_CHF_convergence_within_CF`,
  `Def_convergence_PP_measure`, `Def_convergence_CHF_within_CF_strict`, lines 3612--3686).
* `MetricFlow.parabolicRescale`, `MetricFlowPair.parabolicRescale`, `IsTangentFlow`,
  `IsTangentFlowAtInfty`, `MetricFlowPair.IsMetricSoliton`: parabolic rescaling
  $\mathcal{X}^{-t_0, \lambda}$ by $\lambda > 0$ about base time $t_0$, tangent flows at $x_0$ and
  at infinity (Definition 6.57, p. 1207; arXiv `Def_tangent_cone`, lines 4126--4135), and metric
  soliton flow pairs (Definition 3.42 / arXiv Definition 3.57, lines 1652--1664).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow

universe u

/-! ### Couplings between probability measures -/

/-- A coupling $q \in \mathcal{P}(X_1 \times X_2)$ between two probability measures
$\mu_1 \in \mathcal{P}(X_1)$ and $\mu_2 \in \mathcal{P}(X_2)$ (Bamler, Invent. Math. 233 (2023),
Section 2.1, p. 1129; arXiv:2008.09298v2, lines 361--362): the marginals of $q$ onto the first and
second factors are $\mu_1$ and $\mu_2$. -/
structure IsCoupling {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : ProbabilityMeasure X₁) (μ₂ : ProbabilityMeasure X₂)
    (q : ProbabilityMeasure (X₁ × X₂)) : Prop where
  /-- The first marginal of $q$ is $\mu_1$. -/
  map_fst : (q : Measure (X₁ × X₂)).map Prod.fst = (μ₁ : Measure X₁)
  /-- The second marginal of $q$ is $\mu_2$. -/
  map_snd : (q : Measure (X₁ × X₂)).map Prod.snd = (μ₂ : Measure X₂)

/-- The product coupling $\mu_1 \otimes \mu_2 \in \mathcal{P}(X_1 \times X_2)$ between
$\mu_1 \in \mathcal{P}(X_1)$ and $\mu_2 \in \mathcal{P}(X_2)$ (arXiv:2008.09298v2, line 362). -/
def prodCoupling {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : ProbabilityMeasure X₁) (μ₂ : ProbabilityMeasure X₂) :
    ProbabilityMeasure (X₁ × X₂) :=
  ⟨(μ₁ : Measure X₁).prod (μ₂ : Measure X₂), inferInstance⟩

/-- Sanity lemma: the product probability measure $\mu_1 \otimes \mu_2$ is a coupling between
$\mu_1$ and $\mu_2$. -/
theorem isCoupling_prodCoupling {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : ProbabilityMeasure X₁) (μ₂ : ProbabilityMeasure X₂) :
    IsCoupling μ₁ μ₂ (prodCoupling μ₁ μ₂) where
  map_fst := Measure.fst_prod
  map_snd := Measure.snd_prod

/-- Pushforward of a `ProbabilityMeasure` along a measurable map. -/
def mapProba {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (f : X → Y) (hf : Measurable f) :
    ProbabilityMeasure Y :=
  ⟨(μ : Measure X).map f,
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

/-- Pushforward of a full-support measure along a homeomorphism has full support. -/
theorem support_map_homeomorph_eq_univ {X Y : Type*}
    [tX : TopologicalSpace X] [mX : MeasurableSpace X] [bX : BorelSpace X]
    [tY : TopologicalSpace Y] [mY : MeasurableSpace Y] [bY : BorelSpace Y]
    (μ : Measure X) (hμ : μ.support = univ) (e : X ≃ₜ Y) :
    (μ.map e).support = univ := by
  ext y
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hUV, hV_open, hyV⟩ := mem_nhds_iff.mp hU
  have hx : e.symm y ∈ μ.support := by rw [hμ]; trivial
  have hpos : 0 < μ (e ⁻¹' V) :=
    (Measure.mem_support_iff_forall (e.symm y)).mp hx (e ⁻¹' V)
      ((hV_open.preimage e.continuous).mem_nhds (by simpa using hyV))
  calc 0 < μ (e ⁻¹' V) := hpos
    _ = (μ.map e) V := (Measure.map_apply e.continuous.measurable hV_open.measurableSet).symm
    _ ≤ (μ.map e) U := measure_mono hUV

/-- The diagonal coupling $(\mathrm{id}, \mathrm{id})_* \mu \in \mathcal{P}(X \times X)$ between a
probability measure $\mu \in \mathcal{P}(X)$ and itself. -/
def diagCoupling {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (X × X) :=
  mapProba μ (fun x : X => (x, x)) (measurable_id.prodMk measurable_id)

/-- Sanity lemma: the diagonal pushforward `diagCoupling μ` is a coupling between $\mu$ and
itself. -/
theorem isCoupling_diagCoupling {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) :
    IsCoupling μ μ (diagCoupling μ) := by
  have hmeas : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨?_, ?_⟩
  · change ((μ : Measure X).map (fun x : X => (x, x))).map Prod.fst = (μ : Measure X)
    rw [Measure.map_map measurable_fst hmeas]
    exact Measure.map_id
  · change ((μ : Measure X).map (fun x : X => (x, x))).map Prod.snd = (μ : Measure X)
    rw [Measure.map_map measurable_snd hmeas]
    exact Measure.map_id

/-- The complement of the diagonal `{p : X × X | p.1 = p.2}` has measure zero under
`diagCoupling μ`. -/
theorem diagCoupling_compl_diagonal_eq_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ProbabilityMeasure X) :
    (diagCoupling μ : Measure (X × X)) (diagonal X)ᶜ = 0 := by
  have hmeas : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  have hdiag : MeasurableSet (diagonal X)ᶜ := isClosed_diagonal.measurableSet.compl
  change ((μ : Measure X).map (fun x : X => (x, x))) (diagonal X)ᶜ = 0
  rw [Measure.map_apply hmeas hdiag]
  have hpre : (fun x : X => (x, x)) ⁻¹' (diagonal X)ᶜ = ∅ := by
    ext x
    simp [diagonal]
  rw [hpre, measure_empty]

/-! ### Metric flow pairs (BamCompact §5.1, Definitions 5.1--5.2) -/

/-- A metric flow pair $(\mathcal{X}, (\mu_t)_{t \in I'})$ over $I \subseteq \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), Definition 5.1, p. 1179; arXiv:2008.09298v2,
Definition 5.1, `Def_metric_flow_pair`, lines 2865--2877):
(1) $I' := \mathcal{X}.I \subseteq I$ with $|I \setminus I'| = 0$;
(2) $\mathcal{X}$ is a metric flow over $I'$;
(3) $(\mu_t)_{t \in I'}$ is a conjugate heat flow on $\mathcal{X}$ with
$\operatorname{supp} \mu_t = \mathcal{X}_t$ for all $t \in I'$. -/
structure MetricFlowPair where
  /-- The ambient time domain $I \subseteq \mathbb{R}$. -/
  I : Set ℝ
  /-- (2) The underlying metric flow $\mathcal{X}$ over $I' := \mathcal{X}.I$. -/
  X : MetricFlow.{u}
  /-- (1) $I' \subseteq I$. -/
  subset_I : X.I ⊆ I
  /-- Measurability of the null exceptional set $I \setminus I'$. -/
  measurableSet_diff : MeasurableSet (I \ X.I)
  /-- (1) $|I \setminus I'| = 0$ with respect to Lebesgue measure on $\mathbb{R}$. -/
  ae_defined : volume (I \ X.I) = 0
  /-- (3) The conjugate heat flow $(\mu_t)_{t \in I'}$ on $\mathcal{X}$. -/
  mu : ∀ t : ℝ, t ∈ X.I → ProbabilityMeasure (X.Slice t)
  /-- (3) $(\mu_t)_{t \in I'}$ satisfies the conjugate heat flow reproduction identity. -/
  isConjHeatFlow : X.IsConjHeatFlow X.I mu
  /-- (3) Full support: $\operatorname{supp} \mu_t = \mathcal{X}_t$ for all $t \in I'$. -/
  fullSupport : ∀ (t : ℝ) (ht : t ∈ X.I),
    (mu t ht : Measure (X.Slice t)).support = univ

namespace MetricFlowPair

/-- The active time domain $I' := \mathcal{X}.I \subseteq I$ of a metric flow pair. -/
abbrev I' (P : MetricFlowPair.{u}) : Set ℝ :=
  P.X.I

/-- A metric flow pair $(\mathcal{X}, (\mu_t)_{t \in I'})$ is fully defined over $J \subseteq
\mathbb{R}$ if $J \subseteq I'$ (Bamler, Invent. Math. 233 (2023), Definition 5.1, p. 1179;
arXiv:2008.09298v2, line 2872). -/
def IsFullyDefinedOver (P : MetricFlowPair.{u}) (J : Set ℝ) : Prop :=
  J ⊆ P.X.I

theorem isFullyDefinedOver_empty (P : MetricFlowPair.{u}) :
    P.IsFullyDefinedOver ∅ :=
  empty_subset _

theorem isFullyDefinedOver_self (P : MetricFlowPair.{u}) :
    P.IsFullyDefinedOver P.X.I :=
  Subset.rfl

theorem IsFullyDefinedOver.mono {P : MetricFlowPair.{u}} {J₁ J₂ : Set ℝ}
    (h : P.IsFullyDefinedOver J₂) (hJ : J₁ ⊆ J₂) :
    P.IsFullyDefinedOver J₁ :=
  hJ.trans h

/-- Restriction $(\mathcal{X}_{\tilde{I} \cap I'}, (\mu_t)_{t \in \tilde{I} \cap I'})$ of a metric
flow pair $(\mathcal{X}, (\mu_t)_{t \in I'})$ over $I$ to a subset $\tilde{I} \subseteq I$
(Bamler, Invent. Math. 233 (2023), Definition 5.1, p. 1179; arXiv:2008.09298v2, line 2874). -/
def restrict (P : MetricFlowPair.{u}) (I_tilde : Set ℝ) (hI : I_tilde ⊆ P.I)
    (hmeas : MeasurableSet (I_tilde \ (I_tilde ∩ P.X.I))) : MetricFlowPair.{u} where
  I := I_tilde
  X := P.X.restrict (I_tilde ∩ P.X.I) inter_subset_right
  subset_I := inter_subset_left
  measurableSet_diff := hmeas
  ae_defined := by
    refine measure_mono_null (fun t ht => ?_) P.ae_defined
    exact ⟨hI ht.1, fun h => ht.2 ⟨ht.1, h⟩⟩
  mu := fun t ht =>
    let e := (P.X.restrictSliceMeasurableEquiv (I_tilde ∩ P.X.I) t ht).symm
    @mapProba _ _ (P.X.measurable t)
      (P.X.instMeasurableSpaceRestrictSlice (I_tilde ∩ P.X.I) t)
      (P.mu t ht.2) e e.measurable
  isConjHeatFlow := by
    refine ⟨Subset.rfl, fun s t hs ht hst S hS => ?_⟩
    let es := (P.X.restrictSliceMeasurableEquiv (I_tilde ∩ P.X.I) s hs).symm
    let et := (P.X.restrictSliceMeasurableEquiv (I_tilde ∩ P.X.I) t ht).symm
    have hS' : MeasurableSet (es ⁻¹' S) := es.measurable hS
    change ((P.mu s hs.2 : Measure (P.X.Slice s)).map es) S =
      ∫⁻ x : MetricFlowSlice (P.X.Slab (I_tilde ∩ P.X.I)) (fun z => P.X.tf z.1) t,
        ((P.X.nu x.1.1 s hs.2 (hst.trans_eq x.2.symm) : Measure (P.X.Slice s)).map es) S
        ∂((P.mu t ht.2 : Measure (P.X.Slice t)).map et)
    rw [Measure.map_apply es.measurable hS]
    have hrep := P.isConjHeatFlow.reproduction s t hs.2 ht.2 hst (es ⁻¹' S) hS'
    rw [hrep, et.measurableEmbedding.lintegral_map]
    congr 1
    ext x
    exact (Measure.map_apply es.measurable hS).symm
  fullSupport := fun t ht => by
    let e := (P.X.restrictSliceHomeomorph (I_tilde ∩ P.X.I) t ht).symm
    exact @support_map_homeomorph_eq_univ _ _
      (P.X.metric t).toUniformSpace.toTopologicalSpace (P.X.measurable t) (P.X.borel t)
      (P.X.instMetricSpaceRestrictSlice (I_tilde ∩ P.X.I) t).toUniformSpace.toTopologicalSpace
      (P.X.instMeasurableSpaceRestrictSlice (I_tilde ∩ P.X.I) t)
      (P.X.instBorelSpaceRestrictSlice (I_tilde ∩ P.X.I) t)
      (P.mu t ht.2 : Measure (P.X.Slice t)) (P.fullSupport t ht.2) e

/-- An almost-always isometry $\phi : \mathcal{X}^1_{I'} \to \mathcal{X}^2_{I'}$ between two
metric flow pairs $P_1, P_2$ over $I' \subseteq I^{\prime, 1} \cap I^{\prime, 2}$, fully defined
over $J \subseteq I'$ (Bamler, Invent. Math. 233 (2023), Definition 5.1, p. 1179;
arXiv:2008.09298v2, lines 2875--2876). -/
structure IsAlmostAlwaysIsometry (P₁ P₂ : MetricFlowPair.{u}) (I' J : Set ℝ)
    (hI₁ : I' ⊆ P₁.X.I) (hI₂ : I' ⊆ P₂.X.I)
    (φ : (P₁.X.restrict I' hI₁).X → (P₂.X.restrict I' hI₂).X) : Prop where
  /-- $J \subseteq I'$ (fully defined over $J$). -/
  subset_J : J ⊆ I'
  /-- $\phi$ is an almost-everywhere flow isometry between $\mathcal{X}^1$ and $\mathcal{X}^2$. -/
  isAEFlowIsometry : IsAEFlowIsometry P₁.X P₂.X I' hI₁ hI₂ φ
  /-- $(\phi_t)_* \mu^1_t = \mu^2_t$ for all $t \in I'$. -/
  map_mu : ∀ (t : ℝ) (ht : t ∈ I'),
    ((P₁.mu t (hI₁ ht) : Measure (P₁.X.Slice t)).map
      ((P₂.X.restrictSliceEquiv I' t ht) ∘
        isAEFlowIsometry.isFlowIsometry.time_preserving.sliceMap t ∘
        (P₁.X.restrictSliceEquiv I' t ht).symm)) =
      (P₂.mu t (hI₂ ht) : Measure (P₂.X.Slice t))

/-- A metric flow pair $P$ over $I$ belongs to $\mathbb{F}_I^{J,*}$ (with final time
$t_{\max} = \max I \in J$) if $P$ is fully defined over $J$, $t_{\max}$ is the greatest element of
$I$, $t_{\max} \in J$, and the final time-slice $\mathcal{X}_{t_{\max}}$ consists of a single point
(Bamler, Invent. Math. 233 (2023), Definition 5.2, p. 1179; arXiv:2008.09298v2, `Def_IF`,
lines 2882--2888). -/
structure IsPointedAtMax (P : MetricFlowPair.{u}) (J : Set ℝ) (t_max : ℝ) : Prop where
  /-- $t_{\max} = \max I$. -/
  isGreatest_I : IsGreatest P.I t_max
  /-- $t_{\max} \in J$. -/
  mem_J : t_max ∈ J
  /-- $P$ is fully defined over $J$. -/
  fullyDefined : P.IsFullyDefinedOver J
  /-- $\mathcal{X}_{t_{\max}}$ is nonempty. -/
  nonempty_slice : Nonempty (P.X.Slice t_max)
  /-- $\mathcal{X}_{t_{\max}}$ has at most one element. -/
  subsingleton_slice : Subsingleton (P.X.Slice t_max)

end MetricFlowPair

/-- The 1-point metric flow pair over an arbitrary time subset $I \subseteq \mathbb{R}$, with the
unique Dirac probability measure on each slice. -/
def pointMetricFlowPair (I : Set ℝ) : MetricFlowPair.{0} where
  I := I
  X := pointMetricFlow I
  subset_I := Subset.rfl
  measurableSet_diff := by
    change MeasurableSet (I \ I)
    rw [sdiff_self]
    exact MeasurableSet.empty
  ae_defined := by
    change volume (I \ I) = 0
    rw [sdiff_self, measure_empty]
  mu := fun t ht => diracProba (pointSliceElem I t ht)
  isConjHeatFlow := {
    subset := Subset.rfl
    reproduction := fun s t hs _ _ S _ => by
      change (diracProba (pointSliceElem I s hs) : Measure (PointSlice I s)) S =
        ∫⁻ _ : PointSlice I t,
          (diracProba (pointSliceElem I s hs) : Measure (PointSlice I s)) S
          ∂(diracProba (pointSliceElem I t _) : Measure (PointSlice I t))
      simp [lintegral_const]
  }
  fullSupport := fun t ht => by
    have : Subsingleton ((pointMetricFlow I).Slice t) := instSubsingletonPointSlice I t
    ext x
    simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
    intro U hU
    have huniv : U = univ := eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y x]
      exact mem_of_mem_nhds hU
    rw [huniv, measure_univ]
    exact zero_lt_one

/-! ### Correspondences between metric flows (BamCompact §5.1, Definition 5.4) -/

/-- A correspondence $\mathfrak{C} = ((Z_t, d^Z_t)_{t \in I''},
(\varphi^i_t)_{t \in I^{\prime\prime, i}, i \in \mathcal{I}})$ between an indexed family of metric
flows $(\mathcal{X}^i)_{i \in \mathcal{I}}$ over a time subset $I'' \subseteq \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), Definition 5.4, p. 1180; arXiv:2008.09298v2,
eq. `eq_correspondence_form`, lines 2901--2918). Each ambient slice $(Z_t, d^Z_t)$ is a complete
separable metric space equipped with its Borel $\sigma$-algebra. -/
structure Correspondence {ι : Type*} (X : ι → MetricFlow.{u}) where
  /-- The time subset $I'' \subseteq \mathbb{R}$ over which the correspondence is defined. -/
  I'' : Set ℝ
  /-- (1) The ambient metric space type $Z_t$ at each time $t$. -/
  Z : ℝ → Type u
  /-- (1) The metric $d^Z_t$ on $Z_t$. -/
  metric : ∀ t : ℝ, MetricSpace (Z t)
  /-- (1) The Borel $\sigma$-algebra on $Z_t$. -/
  measurable : ∀ t : ℝ, MeasurableSpace (Z t)
  /-- (1) The measurable space on $Z_t$ is the Borel $\sigma$-algebra of $d^Z_t$. -/
  borel : ∀ t : ℝ,
    @BorelSpace (Z t) (metric t).toUniformSpace.toTopologicalSpace (measurable t)
  /-- (1) Completeness of $(Z_t, d^Z_t)$. -/
  complete : ∀ t : ℝ, @CompleteSpace (Z t) (metric t).toUniformSpace
  /-- (1) Separability of $(Z_t, d^Z_t)$. -/
  separable : ∀ t : ℝ,
    @TopologicalSpace.SeparableSpace (Z t) (metric t).toUniformSpace.toTopologicalSpace
  /-- (2) For each index $i \in \mathcal{I}$, the time subset $I^{\prime\prime, i}$ on which
  $\varphi^i_t$ is defined. -/
  I''_i : ι → Set ℝ
  /-- (2) $I^{\prime\prime, i} \subseteq I^{\prime, i} \cap I''$ for every $i \in \mathcal{I}$. -/
  subset_I'' : ∀ i : ι, I''_i i ⊆ (X i).I ∩ I''
  /-- (3) The embedding $\varphi^i_t : \mathcal{X}^i_t \to Z_t$ for $i \in \mathcal{I}$ and
  $t \in I^{\prime\prime, i}$. -/
  phi : ∀ (i : ι) (t : ℝ), t ∈ I''_i i → (X i).Slice t → Z t
  /-- (3) Each $\varphi^i_t : (\mathcal{X}^i_t, d^i_t) \to (Z_t, d^Z_t)$ is an isometric
  embedding. -/
  isometry_phi : ∀ (i : ι) (t : ℝ) (ht : t ∈ I''_i i),
    @Isometry ((X i).Slice t) (Z t)
      ((X i).metric t).toPseudoMetricSpace.toPseudoEMetricSpace
      (metric t).toPseudoMetricSpace.toPseudoEMetricSpace
      (phi i t ht)

namespace Correspondence

variable {ι : Type*} {X : ι → MetricFlow.{u}}

instance instMetricSpaceZ (C : Correspondence X) (t : ℝ) : MetricSpace (C.Z t) :=
  C.metric t

instance instMeasurableSpaceZ (C : Correspondence X) (t : ℝ) : MeasurableSpace (C.Z t) :=
  C.measurable t

instance instBorelSpaceZ (C : Correspondence X) (t : ℝ) : BorelSpace (C.Z t) :=
  C.borel t

instance instCompleteSpaceZ (C : Correspondence X) (t : ℝ) : CompleteSpace (C.Z t) :=
  C.complete t

instance instSeparableSpaceZ (C : Correspondence X) (t : ℝ) :
    TopologicalSpace.SeparableSpace (C.Z t) :=
  C.separable t

instance instSecondCountableTopologyZ (C : Correspondence X) (t : ℝ) :
    SecondCountableTopology (C.Z t) :=
  UniformSpace.secondCountable_of_separable (C.Z t)

theorem mem_flow_I (C : Correspondence X) {i : ι} {t : ℝ} (ht : t ∈ C.I''_i i) :
    t ∈ (X i).I :=
  (C.subset_I'' i ht).1

theorem mem_I'' (C : Correspondence X) {i : ι} {t : ℝ} (ht : t ∈ C.I''_i i) :
    t ∈ C.I'' :=
  (C.subset_I'' i ht).2

theorem measurable_phi (C : Correspondence X) (i : ι) (t : ℝ) (ht : t ∈ C.I''_i i) :
    Measurable (C.phi i t ht) :=
  (C.isometry_phi i t ht).continuous.measurable

/-- Pushforward $(\varphi^i_t)_* \mu \in \mathcal{P}(Z_t)$ of a probability measure
$\mu \in \mathcal{P}(\mathcal{X}^i_t)$ along $\varphi^i_t$. -/
def pushProba (C : Correspondence X) (i : ι) (t : ℝ) (ht : t ∈ C.I''_i i)
    (μ : ProbabilityMeasure ((X i).Slice t)) : ProbabilityMeasure (C.Z t) :=
  mapProba μ (C.phi i t ht) (C.measurable_phi i t ht)

@[simp]
theorem coe_pushProba (C : Correspondence X) (i : ι) (t : ℝ) (ht : t ∈ C.I''_i i)
    (μ : ProbabilityMeasure ((X i).Slice t)) :
    ((C.pushProba i t ht μ : ProbabilityMeasure (C.Z t)) : Measure (C.Z t)) =
      (μ : Measure ((X i).Slice t)).map (C.phi i t ht) :=
  rfl

/-- Pushforward $(\varphi^i_s)_* \nu^i_{x; s} \in \mathcal{P}(Z_s)$ of the conjugate heat kernel
measure $\nu^i_{x; s}$ of $x \in \mathcal{X}^i$ at time $s \in I^{\prime\prime, i}$ with
$s \le \mathfrak{t}(x)$. -/
def pushNu (C : Correspondence X) (i : ι) (x : (X i).X) (s : ℝ)
    (hs : s ∈ C.I''_i i) (hst : s ≤ (X i).tf x) : ProbabilityMeasure (C.Z s) :=
  C.pushProba i s hs ((X i).nu x s (C.mem_flow_I hs) hst)

/-- A correspondence $\mathfrak{C}$ is fully defined over $J \subseteq \mathbb{R}$ if
$J \subseteq I^{\prime\prime, i}$ for all $i \in \mathcal{I}$
(Bamler, Invent. Math. 233 (2023), Definition 5.4, p. 1180; arXiv:2008.09298v2, line 2913). -/
def IsFullyDefinedOver (C : Correspondence X) (J : Set ℝ) : Prop :=
  ∀ i : ι, J ⊆ C.I''_i i

theorem isFullyDefinedOver_empty (C : Correspondence X) :
    C.IsFullyDefinedOver ∅ :=
  fun _ => empty_subset _

theorem IsFullyDefinedOver.mono {C : Correspondence X} {J₁ J₂ : Set ℝ}
    (h : C.IsFullyDefinedOver J₂) (hJ : J₁ ⊆ J₂) :
    C.IsFullyDefinedOver J₁ :=
  fun i => hJ.trans (h i)

/-- Restriction $\mathfrak{C}|_{\tilde{I}''}$ of a correspondence $\mathfrak{C}$ to a time subset
$\tilde{I}'' \subseteq I''$ (Bamler, Invent. Math. 233 (2023), Definition 5.4, p. 1180;
arXiv:2008.09298v2, lines 2914--2916). -/
def restrictTime (C : Correspondence X) (I_tilde : Set ℝ) (_hI : I_tilde ⊆ C.I'') :
    Correspondence X where
  I'' := I_tilde
  Z := C.Z
  metric := C.metric
  measurable := C.measurable
  borel := C.borel
  complete := C.complete
  separable := C.separable
  I''_i := fun i => C.I''_i i ∩ I_tilde
  subset_I'' := fun i _ ht => ⟨(C.subset_I'' i ht.1).1, ht.2⟩
  phi := fun i t ht => C.phi i t ht.1
  isometry_phi := fun i t ht => C.isometry_phi i t ht.1

/-- Restriction of a correspondence $\mathfrak{C}$ along an index map $f : \mathcal{I}' \to
\mathcal{I}$ (Bamler, Invent. Math. 233 (2023), Definition 5.4, p. 1180; arXiv:2008.09298v2,
line 2917). -/
def restrictIndex {ι' : Type*} (C : Correspondence X) (f : ι' → ι) :
    Correspondence (fun j => X (f j)) where
  I'' := C.I''
  Z := C.Z
  metric := C.metric
  measurable := C.measurable
  borel := C.borel
  complete := C.complete
  separable := C.separable
  I''_i := fun j => C.I''_i (f j)
  subset_I'' := fun j => C.subset_I'' (f j)
  phi := fun j t ht => C.phi (f j) t ht
  isometry_phi := fun j t ht => C.isometry_phi (f j) t ht

/-- The identity correspondence over an ambient time set $I \supseteq \mathcal{X}_0.I$ for a
constant family of metric flows `fun _ : ι => X₀`, with $Z_t := (\mathcal{X}_0)_t$,
$I^{\prime\prime, i} := \mathcal{X}_0.I$, and $\varphi^i_t := \mathrm{id}$. -/
def reflOver (ι : Type*) (X₀ : MetricFlow.{u}) (I : Set ℝ) (hI : X₀.I ⊆ I) :
    Correspondence (fun _ : ι => X₀) where
  I'' := I
  Z := X₀.Slice
  metric := X₀.metric
  measurable := X₀.measurable
  borel := X₀.borel
  complete := X₀.complete
  separable := X₀.separable
  I''_i := fun _ => X₀.I
  subset_I'' := fun _ _ ht => ⟨ht, hI ht⟩
  phi := fun _ _ _ => _root_.id
  isometry_phi := fun _ _ _ => isometry_id

/-- The identity correspondence over $\mathcal{X}_0.I$ for a constant family of metric flows
`fun _ : ι => X₀`. -/
def refl (ι : Type*) (X₀ : MetricFlow.{u}) : Correspondence (fun _ : ι => X₀) :=
  reflOver ι X₀ X₀.I Subset.rfl

@[simp]
theorem reflOver_pushProba {ι : Type*} (X₀ : MetricFlow.{u}) (I : Set ℝ) (hI : X₀.I ⊆ I)
    (i : ι) (t : ℝ) (ht : t ∈ X₀.I) (μ : ProbabilityMeasure (X₀.Slice t)) :
    (reflOver ι X₀ I hI).pushProba i t ht μ = μ := by
  apply Subtype.ext
  change (μ : Measure (X₀.Slice t)).map _root_.id = (μ : Measure (X₀.Slice t))
  exact Measure.map_id

end Correspondence

/-- Two-element family indexed by `Bool` mapping `false` to `x₁` and `true` to `x₂`. -/
def twoFamily {α : Type*} (x₁ x₂ : α) : Bool → α
  | false => x₁
  | true => x₂

@[simp]
theorem twoFamily_false {α : Type*} (x₁ x₂ : α) : twoFamily x₁ x₂ false = x₁ := rfl

@[simp]
theorem twoFamily_true {α : Type*} (x₁ x₂ : α) : twoFamily x₁ x₂ true = x₂ := rfl

@[simp]
theorem twoFamily_same {α : Type*} (x : α) : twoFamily x x = fun _ => x := by
  ext ⟨⟩ <;> rfl

/-- A correspondence between two metric flows $\mathcal{X}^1$ and $\mathcal{X}^2$. -/
abbrev BinaryCorrespondence (X₁ X₂ : MetricFlow.{u}) : Type (u + 1) :=
  Correspondence (twoFamily X₁ X₂)

/-- A correspondence between the underlying metric flows of two metric flow pairs $P_1, P_2$. -/
abbrev BinaryPairCorrespondence (P₁ P₂ : MetricFlowPair.{u}) : Type (u + 1) :=
  Correspondence (fun b : Bool => (twoFamily P₁ P₂ b).X)

/-- An $\mathbb{N} \cup \{\infty\}$-indexed family built from a sequence `seq : ℕ → α` and a
limit `lim : α`, using `WithTop ℕ` where `(i : ℕ)` represents finite index $i \in \mathbb{N}$
and `⊤` represents $\infty$. -/
def withTopFamily {α : Type*} (seq : ℕ → α) (lim : α) : WithTop ℕ → α
  | (i : ℕ) => seq i
  | ⊤ => lim

@[simp]
theorem withTopFamily_coe {α : Type*} (seq : ℕ → α) (lim : α) (i : ℕ) :
    withTopFamily seq lim (i : WithTop ℕ) = seq i := rfl

@[simp]
theorem withTopFamily_top {α : Type*} (seq : ℕ → α) (lim : α) :
    withTopFamily seq lim ⊤ = lim := rfl

@[simp]
theorem withTopFamily_const {α : Type*} (x : α) :
    withTopFamily (fun _ : ℕ => x) x = fun _ : WithTop ℕ => x := by
  ext (_ | _) <;> rfl

/-- A correspondence between a sequence of metric flows $(\mathcal{X}^i)_{i \in \mathbb{N}}$ and
a limiting metric flow $\mathcal{X}^\infty$, indexed by $\mathbb{N} \cup \{\infty\} =
\mathrm{WithTop}\,\mathbb{N}$ (Bamler, Invent. Math. 233 (2023), eq. (6.1), p. 1192;
arXiv:2008.09298v2, eq. `eq_CF_over_N_infty`, line 3478). -/
abbrev SeqCorrespondence (X : ℕ → MetricFlow.{u}) (X_lim : MetricFlow.{u}) : Type (u + 1) :=
  Correspondence (withTopFamily X X_lim)

/-- A correspondence between the underlying metric flows of a sequence of metric flow pairs
$(P_i)_{i \in \mathbb{N}}$ and a limit metric flow pair $P_\infty$. -/
abbrev SeqPairCorrespondence (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u}) :
    Type (u + 1) :=
  Correspondence (fun idx : WithTop ℕ => (withTopFamily P P_lim idx).X)

/-! ### $\mathbb{F}$-distance within a correspondence and $\mathbb{F}$-distance (Defs 5.6, 5.8) -/

/-- Admissible upper bound $r > 0$ for the $\mathbb{F}$-distance within a correspondence
$d_{\mathbb{F}}^{\mathfrak{C}, J}(P_{i_1}, P_{i_2})$ (Bamler, Invent. Math. 233 (2023),
Definition 5.6, p. 1180; arXiv:2008.09298v2, Definition 5.6, `Def_IF_dist_within_CF`,
lines 2929--2941):
$r > 0$ and there exists a measurable subset $E \subseteq I''$ with
$J \subseteq I'' \setminus E \subseteq I^{\prime\prime, i_1} \cap I^{\prime\prime, i_2}$ and a
family of couplings $(q_t)_{t \in I'' \setminus E}$ between $\mu^{i_1}_t, \mu^{i_2}_t$ such that:
(1) $|E| \le r^2$ (so the good time set $G = I'' \setminus E$ satisfies
$|I'' \setminus G| \le r^2$);
(2) for all $s, t \in I'' \setminus E$ with $s \le t$,
$$\int_{\mathcal{X}^{i_1}_t \times \mathcal{X}^{i_2}_t}
  d_{W_1}^{Z_s}((\varphi^{i_1}_s)_* \nu^{i_1}_{x^1; s}, (\varphi^{i_2}_s)_* \nu^{i_2}_{x^2; s})
  \, dq_t(x^1, x^2) \le r.$$
Reuses `DifferentialGeometry.wassersteinOne`. -/
def IsDistFWithinBound {ι : Type*} (P : ι → MetricFlowPair.{u})
    (C : Correspondence (fun i => (P i).X)) (J : Set ℝ) (i₁ i₂ : ι) (r : ℝ) : Prop :=
  0 < r ∧
  ∃ E : Set ℝ,
    MeasurableSet E ∧
    E ⊆ C.I'' ∧
    J ⊆ C.I'' \ E ∧
    ∃ (h₁ : C.I'' \ E ⊆ C.I''_i i₁) (h₂ : C.I'' \ E ⊆ C.I''_i i₂),
      volume E ≤ ENNReal.ofReal (r ^ 2) ∧
      ∃ q : ∀ t : ℝ, t ∈ C.I'' \ E →
          ProbabilityMeasure (((P i₁).X.Slice t) × ((P i₂).X.Slice t)),
        (∀ (t : ℝ) (ht : t ∈ C.I'' \ E),
          IsCoupling ((P i₁).mu t (C.mem_flow_I (h₁ ht)))
            ((P i₂).mu t (C.mem_flow_I (h₂ ht))) (q t ht)) ∧
        (∀ (s t : ℝ) (hs : s ∈ C.I'' \ E) (ht : t ∈ C.I'' \ E) (hst : s ≤ t),
          (∫⁻ p : (P i₁).X.Slice t × (P i₂).X.Slice t,
            wassersteinOne
              (C.pushNu i₁ p.1.1 s (h₁ hs) (hst.trans_eq p.1.2.symm))
              (C.pushNu i₂ p.2.1 s (h₂ hs) (hst.trans_eq p.2.2.symm))
            ∂(q t ht : Measure (((P i₁).X.Slice t) × ((P i₂).X.Slice t)))) ≤
            ENNReal.ofReal r)

/-- The $\mathbb{F}$-distance $d_{\mathbb{F}}^{\mathfrak{C}, J}(P_{i_1}, P_{i_2}) \in [0, \infty]$
between two metric flow pairs within a correspondence $\mathfrak{C}$, uniform over $J$
(Bamler, Invent. Math. 233 (2023), Definition 5.6, p. 1180; arXiv:2008.09298v2,
`Def_IF_dist_within_CF`, lines 2929--2941). -/
def distFWithin {ι : Type*} (P : ι → MetricFlowPair.{u})
    (C : Correspondence (fun i => (P i).X)) (J : Set ℝ) (i₁ i₂ : ι) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : IsDistFWithinBound P C J i₁ i₂ r), ENNReal.ofReal r

/-- Binary specialization of `IsDistFWithinBound` for two metric flow pairs $P_1, P_2$ and a
correspondence $\mathfrak{C} : \mathrm{BinaryPairCorrespondence}\,P_1\,P_2$. -/
def IsDistFWithinPairBound (P₁ P₂ : MetricFlowPair.{u})
    (C : BinaryPairCorrespondence P₁ P₂) (J : Set ℝ) (r : ℝ) : Prop :=
  IsDistFWithinBound (twoFamily P₁ P₂) C J false true r

/-- Binary specialization of `distFWithin`: the $\mathbb{F}$-distance
$d_{\mathbb{F}}^{\mathfrak{C}, J}(P_1, P_2)$ between two metric flow pairs $P_1, P_2$ within
$\mathfrak{C} : \mathrm{BinaryPairCorrespondence}\,P_1\,P_2$ (Bamler, Invent. Math. 233 (2023),
Definition 5.6, p. 1180; arXiv:2008.09298v2, lines 2929--2941). -/
def distFWithinPair (P₁ P₂ : MetricFlowPair.{u})
    (C : BinaryPairCorrespondence P₁ P₂) (J : Set ℝ) : ℝ≥0∞ :=
  distFWithin (twoFamily P₁ P₂) C J false true

/-- The $\mathbb{F}$-distance $d_{\mathbb{F}}^J(P_1, P_2) \in [0, \infty]$ between two metric flow
pairs over $I$ (uniform over $J$), defined as the infimum of
$d_{\mathbb{F}}^{\mathfrak{C}, J}(P_1, P_2)$ over all correspondences $\mathfrak{C}$ between
$P_1.X, P_2.X$ over $I$ that are fully defined over $J$ (Bamler, Invent. Math. 233 (2023),
Definition 5.8, p. 1181; arXiv:2008.09298v2, `Def_IF_dist`, lines 2959--2966). -/
def distF (I J : Set ℝ) (P₁ P₂ : MetricFlowPair.{u}) : ℝ≥0∞ :=
  ⨅ (C : BinaryPairCorrespondence P₁ P₂)
    (_ : C.I'' = I)
    (_ : C.IsFullyDefinedOver J),
    distFWithinPair P₁ P₂ C J

/-- The $\mathbb{F}$-distance $d_{\mathbb{F}}(P_1, P_2) := d_{\mathbb{F}}^{\emptyset}(P_1, P_2)$
with $J = \emptyset$ (Bamler, Invent. Math. 233 (2023), Definition 5.8, p. 1181;
arXiv:2008.09298v2, line 2965). -/
def distF₀ (I : Set ℝ) (P₁ P₂ : MetricFlowPair.{u}) : ℝ≥0∞ :=
  distF I ∅ P₁ P₂

/-! ### Sanity lemmas for `distFWithin` and `distF` -/

theorem IsDistFWithinBound.mono_J {ι : Type*} {P : ι → MetricFlowPair.{u}}
    {C : Correspondence (fun i => (P i).X)} {J₁ J₂ : Set ℝ} {i₁ i₂ : ι} {r : ℝ}
    (h : IsDistFWithinBound P C J₂ i₁ i₂ r) (hJ : J₁ ⊆ J₂) :
    IsDistFWithinBound P C J₁ i₁ i₂ r := by
  rcases h with ⟨hr, E, hEm, hEI, hJ₂E, h₁, h₂, hvol, q, hq_coup, hq_int⟩
  exact ⟨hr, E, hEm, hEI, hJ.trans hJ₂E, h₁, h₂, hvol, q, hq_coup, hq_int⟩

/-- Monotonicity of $d_{\mathbb{F}}^{\mathfrak{C}, J}$ in $J$: if $J_1 \subseteq J_2$, then
$d_{\mathbb{F}}^{\mathfrak{C}, J_1} \le d_{\mathbb{F}}^{\mathfrak{C}, J_2}$. -/
theorem distFWithin_mono_J {ι : Type*} (P : ι → MetricFlowPair.{u})
    (C : Correspondence (fun i => (P i).X)) {J₁ J₂ : Set ℝ} (hJ : J₁ ⊆ J₂) (i₁ i₂ : ι) :
    distFWithin P C J₁ i₁ i₂ ≤ distFWithin P C J₂ i₁ i₂ := by
  refine le_iInf₂ fun r hr => ?_
  exact iInf₂_le r (hr.mono_J hJ)

/-- Monotonicity of $d_{\mathbb{F}}^J$ in $J$: if $J_1 \subseteq J_2$, then
$d_{\mathbb{F}}^{J_1} \le d_{\mathbb{F}}^{J_2}$. -/
theorem distF_mono_J (I : Set ℝ) {J₁ J₂ : Set ℝ} (hJ : J₁ ⊆ J₂)
    (P₁ P₂ : MetricFlowPair.{u}) :
    distF I J₁ P₁ P₂ ≤ distF I J₂ P₁ P₂ := by
  refine le_iInf fun C => le_iInf fun hI => le_iInf fun hfull => ?_
  refine (iInf_le _ C).trans ((iInf_le _ hI).trans ((iInf_le _ (hfull.mono hJ)).trans ?_))
  exact distFWithin_mono_J (twoFamily P₁ P₂) C hJ false true

/-- In the identity correspondence `Correspondence.reflOver` for a constant family
`fun _ : ι => P`, every $r > 0$ is an admissible bound for $d_{\mathbb{F}}^{\mathfrak{C}, J}(P, P)$
whenever $P$ is fully defined over $J$. -/
theorem isDistFWithinBound_reflOver {ι : Type*} (P : MetricFlowPair.{u})
    {J : Set ℝ} (hJ : P.IsFullyDefinedOver J) (i₁ i₂ : ι) {r : ℝ} (hr : 0 < r) :
    IsDistFWithinBound (fun _ : ι => P)
      (Correspondence.reflOver ι P.X P.I P.subset_I) J i₁ i₂ r := by
  have hdiff_eq : P.I \ (P.I \ P.X.I) = P.X.I :=
    sdiff_sdiff_right_self.trans (inf_eq_right.mpr P.subset_I)
  have hsub : P.I \ (P.I \ P.X.I) ⊆ P.X.I := hdiff_eq.le
  refine ⟨hr, P.I \ P.X.I, P.measurableSet_diff, sdiff_subset, ?_, hsub, hsub, ?_, ?_⟩
  · change J ⊆ P.I \ (P.I \ P.X.I)
    rw [hdiff_eq]
    exact hJ
  · rw [P.ae_defined]
    exact zero_le
  · refine ⟨fun t ht => diagCoupling (P.mu t (hsub ht)),
      fun t ht => isCoupling_diagCoupling (P.mu t (hsub ht)),
      fun s t hs ht hst => ?_⟩
    have hzero :
        (fun p : P.X.Slice t × P.X.Slice t =>
          wassersteinOne
            ((Correspondence.reflOver ι P.X P.I P.subset_I).pushNu i₁ p.1.1 s
              (hsub hs) (hst.trans_eq p.1.2.symm))
            ((Correspondence.reflOver ι P.X P.I P.subset_I).pushNu i₂ p.2.1 s
              (hsub hs) (hst.trans_eq p.2.2.symm))) =ᵐ[
          (diagCoupling (P.mu t (hsub ht)) : Measure (P.X.Slice t × P.X.Slice t))]
          (fun _ => 0) := by
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨diagonal (P.X.Slice t), ?_, fun p hp => ?_⟩
      · rw [mem_ae_iff]
        exact diagCoupling_compl_diagonal_eq_zero (P.mu t (hsub ht))
      · change p.1 = p.2 at hp
        rcases p with ⟨x₁, x₂⟩
        dsimp only at hp
        subst hp
        exact wassersteinOne_self _
    change (∫⁻ p : P.X.Slice t × P.X.Slice t,
      wassersteinOne
        ((Correspondence.reflOver ι P.X P.I P.subset_I).pushNu i₁ p.1.1 s
          (hsub hs) (hst.trans_eq p.1.2.symm))
        ((Correspondence.reflOver ι P.X P.I P.subset_I).pushNu i₂ p.2.1 s
          (hsub hs) (hst.trans_eq p.2.2.symm))
      ∂(diagCoupling (P.mu t (hsub ht)) : Measure (P.X.Slice t × P.X.Slice t))) ≤
      ENNReal.ofReal r
    rw [lintegral_congr_ae hzero, lintegral_const, zero_mul]
    exact zero_le

/-- Sanity lemma: $d_{\mathbb{F}}^{\mathfrak{C}, J}(P, P) = 0$ in the identity correspondence
`Correspondence.reflOver` whenever $P$ is fully defined over $J$. -/
theorem distFWithin_reflOver_eq_zero {ι : Type*} (P : MetricFlowPair.{u})
    {J : Set ℝ} (hJ : P.IsFullyDefinedOver J) (i₁ i₂ : ι) :
    distFWithin (fun _ : ι => P)
      (Correspondence.reflOver ι P.X P.I P.subset_I) J i₁ i₂ = 0 := by
  apply le_antisymm _ zero_le
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  let r : ℝ := (min c 1).toReal
  have hr_pos : 0 < r :=
    ENNReal.toReal_pos (lt_min hc zero_lt_one).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
  have hbound := isDistFWithinBound_reflOver P hJ i₁ i₂ hr_pos
  calc distFWithin (fun _ : ι => P) (Correspondence.reflOver ι P.X P.I P.subset_I) J i₁ i₂
      ≤ ENNReal.ofReal r := iInf₂_le r hbound
    _ = min c 1 :=
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
    _ ≤ c := min_le_left c 1

/-- Binary correspondence version of `Correspondence.reflOver` for a single metric flow pair $P$
with itself. -/
def BinaryPairCorrespondence.reflOver (P : MetricFlowPair.{u}) :
    BinaryPairCorrespondence P P where
  I'' := P.I
  Z := P.X.Slice
  metric := P.X.metric
  measurable := P.X.measurable
  borel := P.X.borel
  complete := P.X.complete
  separable := P.X.separable
  I''_i := fun _ => P.X.I
  subset_I'' := fun b _ ht => by
    cases b <;> exact ⟨ht, P.subset_I ht⟩
  phi := fun b _ _ => by
    cases b <;> exact _root_.id
  isometry_phi := fun b _ _ => by
    cases b <;> exact isometry_id

theorem BinaryPairCorrespondence.isFullyDefinedOver_reflOver (P : MetricFlowPair.{u})
    {J : Set ℝ} (hJ : P.IsFullyDefinedOver J) :
    (BinaryPairCorrespondence.reflOver P).IsFullyDefinedOver J :=
  fun _ => hJ

theorem distFWithinPair_reflOver_eq_zero (P : MetricFlowPair.{u})
    {J : Set ℝ} (hJ : P.IsFullyDefinedOver J) :
    distFWithinPair P P (BinaryPairCorrespondence.reflOver P) J = 0 := by
  apply le_antisymm _ zero_le
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  let r : ℝ := (min c 1).toReal
  have hr_pos : 0 < r :=
    ENNReal.toReal_pos (lt_min hc zero_lt_one).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
  have hdiff_eq : P.I \ (P.I \ P.X.I) = P.X.I :=
    sdiff_sdiff_right_self.trans (inf_eq_right.mpr P.subset_I)
  have hsub : P.I \ (P.I \ P.X.I) ⊆ P.X.I := hdiff_eq.le
  have hbound : IsDistFWithinPairBound P P (BinaryPairCorrespondence.reflOver P) J r := by
    refine ⟨hr_pos, P.I \ P.X.I, P.measurableSet_diff, sdiff_subset, ?_, hsub, hsub, ?_, ?_⟩
    · change J ⊆ P.I \ (P.I \ P.X.I)
      rw [hdiff_eq]; exact hJ
    · rw [P.ae_defined]; exact zero_le
    · refine ⟨fun t ht => diagCoupling (P.mu t (hsub ht)),
        fun t ht => isCoupling_diagCoupling (P.mu t (hsub ht)),
        fun s t hs ht hst => ?_⟩
      have hzero :
          (fun p : P.X.Slice t × P.X.Slice t =>
            wassersteinOne
              ((BinaryPairCorrespondence.reflOver P).pushNu false p.1.1 s
                (hsub hs) (hst.trans_eq p.1.2.symm))
              ((BinaryPairCorrespondence.reflOver P).pushNu true p.2.1 s
                (hsub hs) (hst.trans_eq p.2.2.symm))) =ᵐ[
            (diagCoupling (P.mu t (hsub ht)) : Measure (P.X.Slice t × P.X.Slice t))]
            (fun _ => 0) := by
        rw [eventuallyEq_iff_exists_mem]
        refine ⟨diagonal (P.X.Slice t), ?_, fun p hp => ?_⟩
        · rw [mem_ae_iff]
          exact diagCoupling_compl_diagonal_eq_zero (P.mu t (hsub ht))
        · change p.1 = p.2 at hp
          rcases p with ⟨x₁, x₂⟩
          dsimp only at hp
          subst hp
          exact wassersteinOne_self _
      change (∫⁻ p : P.X.Slice t × P.X.Slice t,
        wassersteinOne
          ((BinaryPairCorrespondence.reflOver P).pushNu false p.1.1 s
            (hsub hs) (hst.trans_eq p.1.2.symm))
          ((BinaryPairCorrespondence.reflOver P).pushNu true p.2.1 s
            (hsub hs) (hst.trans_eq p.2.2.symm))
        ∂(diagCoupling (P.mu t (hsub ht)) : Measure (P.X.Slice t × P.X.Slice t))) ≤
        ENNReal.ofReal r
      rw [lintegral_congr_ae hzero, lintegral_const, zero_mul]
      exact zero_le
  calc distFWithinPair P P (BinaryPairCorrespondence.reflOver P) J
      ≤ ENNReal.ofReal r := iInf₂_le r hbound
    _ = min c 1 :=
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
    _ ≤ c := min_le_left c 1

/-- Reflexivity of the $\mathbb{F}$-distance $d_{\mathbb{F}}^J(P, P) = 0$ for any metric flow pair
$P$ that is fully defined over $J$ (Bamler, Invent. Math. 233 (2023), Theorem 5.10, p. 1181;
arXiv:2008.09298v2, `Thm_IF_metric_space`, line 3006). -/
@[simp]
theorem distF_self (P : MetricFlowPair.{u}) {J : Set ℝ} (hJ : P.IsFullyDefinedOver J) :
    distF P.I J P P = 0 := by
  apply le_antisymm _ zero_le
  calc distF P.I J P P
      ≤ distFWithinPair P P (BinaryPairCorrespondence.reflOver P) J := by
        refine (iInf_le _ (BinaryPairCorrespondence.reflOver P)).trans ?_
        refine (iInf_le _ rfl).trans ?_
        exact iInf_le _ (BinaryPairCorrespondence.isFullyDefinedOver_reflOver P hJ)
    _ = 0 := distFWithinPair_reflOver_eq_zero P hJ

/-- Reflexivity of $d_{\mathbb{F}}(P, P) = 0$ for any metric flow pair $P$. -/
@[simp]
theorem distF₀_self (P : MetricFlowPair.{u}) :
    distF₀ P.I P P = 0 :=
  distF_self P P.isFullyDefinedOver_empty

/-! ### $\mathbb{F}$-convergence within a correspondence (BamCompact §6.1, Definition 6.2) -/

/-- $\mathbb{F}$-convergence of a sequence of metric flow pairs $(P_i)_{i \in \mathbb{N}}$ to
$P_\infty$ within a correspondence $\mathfrak{C}$, uniform over $J \subseteq \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), Definition 6.2, eqs. (6.2)--(6.3), p. 1192;
arXiv:2008.09298v2, Definition 6.2, `Def_IF_conv_within_CF`, lines 3484--3496):
(1) $|I^\infty \setminus I''| = 0$;
(2) $P_\infty$ and $(P_i)$ for large $i$, as well as $\mathfrak{C}$ for $i = \infty$ and large $i$,
are fully defined over $J$;
(3) $d_{\mathbb{F}}^{\mathfrak{C}, J}(P_i, P_\infty) \to 0$ as $i \to \infty$. -/
structure FConvergesWithin (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ) : Prop where
  /-- $|I^\infty \setminus I''| = 0$. -/
  measure_diff_I'' : volume (P_lim.I \ C.I'') = 0
  /-- $P_\infty$ is fully defined over $J$. -/
  fullyDefined_lim : P_lim.IsFullyDefinedOver J
  /-- $\mathfrak{C}$ at index $\infty$ is defined over $J$. -/
  corrDefined_lim : J ⊆ C.I''_i ⊤
  /-- For large $i \in \mathbb{N}$, $P_i$ and $\mathfrak{C}$ at index $i$ are fully defined over
  $J$. -/
  eventually_defined : ∀ᶠ i : ℕ in atTop,
    (P i).IsFullyDefinedOver J ∧ J ⊆ C.I''_i (i : WithTop ℕ)
  /-- $d_{\mathbb{F}}^{\mathfrak{C}, J}(P_i, P_\infty) \to 0$ as $i \to \infty$. -/
  tendsto_distFWithin :
    Tendsto (fun i : ℕ => distFWithin (withTopFamily P P_lim) C J (i : WithTop ℕ) ⊤)
      atTop (𝓝 0)

/-- $\mathbb{F}$-convergence of $(P_i)_{i \in \mathbb{N}}$ to $P_\infty$ within $\mathfrak{C}$ on
compact time-intervals, uniform over $J$ (Bamler, Invent. Math. 233 (2023), Definition 6.2,
eq. (6.4), p. 1192; arXiv:2008.09298v2, lines 3497--3504): for every compact subinterval
$I_0 = [a, b] \subseteq I^\infty$ ($a \le b$), the distance within $\mathfrak{C}|_{I'' \cap I_0}$
uniform over $J \cap I_0$ tends to $0$. -/
structure FConvergesOnCompactIntervalsWithin
    (P : ℕ → MetricFlowPair.{u}) (P_lim : MetricFlowPair.{u})
    (C : SeqPairCorrespondence P P_lim) (J : Set ℝ) : Prop where
  /-- For every compact subinterval $[a, b] \subseteq I^\infty$, $|[a, b] \setminus I''| = 0$. -/
  measure_diff_I'' : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ P_lim.I →
    volume (Icc a b \ (C.I'' ∩ Icc a b)) = 0
  /-- For every compact subinterval $[a, b] \subseteq I^\infty$, $P_\infty$ and
  $\mathfrak{C}_\infty$ are defined on $J \cap [a, b]$. -/
  defined_lim : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ P_lim.I →
    J ∩ Icc a b ⊆ P_lim.X.I ∧ J ∩ Icc a b ⊆ C.I''_i ⊤
  /-- For every compact subinterval $[a, b] \subseteq I^\infty$, $P_i$ and $\mathfrak{C}_i$ are
  eventually defined on $J \cap [a, b]$. -/
  eventually_defined : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ P_lim.I →
    ∀ᶠ i : ℕ in atTop,
      J ∩ Icc a b ⊆ (P i).X.I ∧ J ∩ Icc a b ⊆ C.I''_i (i : WithTop ℕ)
  /-- For every compact subinterval $I_0 = [a, b] \subseteq I^\infty$,
  $d_{\mathbb{F}}^{\mathfrak{C}|_{I'' \cap I_0}, J \cap I_0}(P_i, P_\infty) \to 0$. -/
  tendsto_distFWithin_compact : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ P_lim.I →
    Tendsto (fun i : ℕ =>
      distFWithin (withTopFamily P P_lim)
        (C.restrictTime (C.I'' ∩ Icc a b) inter_subset_left)
        (J ∩ Icc a b) (i : WithTop ℕ) ⊤)
      atTop (𝓝 0)

/-- The canonical identity `SeqPairCorrespondence` for a constant sequence of metric flow pairs
`fun _ : ℕ => P` and limit `P`. -/
def SeqPairCorrespondence.reflOver (P : MetricFlowPair.{u}) :
    SeqPairCorrespondence (fun _ : ℕ => P) P where
  I'' := P.I
  Z := P.X.Slice
  metric := P.X.metric
  measurable := P.X.measurable
  borel := P.X.borel
  complete := P.X.complete
  separable := P.X.separable
  I''_i := fun _ => P.X.I
  subset_I'' := fun idx _ ht => by
    cases idx <;> exact ⟨ht, P.subset_I ht⟩
  phi := fun idx _ _ => by
    cases idx <;> exact _root_.id
  isometry_phi := fun idx _ _ => by
    cases idx <;> exact isometry_id

theorem distFWithin_seqReflOver_eq_zero (P : MetricFlowPair.{u})
    {J : Set ℝ} (hJ : P.IsFullyDefinedOver J) (i : ℕ) :
    distFWithin (withTopFamily (fun _ : ℕ => P) P)
      (SeqPairCorrespondence.reflOver P) J (i : WithTop ℕ) ⊤ = 0 := by
  apply le_antisymm _ zero_le
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  let r : ℝ := (min c 1).toReal
  have hr_pos : 0 < r :=
    ENNReal.toReal_pos (lt_min hc zero_lt_one).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
  have hdiff_eq : P.I \ (P.I \ P.X.I) = P.X.I :=
    sdiff_sdiff_right_self.trans (inf_eq_right.mpr P.subset_I)
  have hsub : P.I \ (P.I \ P.X.I) ⊆ P.X.I := hdiff_eq.le
  have hbound : IsDistFWithinBound (withTopFamily (fun _ : ℕ => P) P)
      (SeqPairCorrespondence.reflOver P) J (i : WithTop ℕ) ⊤ r := by
    refine ⟨hr_pos, P.I \ P.X.I, P.measurableSet_diff, sdiff_subset, ?_, hsub, hsub, ?_, ?_⟩
    · change J ⊆ P.I \ (P.I \ P.X.I)
      rw [hdiff_eq]; exact hJ
    · rw [P.ae_defined]; exact zero_le
    · refine ⟨fun t ht => diagCoupling (P.mu t (hsub ht)),
        fun t ht => isCoupling_diagCoupling (P.mu t (hsub ht)),
        fun s t hs ht hst => ?_⟩
      have hzero :
          (fun p : P.X.Slice t × P.X.Slice t =>
            wassersteinOne
              ((SeqPairCorrespondence.reflOver P).pushNu (i : WithTop ℕ) p.1.1 s
                (hsub hs) (hst.trans_eq p.1.2.symm))
              ((SeqPairCorrespondence.reflOver P).pushNu ⊤ p.2.1 s
                (hsub hs) (hst.trans_eq p.2.2.symm))) =ᵐ[
            (diagCoupling (P.mu t (hsub ht)) : Measure (P.X.Slice t × P.X.Slice t))]
            (fun _ => 0) := by
        rw [eventuallyEq_iff_exists_mem]
        refine ⟨diagonal (P.X.Slice t), ?_, fun p hp => ?_⟩
        · rw [mem_ae_iff]
          exact diagCoupling_compl_diagonal_eq_zero (P.mu t (hsub ht))
        · change p.1 = p.2 at hp
          rcases p with ⟨x₁, x₂⟩
          dsimp only at hp
          subst hp
          exact wassersteinOne_self _
      change (∫⁻ p : P.X.Slice t × P.X.Slice t,
        wassersteinOne
          ((SeqPairCorrespondence.reflOver P).pushNu (i : WithTop ℕ) p.1.1 s
            (hsub hs) (hst.trans_eq p.1.2.symm))
          ((SeqPairCorrespondence.reflOver P).pushNu ⊤ p.2.1 s
            (hsub hs) (hst.trans_eq p.2.2.symm))
        ∂(diagCoupling (P.mu t (hsub ht)) : Measure (P.X.Slice t × P.X.Slice t))) ≤
        ENNReal.ofReal r
      rw [lintegral_congr_ae hzero, lintegral_const, zero_mul]
      exact zero_le
  calc distFWithin (withTopFamily (fun _ : ℕ => P) P)
        (SeqPairCorrespondence.reflOver P) J (i : WithTop ℕ) ⊤
      ≤ ENNReal.ofReal r := iInf₂_le r hbound
    _ = min c 1 :=
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1))
    _ ≤ c := min_le_left c 1

/-- Sanity lemma: the constant sequence $P_i = P$ $\mathbb{F}$-converges to $P$ within the
identity correspondence `SeqPairCorrespondence.reflOver P` uniformly over any
$J \subseteq P.X.I$. -/
theorem fConvergesWithin_const (P : MetricFlowPair.{u})
    {J : Set ℝ} (hJ : P.IsFullyDefinedOver J) :
    FConvergesWithin (fun _ : ℕ => P) P (SeqPairCorrespondence.reflOver P) J where
  measure_diff_I'' := by
    change volume (P.I \ P.I) = 0
    rw [sdiff_self, measure_empty]
  fullyDefined_lim := hJ
  corrDefined_lim := hJ
  eventually_defined := Eventually.of_forall fun _ => ⟨hJ, hJ⟩
  tendsto_distFWithin := by
    simp_rw [distFWithin_seqReflOver_eq_zero P hJ]
    exact tendsto_const_nhds

/-! ### Convergence of conjugate heat flows and points (Definitions 6.13, 6.17, 6.19) -/

/-- Convergence of conjugate heat flows $(\mu^i_t)_{t \in I^i_*}$ to
$(\mu^\infty_t)_{t \in I^\infty_*}$ within a correspondence $\mathfrak{C}$, uniform over
$J \subseteq \mathbb{R}$ (Bamler, Invent. Math. 233 (2023), Definition 6.13, eq. (6.5), p. 1195;
arXiv:2008.09298v2, Definition 6.13, `Def_CHF_convergence_within_CF`, lines 3612--3626):
$J \subseteq I^i_*$ for $i = \infty$ and large $i \in \mathbb{N}$, and there exist measurable
subsets $E_i \subseteq I''$ ($i \in \mathbb{N}$) such that:
(1) $J \cap I^\infty_* \subseteq (I^i_* \cap I'') \setminus E_i =
(I^\infty_* \cap I'') \setminus E_i \subseteq I^{\prime\prime, i} \cap I^{\prime\prime, \infty}$
for large $i$;
(2) $|E_i| \to 0$;
(3) $\sup_{t \in (I^\infty_* \cap I'') \setminus E_i}
d_{W_1}^{Z_t}((\varphi^i_t)_* \mu^i_t, (\varphi^\infty_t)_* \mu^\infty_t) \to 0$. -/
structure ConjHeatFlowConvergesWithin
    {X : ℕ → MetricFlow.{u}} {X_lim : MetricFlow.{u}}
    (C : SeqCorrespondence X X_lim) (J : Set ℝ)
    (I_star : ℕ → Set ℝ) (I_star_lim : Set ℝ)
    (μ : ∀ (i : ℕ) (t : ℝ), t ∈ I_star i → ProbabilityMeasure ((X i).Slice t))
    (μ_lim : ∀ (t : ℝ), t ∈ I_star_lim → ProbabilityMeasure (X_lim.Slice t)) : Prop where
  /-- Each $(\mu^i_t)_{t \in I^i_*}$ is a conjugate heat flow on $\mathcal{X}^i$. -/
  isConjHeatFlow_seq : ∀ i : ℕ, (X i).IsConjHeatFlow (I_star i) (μ i)
  /-- $(\mu^\infty_t)_{t \in I^\infty_*}$ is a conjugate heat flow on $\mathcal{X}^\infty$. -/
  isConjHeatFlow_lim : X_lim.IsConjHeatFlow I_star_lim μ_lim
  /-- $J \subseteq I^\infty_*$. -/
  subset_lim : J ⊆ I_star_lim
  /-- $J \subseteq I^i_*$ for large $i \in \mathbb{N}$. -/
  eventually_subset_seq : ∀ᶠ i : ℕ in atTop, J ⊆ I_star i
  /-- For every $\varepsilon > 0$, eventually there is a measurable $E_i \subseteq I''$ with
  $|E_i| \le \varepsilon$ and $\sup_{t \in (I^\infty_* \cap I'') \setminus E_i} d_{W_1}^{Z_t} \le
  \varepsilon$. -/
  eventually_w1_close :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        ∃ E : Set ℝ,
          MeasurableSet E ∧
          E ⊆ C.I'' ∧
          volume E ≤ ENNReal.ofReal ε ∧
          J ∩ I_star_lim ⊆ (I_star_lim ∩ C.I'') \ E ∧
          (I_star i ∩ C.I'') \ E = (I_star_lim ∩ C.I'') \ E ∧
          ∃ (hi : (I_star_lim ∩ C.I'') \ E ⊆ C.I''_i (i : WithTop ℕ))
            (hlim : (I_star_lim ∩ C.I'') \ E ⊆ C.I''_i ⊤)
            (hstar_i : (I_star_lim ∩ C.I'') \ E ⊆ I_star i),
            ∀ (t : ℝ) (ht : t ∈ (I_star_lim ∩ C.I'') \ E),
              wassersteinOne
                (C.pushProba (i : WithTop ℕ) t (hi ht) (μ i t (hstar_i ht)))
                (C.pushProba ⊤ t (hlim ht) (μ_lim t ht.1.1)) ≤
                ENNReal.ofReal ε

/-- Convergence of conjugate heat flows $(\mu^i_t)_{t \in I^i_*}$ to
$(\mu^\infty_t)_{t \in I^\infty_*}$ within $\mathfrak{C}$ on compact time-intervals, uniform over
$J$ (Bamler, Invent. Math. 233 (2023), Definition 6.13, p. 1195; arXiv:2008.09298v2, line 3623):
for every compact subinterval $I_0 = [a, b] \subseteq I^\infty_*$ ($a \le b$), the convergence
holds after replacing $\mathfrak{C}, J$ with $\mathfrak{C}|_{I'' \cap I_0}, J \cap I_0$. -/
def ConjHeatFlowConvergesOnCompactIntervalsWithin
    {X : ℕ → MetricFlow.{u}} {X_lim : MetricFlow.{u}}
    (C : SeqCorrespondence X X_lim) (J : Set ℝ)
    (I_star : ℕ → Set ℝ) (I_star_lim : Set ℝ)
    (μ : ∀ (i : ℕ) (t : ℝ), t ∈ I_star i → ProbabilityMeasure ((X i).Slice t))
    (μ_lim : ∀ (t : ℝ), t ∈ I_star_lim → ProbabilityMeasure (X_lim.Slice t)) : Prop :=
  (∀ i : ℕ, (X i).IsConjHeatFlow (I_star i) (μ i)) ∧
  X_lim.IsConjHeatFlow I_star_lim μ_lim ∧
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ I_star_lim →
    (∀ᶠ i : ℕ in atTop, J ∩ Icc a b ⊆ I_star i ∩ Icc a b) ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        ∃ E : Set ℝ,
          MeasurableSet E ∧
          E ⊆ C.I'' ∩ Icc a b ∧
          volume E ≤ ENNReal.ofReal ε ∧
          J ∩ Icc a b ⊆ (C.I'' ∩ Icc a b) \ E ∧
          (I_star i ∩ (C.I'' ∩ Icc a b)) \ E = (C.I'' ∩ Icc a b) \ E ∧
          ∃ (hi : (C.I'' ∩ Icc a b) \ E ⊆ C.I''_i (i : WithTop ℕ))
            (hlim : (C.I'' ∩ Icc a b) \ E ⊆ C.I''_i ⊤)
            (hstar_i : (C.I'' ∩ Icc a b) \ E ⊆ I_star i)
            (hstar_lim : (C.I'' ∩ Icc a b) \ E ⊆ I_star_lim),
            ∀ (t : ℝ) (ht : t ∈ (C.I'' ∩ Icc a b) \ E),
              wassersteinOne
                (C.pushProba (i : WithTop ℕ) t (hi ht) (μ i t (hstar_i ht)))
                (C.pushProba ⊤ t (hlim ht) (μ_lim t (hstar_lim ht))) ≤
                ENNReal.ofReal ε

/-- The backward conjugate heat kernel flow
$(\nu_{x; t})_{t \in I' \cap (-\infty, \mathfrak{t}(x))}$ based at a point $x \in \mathcal{X}$ on
the strict past $I' \cap (-\infty, \mathfrak{t}(x))$ (Bamler, Invent. Math. 233 (2023),
Proposition 3.16(a) and Definition 6.17, pp. 1146, 1196; arXiv:2008.09298v2, line 3668). -/
def MetricFlow.pastConjHeatKernelFlow (X : MetricFlow.{u}) (x : X.X)
    (t : ℝ) (ht : t ∈ X.I ∩ Iio (X.tf x)) : ProbabilityMeasure (X.Slice t) :=
  X.nu x t ht.1 ht.2.le

/-- For any point $x \in \mathcal{X}$, $(\nu_{x; t})_{t \in I' \cap (-\infty, \mathfrak{t}(x))}$ is
a conjugate heat flow on $\mathcal{X}$ (by the reproduction formula, Property (7) of
`MetricFlow`). -/
theorem MetricFlow.isConjHeatFlow_pastConjHeatKernelFlow (X : MetricFlow.{u}) (x : X.X) :
    X.IsConjHeatFlow (X.I ∩ Iio (X.tf x)) (X.pastConjHeatKernelFlow x) where
  subset := inter_subset_left
  reproduction := fun s t hs ht hst S hS =>
    X.reproduction s t (X.tf x) hs.1 ht.1 (X.tf_mem x) hst ht.2.le ⟨x, rfl⟩ S hS

/-- Convergence of a sequence of points $x_i \in \mathcal{X}^i$ to
$x_\infty \in \mathcal{X}^\infty$ within a correspondence $\mathfrak{C}$, uniform over $J$:
$x_i \xrightarrow[i \to \infty]{\mathfrak{C}, J} x_\infty$
(Bamler, Invent. Math. 233 (2023), Definition 6.17, eq. (6.7), p. 1196;
arXiv:2008.09298v2, Definition 6.17, `Def_convergence_PP_measure`, lines 3661--3669).
By Definition 6.17, this is equivalent to $T_i := \mathfrak{t}_i(x_i) \to T_\infty :=
\mathfrak{t}_\infty(x_\infty)$ and convergence on compact time-intervals of the conjugate heat
kernel flows $(\nu^i_{x_i; t})_{t \in I^{\prime, i} \cap (-\infty, T_i)}$ to
$(\nu^\infty_{x_\infty; t})_{t \in I^{\prime, \infty} \cap (-\infty, T_\infty)}$ within
$\mathfrak{C}$ uniform over $J$. -/
structure PointConvergesWithin
    {X : ℕ → MetricFlow.{u}} {X_lim : MetricFlow.{u}}
    (C : SeqCorrespondence X X_lim) (J : Set ℝ)
    (x : ∀ i : ℕ, (X i).X) (x_lim : X_lim.X) : Prop where
  /-- $T_i := \mathfrak{t}_i(x_i) \to T_\infty := \mathfrak{t}_\infty(x_\infty)$. -/
  tendsto_tf : Tendsto (fun i : ℕ => (X i).tf (x i)) atTop (𝓝 (X_lim.tf x_lim))
  /-- $(\nu^i_{x_i; t})_{t \in I^{\prime, i} \cap (-\infty, T_i)}$ converges on compact time
  intervals to $(\nu^\infty_{x_\infty; t})_{t \in I^{\prime, \infty} \cap (-\infty, T_\infty)}$
  within $\mathfrak{C}$ uniform over $J$. -/
  conjHeatKernel_converges :
    ConjHeatFlowConvergesOnCompactIntervalsWithin C J
      (fun i => (X i).I ∩ Iio ((X i).tf (x i)))
      (X_lim.I ∩ Iio (X_lim.tf x_lim))
      (fun i => (X i).pastConjHeatKernelFlow (x i))
      (X_lim.pastConjHeatKernelFlow x_lim)

/-- Strict convergence of a sequence of points $x_i \in \mathcal{X}^i_T$ at a common time
$T \in I''$ to $x_\infty \in \mathcal{X}^\infty_T$ within a correspondence $\mathfrak{C}$
(Bamler, Invent. Math. 233 (2023), Definition 6.19, p. 1196; arXiv:2008.09298v2,
`Def_convergence_CHF_within_CF_strict`, lines 3680--3686):
$\varphi^i_T(x_i) \to \varphi^\infty_T(x_\infty)$ in $(Z_T, d^Z_T)$. -/
structure PointStrictlyConvergesWithin
    {X : ℕ → MetricFlow.{u}} {X_lim : MetricFlow.{u}}
    (C : SeqCorrespondence X X_lim) (T : ℝ)
    (x : ∀ i : ℕ, (X i).Slice T) (x_lim : X_lim.Slice T) : Prop where
  /-- $T \in I^{\prime\prime, \infty}$. -/
  mem_lim : T ∈ C.I''_i ⊤
  /-- $T \in I^{\prime\prime, i}$ for all $i$. -/
  mem_seq : ∀ i : ℕ, T ∈ C.I''_i (i : WithTop ℕ)
  /-- $\varphi^i_T(x_i) \to \varphi^\infty_T(x_\infty)$ in $Z_T$. -/
  tendsto_phi :
    Tendsto (fun i : ℕ => C.phi (i : WithTop ℕ) T (mem_seq i) (x i))
      atTop (𝓝 (C.phi ⊤ T mem_lim x_lim))

/-- The canonical identity `SeqCorrespondence` for a constant sequence of metric flows
`fun _ : ℕ => P.X` and limit `P.X` over `P.I`. -/
def SeqCorrespondence.reflOver (P : MetricFlowPair.{u}) :
    SeqCorrespondence (fun _ : ℕ => P.X) P.X where
  I'' := P.I
  Z := P.X.Slice
  metric := P.X.metric
  measurable := P.X.measurable
  borel := P.X.borel
  complete := P.X.complete
  separable := P.X.separable
  I''_i := fun _ => P.X.I
  subset_I'' := fun idx _ ht => by
    cases idx <;> exact ⟨ht, P.subset_I ht⟩
  phi := fun idx _ _ => by
    cases idx <;> exact _root_.id
  isometry_phi := fun idx _ _ => by
    cases idx <;> exact isometry_id

/-- Sanity lemma: a constant sequence of points $x_i = x$ in a constant metric flow sequence
$\mathcal{X}^i = \mathcal{X}$ converges to $x$ within the identity correspondence
`SeqCorrespondence.reflOver P` (with $J = \emptyset$). -/
theorem pointConvergesWithin_const (P : MetricFlowPair.{u}) (x : P.X.X) :
    PointConvergesWithin (SeqCorrespondence.reflOver P) ∅ (fun _ : ℕ => x) x where
  tendsto_tf := tendsto_const_nhds
  conjHeatKernel_converges := by
    refine ⟨fun _ => P.X.isConjHeatFlow_pastConjHeatKernelFlow x,
      P.X.isConjHeatFlow_pastConjHeatKernelFlow x, fun a b hab hsub => ?_⟩
    refine ⟨Eventually.of_forall fun _ => by simp, fun ε hε => Eventually.of_forall fun i => ?_⟩
    have hIcc_I : Icc a b ⊆ P.X.I := fun t ht => (hsub ht).1
    have hIcc_P : Icc a b ⊆ P.I := hIcc_I.trans P.subset_I
    have hinter_eq : (SeqCorrespondence.reflOver P).I'' ∩ Icc a b = Icc a b :=
      inter_eq_right.mpr hIcc_P
    refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp, by simp, ?_, ?_⟩
    · rw [hinter_eq, sdiff_empty, sdiff_empty, inter_eq_right.mpr hsub]
    · have h₁ : ((SeqCorrespondence.reflOver P).I'' ∩ Icc a b) \ ∅ ⊆ P.X.I := by
        rw [hinter_eq, sdiff_empty]; exact hIcc_I
      have h₂ : ((SeqCorrespondence.reflOver P).I'' ∩ Icc a b) \ ∅ ⊆ P.X.I ∩ Iio (P.X.tf x) := by
        rw [hinter_eq, sdiff_empty]; exact hsub
      refine ⟨h₁, h₁, h₂, h₂, fun t ht => ?_⟩
      have heq :
          (SeqCorrespondence.reflOver P).pushProba (i : WithTop ℕ) t (h₁ ht)
            (P.X.pastConjHeatKernelFlow x t (h₂ ht)) =
          (SeqCorrespondence.reflOver P).pushProba ⊤ t (h₁ ht)
            (P.X.pastConjHeatKernelFlow x t (h₂ ht)) := rfl
      rw [heq, wassersteinOne_self]
      exact zero_le

/-! ### Parabolic rescaling and tangent flows (BamCompact §6.8, Definition 6.57) -/

namespace MetricFlow

/-- Parabolic rescaling $\mathcal{X}^{-t_0, \lambda}$ of a metric flow $\mathcal{X}$ by scale factor
$\lambda > 0$ about base time $t_0 \in \mathbb{R}$ (Bamler, Invent. Math. 233 (2023), Section 6.8,
p. 1207; arXiv:2008.09298v2, lines 4126--4130): the result of applying a time-shift of $-t_0$ to
$\mathcal{X}$ and then a parabolic rescaling by $\lambda$, so that a point $x \in \mathcal{X}_t$ has
rescaled time $\tilde{\mathfrak{t}}(x) = \lambda^2 (t - t_0)$ and slice distances are scaled by
$\lambda$. Implemented via `MetricFlow.rescale` with shift $-\lambda^2 t_0$. -/
def parabolicRescale (X : MetricFlow.{u}) (lam : ℝ) (hlam : 0 < lam) (t₀ : ℝ) :
    MetricFlow.{u} :=
  X.rescale lam hlam (-(lam ^ 2 * t₀))

/-- Sanity lemma: the rescaled time function of `X.parabolicRescale lam hlam t₀` is
$\tilde{\mathfrak{t}}(x) = \lambda^2 (\mathfrak{t}(x) - t_0)$
(arXiv:2008.09298v2, line 4128). -/
theorem parabolicRescale_tf (X : MetricFlow.{u}) {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) (x : X.X) :
    (X.parabolicRescale lam hlam t₀).tf x = lam ^ 2 * (X.tf x - t₀) := by
  change lam ^ 2 * X.tf x + -(lam ^ 2 * t₀) = lam ^ 2 * (X.tf x - t₀)
  ring

/-- Sanity lemma: a basepoint $x_0$ at time $\mathfrak{t}(x_0) = t_0$ is mapped to rescaled time $0$
under `X.parabolicRescale lam hlam t₀`. -/
@[simp]
theorem parabolicRescale_tf_of_eq (X : MetricFlow.{u}) {lam : ℝ} (hlam : 0 < lam)
    {t₀ : ℝ} {x₀ : X.X} (hx₀ : X.tf x₀ = t₀) :
    (X.parabolicRescale lam hlam t₀).tf x₀ = 0 := by
  rw [X.parabolicRescale_tf hlam t₀ x₀, hx₀, sub_self, mul_zero]

/-- Sanity lemma:
$t' \in (\mathcal{X}^{-t_0, \lambda}).I \iff \lambda^{-2} t' + t_0 \in \mathcal{X}.I$
(arXiv:2008.09298v2, line 4133). -/
theorem mem_parabolicRescale_I_iff (X : MetricFlow.{u}) {lam : ℝ} (hlam : 0 < lam)
    (t₀ t' : ℝ) :
    t' ∈ (X.parabolicRescale lam hlam t₀).I ↔ t' / lam ^ 2 + t₀ ∈ X.I := by
  have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  change (t' - -(lam ^ 2 * t₀)) / lam ^ 2 ∈ X.I ↔ t' / lam ^ 2 + t₀ ∈ X.I
  have heq : (t' - -(lam ^ 2 * t₀)) / lam ^ 2 = t' / lam ^ 2 + t₀ := by
    rw [sub_neg_eq_add, add_div, mul_div_cancel_left₀ t₀ hsq]
  rw [heq]

/-- Sanity lemma: the time domain of `X.parabolicRescale lam hlam t₀` is the image
$\{\lambda^2 (t - t_0) \mid t \in \mathcal{X}.I\}$. -/
theorem parabolicRescale_I_eq_image (X : MetricFlow.{u}) {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) :
    (X.parabolicRescale lam hlam t₀).I = (fun t => lam ^ 2 * (t - t₀)) '' X.I := by
  change rescaleTimeSet X.I lam (-(lam ^ 2 * t₀)) = _
  rw [rescaleTimeSet_eq_image X.I hlam.ne' (-(lam ^ 2 * t₀))]
  congr 1
  ext t
  ring

/-- The conjugate heat kernel flow $(\nu_{x_0; t})_{t \in I' \cap (-\infty, t_0]}$ based at a point
$x_0 \in \mathcal{X}$ on $I' \cap (-\infty, \mathfrak{t}(x_0)]$. -/
def pointedConjHeatFlow (X : MetricFlow.{u}) (x₀ : X.X) :
    ∀ t : ℝ, t ∈ X.I ∩ Iic (X.tf x₀) → ProbabilityMeasure (X.Slice t) :=
  fun t ht => X.nu x₀ t ht.1 ht.2

theorem isConjHeatFlow_pointedConjHeatFlow (X : MetricFlow.{u}) (x₀ : X.X) :
    X.IsConjHeatFlow (X.I ∩ Iic (X.tf x₀)) (X.pointedConjHeatFlow x₀) where
  subset := inter_subset_left
  reproduction := fun s t hs ht hst S hS =>
    X.reproduction s t (X.tf x₀) hs.1 ht.1 (X.tf_mem x₀) hst ht.2 ⟨x₀, rfl⟩ S hS

end MetricFlow

/-- Parabolic rescaling $(P^{-t_0, \lambda})$ of a metric flow pair
$P = (\mathcal{X}, (\mu_t)_{t \in I'})$ by $\lambda > 0$ about base time $t_0 \in \mathbb{R}$
(Bamler, Invent. Math. 233 (2023), Section 6.8, p. 1207; arXiv:2008.09298v2, lines 4127--4130). -/
def MetricFlowPair.parabolicRescale (P : MetricFlowPair.{u}) (lam : ℝ) (hlam : 0 < lam)
    (t₀ : ℝ) : MetricFlowPair.{u} :=
  letI : Fact (0 < lam) := ⟨hlam⟩
  let s₀ : ℝ := -(lam ^ 2 * t₀)
  have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  { I := MetricFlow.rescaleTimeSet P.I lam s₀
    X := P.X.parabolicRescale lam hlam t₀
    subset_I := fun _ ht => P.subset_I ht
    measurableSet_diff :=
      ((measurable_id.sub measurable_const).div_const (lam ^ 2)) P.measurableSet_diff
    ae_defined := by
      have hpre :
          MetricFlow.rescaleTimeSet P.I lam s₀ \ (P.X.parabolicRescale lam hlam t₀).I =
            (· + -s₀) ⁻¹' ((· * (lam ^ 2)⁻¹) ⁻¹' (P.I \ P.X.I)) := by
        ext t'
        change ((t' - s₀) / lam ^ 2 ∈ P.I ∧ (t' - s₀) / lam ^ 2 ∉ P.X.I) ↔
          (t' + -s₀) * (lam ^ 2)⁻¹ ∈ P.I \ P.X.I
        rw [← sub_eq_add_neg, ← div_eq_mul_inv]
        rfl
      rw [hpre, measure_preimage_add_right,
        Real.volume_preimage_mul_right (inv_ne_zero hsq), P.ae_defined, mul_zero]
    mu := fun t' ht' =>
      let e := (P.X.rescaleSliceMeasurableEquiv lam s₀ t').symm
      @mapProba _ _ (P.X.measurable (MetricFlow.origTime lam s₀ t'))
        (P.X.instMeasurableSpaceRescaleSlice lam s₀ t')
        (P.mu (MetricFlow.origTime lam s₀ t') ht') e e.measurable
    isConjHeatFlow := by
      refine ⟨Subset.rfl, fun s' t' hs' ht' hst' S hS => ?_⟩
      let s := MetricFlow.origTime lam s₀ s'
      let t := MetricFlow.origTime lam s₀ t'
      have hst : s ≤ t :=
        div_le_div_of_nonneg_right (sub_le_sub_right hst' s₀) (sq_nonneg lam)
      let es := P.X.rescaleSliceMeasurableEquiv lam s₀ s'
      let et := P.X.rescaleSliceMeasurableEquiv lam s₀ t'
      have hS' : MeasurableSet (es.symm ⁻¹' S) := es.symm.measurable hS
      change ((P.mu s hs' : Measure (P.X.Slice s)).map es.symm) S =
        ∫⁻ x : P.X.RescaleSlice lam s₀ t',
          ((P.X.nu x.1 s hs' _ : Measure (P.X.Slice s)).map es.symm) S
          ∂((P.mu t ht' : Measure (P.X.Slice t)).map et.symm)
      rw [Measure.map_apply es.symm.measurable hS]
      have hrep := P.isConjHeatFlow.reproduction s t hs' ht' hst (es.symm ⁻¹' S) hS'
      rw [hrep, et.symm.measurableEmbedding.lintegral_map]
      congr 1
      ext x
      exact (Measure.map_apply es.symm.measurable hS).symm
    fullSupport := fun t' ht' => by
      let e := (P.X.rescaleSliceHomeomorph lam s₀ t').symm
      exact @support_map_homeomorph_eq_univ _ _
        (P.X.metric (MetricFlow.origTime lam s₀ t')).toUniformSpace.toTopologicalSpace
        (P.X.measurable (MetricFlow.origTime lam s₀ t'))
        (P.X.borel (MetricFlow.origTime lam s₀ t'))
        (P.X.instMetricSpaceRescaleSlice lam s₀ t').toUniformSpace.toTopologicalSpace
        (P.X.instMeasurableSpaceRescaleSlice lam s₀ t')
        (P.X.instBorelSpaceRescaleSlice lam s₀ t')
        (P.mu (MetricFlow.origTime lam s₀ t') ht' : Measure _)
        (P.fullSupport (MetricFlow.origTime lam s₀ t') ht') e }

/-- Predicate stating that a metric flow pair $P_k$ over $(-\infty, 0]$ is the parabolically
rescaled flow $(\mathcal{X}^{-t_0, \lambda}_{I'_k}, (\nu^{-t_0, \lambda}_{x_0; t})_{t \in I'_k})$
of a metric flow $\mathcal{X}$ centered at a base point $x_0 \in \mathcal{X}_{t_0}$
($t_0 = \mathfrak{t}(x_0)$) at scale $\lambda > 0$ (Bamler, Invent. Math. 233 (2023),
Definition 6.57, p. 1207; arXiv:2008.09298v2, `Def_tangent_cone`, lines 4131--4135):
$P_k$ is a metric flow pair over $(-\infty, 0]$ whose underlying metric flow is flow-isometric via
$\varphi$ to the restriction of $\mathcal{X}^{-t_0, \lambda}$ to $P_k.X.I \subseteq
(\mathcal{X}^{-t_0, \lambda}).I \cap (-\infty, 0]$ and whose conjugate heat flow measures
$P_k.\mathrm{mu}$ are the rescaled conjugate heat kernels $\nu_{x_0; t}^{-t_0, \lambda}$ of the
base point $x_0$. -/
structure IsParabolicRescaledPointedPair (X : MetricFlow.{u}) (x₀ : X.X)
    (lam : ℝ) (hlam : 0 < lam) (P_k : MetricFlowPair.{u}) : Prop where
  /-- The ambient time domain of the rescaled pair is $(-\infty, 0]$. -/
  I_eq : P_k.I = Iic 0
  /-- The rescaled flow embeds isometrically into $\mathcal{X}^{-t_0, \lambda}$ with base point
  corresponding to $x_0$ at rescaled time $0$ and conjugate heat flow given by the conjugate heat
  kernel at $x_0$. -/
  exists_isometry :
    let X_res := X.parabolicRescale lam hlam (X.tf x₀)
    ∃ (hI : P_k.X.I ⊆ X_res.I)
      (φ : P_k.X.X → (X_res.restrict P_k.X.I hI).X)
      (_hφ : IsFlowIsometry P_k.X (X_res.restrict P_k.X.I hI) φ)
      (x_base : P_k.X.X),
      (φ x_base).1 = x₀ ∧
      P_k.X.tf x_base = 0 ∧
      ∀ (t : ℝ) (ht : t ∈ P_k.X.I) (hle : t ≤ P_k.X.tf x_base),
        P_k.mu t ht = P_k.X.nu x_base t ht hle

/-- A metric flow pair
$P_\infty = (\mathcal{X}^\infty, (\nu^\infty_{x_{\max}; t})_{t \in I^{\prime, \infty}}) \in
\mathbb{F}^*_{(-\infty, 0]}$ is a **tangent flow** of a metric flow $\mathcal{X}$ at a point
$x_0 \in \mathcal{X}_{t_0}$ ($t_0 = \mathfrak{t}(x_0)$) if there exists a sequence of scales
$\lambda_k > 0$ with $\lambda_k \to \infty$ such that the parabolic rescalings
$(\mathcal{X}^{-t_0, \lambda_k}, (\nu_{x_0; t}^{-t_0, \lambda_k}))$ centered at $x_0$
$\mathbb{F}$-converge to $P_\infty$ on compact time-intervals within some correspondence
$\mathfrak{C}$ (Bamler, Invent. Math. 233 (2023), Definition 6.57 and Remark 6.58, p. 1207;
arXiv:2008.09298v2, `Def_tangent_cone` and `Rmk_tangent_cones_conv_within`, lines 4131--4139). -/
def IsTangentFlow (X : MetricFlow.{u}) (x₀ : X.X)
    (P_lim : MetricFlowPair.{u}) : Prop :=
  P_lim.I = Iic 0 ∧
  P_lim.IsPointedAtMax {0} 0 ∧
  ∃ (lam : ℕ → ℝ) (hlam : ∀ k : ℕ, 0 < lam k)
    (P_seq : ℕ → MetricFlowPair.{u}),
    Tendsto lam atTop atTop ∧
    (∀ k : ℕ, IsParabolicRescaledPointedPair X x₀ (lam k) (hlam k) (P_seq k)) ∧
    ∃ C : SeqPairCorrespondence P_seq P_lim,
      FConvergesOnCompactIntervalsWithin P_seq P_lim C ∅

/-- A metric flow pair $P_\infty \in \mathbb{F}^*_{(-\infty, 0]}$ is a **tangent flow at infinity**
of a metric flow $\mathcal{X}$ at a point $x_0 \in \mathcal{X}_{t_0}$ ($t_0 = \mathfrak{t}(x_0)$)
if there exists a sequence of scales $\lambda_k > 0$ with $\lambda_k \to 0$ such that the parabolic
rescalings $(\mathcal{X}^{-t_0, \lambda_k}, (\nu_{x_0; t}^{-t_0, \lambda_k}))$ centered at $x_0$
$\mathbb{F}$-converge to $P_\infty$ on compact time-intervals within some correspondence
$\mathfrak{C}$ (Bamler, Invent. Math. 233 (2023), Definition 6.57, p. 1207;
arXiv:2008.09298v2, line 4134). -/
def IsTangentFlowAtInfty (X : MetricFlow.{u}) (x₀ : X.X)
    (P_lim : MetricFlowPair.{u}) : Prop :=
  P_lim.I = Iic 0 ∧
  P_lim.IsPointedAtMax {0} 0 ∧
  ∃ (lam : ℕ → ℝ) (hlam : ∀ k : ℕ, 0 < lam k)
    (P_seq : ℕ → MetricFlowPair.{u}),
    Tendsto lam atTop (𝓝 0) ∧
    (∀ k : ℕ, IsParabolicRescaledPointedPair X x₀ (lam k) (hlam k) (P_seq k)) ∧
    ∃ C : SeqPairCorrespondence P_seq P_lim,
      FConvergesOnCompactIntervalsWithin P_seq P_lim C ∅

/-- A metric flow pair $P = (\mathcal{X}, (\mu_t)_{t \in I'})$ is a metric soliton if
$(\mathcal{X}, \mu)$ admits a `MetricSolitonModel` (reusing
`DifferentialGeometry.RicciFlow.IsMetricSoliton` from
`DGExt.Geometry.Flow.RicciFlow.MetricFlow.Defs`, Definition 3.42 / arXiv Definition 3.57,
lines 1652--1661). -/
def MetricFlowPair.IsMetricSoliton (P : MetricFlowPair.{u}) : Prop :=
  DifferentialGeometry.RicciFlow.IsMetricSoliton P.X P.mu

/-- A metric flow pair $P = (\mathcal{X}, (\mu_t)_{t \in I'})$ defined over an interval including
or approaching $0$ is a metric soliton on negative times $I' \cap (-\infty, 0)$ if its restriction
to $I' \cap (-\infty, 0)$ is a metric soliton (Bamler, Invent. Math. 233 (2023), p. 1158;
arXiv:2008.09298v2, line 1663). -/
def MetricFlowPair.IsMetricSolitonOnNeg (P : MetricFlowPair.{u}) : Prop :=
  let I_neg := P.X.I ∩ Iio 0
  let X_neg := P.X.restrict I_neg inter_subset_left
  let μ_neg : ∀ t : ℝ, t ∈ X_neg.I → ProbabilityMeasure (X_neg.Slice t) :=
    fun t ht =>
      let e := (P.X.restrictSliceMeasurableEquiv I_neg t ht).symm
      @mapProba _ _ (P.X.measurable t) (P.X.instMeasurableSpaceRestrictSlice I_neg t)
        (P.mu t ht.1) e e.measurable
  DifferentialGeometry.RicciFlow.IsMetricSoliton X_neg μ_neg

end DifferentialGeometry.RicciFlow

end
