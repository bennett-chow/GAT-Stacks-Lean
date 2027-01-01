module

public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Defs

/-!
# Basic properties of metric flows, flow isometries, `H`-centers, rescaling, and non-vacuity

This file establishes the foundational results for Section 3 (`\section{Metric Flows}`) of
R. H. Bamler, *Compactness theory of the space of Super Ricci flows*, Invent. Math. 233 (2023),
1121--1277 (pp. 1141--1162; arXiv:2008.09298v2, lines 904--1820):

* Natural topology and $P^*$-parabolic neighborhoods (Proposition 3.34 opening, p. 1152; arXiv
  Proposition 3.32, line 1451): `naturalTopology` is a `TopologicalSpace` on `X.X`, with explicit
  characterizations of open sets, closure under finite intersections and arbitrary unions, and
  membership and monotonicity properties of `pStarNbhd` and `pStarBall`.
* Flow isometries (Definition 3.7, p. 1144; arXiv lines 1019--1025): `IsFlowIsometry` is reflexive
  (`IsFlowIsometry.refl`), symmetric (`IsFlowIsometry.symm_of_equiv`, `IsFlowIsometry.symm`), and
  transitive (`IsFlowIsometry.trans`), inducing an equivalence relation `FlowIsometric` on metric
  flows (`flowIsometric_equivalence`).
* $W_1$ distance bound for $H$-centers (`IsHCenter.wassersteinOne_le`, eq. (3.8), p. 1149; arXiv
  line 1287): if $z \in \mathcal{X}_s$ is an $H$-center of $x \in \mathcal{X}$, then
  $d_{W_1}^{\mathcal{X}_s}(\delta_z, \nu_{x; s}) \le \sqrt{H(\mathfrak{t}(x) - s)}$, proved via
  `wassersteinOne_sq_le_variance`.
* Parabolic rescaling and time-shift of a metric flow (`MetricFlow.rescale`, Lemma 3.4, p. 1143;
  arXiv lines 982--986): for $\lambda > 0$ and $t_0 \in \mathbb{R}$, replacing $\mathfrak{t}$ by
  $\lambda^2 \mathfrak{t} + t_0$ and scaling slice metrics by $\lambda$ yields a metric flow over
  $\lambda^2 I + t_0$.
* Non-vacuity witness (`pointMetricFlow`, `pointMetricFlowReal`, `pointMetricFlow_isHConcentrated`):
  the 1-point metric flow over any $I \subseteq \mathbb{R}$ (in particular over $\mathbb{R}$) is a
  `MetricFlow` and is $H$-concentrated for every $H \ge 0$.
* Formalized counterexample to unconditional 1-step $L^2$ tensorization of Definition 3.1(6) over
  discrete time domains (`twoPointPhiLipschitz_counterexample`, `counterexampleFlow`,
  `not_counterexampleFlow_prodPhiLipschitz`, `not_forall_prodPhiLipschitz`): a concrete
  `MetricFlow` over $I = \{0, 1\}$ whose Cartesian product with itself violates `ProdPhiLipschitz`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow

universe u

namespace MetricFlow

/-! ### Natural topology and $P^*$-parabolic neighborhoods -/

/-- Proposition 3.34 opening (Bamler, Invent. Math. 233 (2023), p. 1152; arXiv:2008.09298v2,
Proposition 3.32, line 1451): the natural topology `X.naturalTopology` is a `TopologicalSpace`
on `X.X` whose open sets are exactly those satisfying `X.IsNaturalOpen`. -/
theorem isOpen_naturalTopology_iff (X : MetricFlow.{u}) (U : Set X.X) :
    @IsOpen X.X X.naturalTopology U ↔ X.IsNaturalOpen U :=
  Iff.rfl

/-- The whole space $\mathcal{X}$ is open in the natural topology. -/
theorem isNaturalOpen_univ (X : MetricFlow.{u}) : X.IsNaturalOpen univ :=
  @isOpen_univ X.X X.naturalTopology

/-- The empty set $\emptyset \subseteq \mathcal{X}$ is open in the natural topology. -/
theorem isNaturalOpen_empty (X : MetricFlow.{u}) : X.IsNaturalOpen ∅ :=
  @isOpen_empty X.X X.naturalTopology

/-- The intersection of two naturally open subsets of a metric flow is naturally open. -/
theorem IsNaturalOpen.inter {X : MetricFlow.{u}} {U V : Set X.X}
    (hU : X.IsNaturalOpen U) (hV : X.IsNaturalOpen V) :
    X.IsNaturalOpen (U ∩ V) :=
  @IsOpen.inter X.X X.naturalTopology U V hU hV

/-- The union of any collection of naturally open subsets of a metric flow is naturally open. -/
theorem isNaturalOpen_sUnion {X : MetricFlow.{u}} {S : Set (Set X.X)}
    (hS : ∀ U ∈ S, X.IsNaturalOpen U) :
    X.IsNaturalOpen (⋃₀ S) :=
  @isOpen_sUnion X.X X.naturalTopology S hS

/-- The indexed union of naturally open subsets of a metric flow is naturally open. -/
theorem isNaturalOpen_iUnion {X : MetricFlow.{u}} {ι : Sort*} {U : ι → Set X.X}
    (hU : ∀ i, X.IsNaturalOpen (U i)) :
    X.IsNaturalOpen (⋃ i, U i) :=
  @isOpen_iUnion X.X ι X.naturalTopology U hU

/-- Every point $x \in \mathcal{X}$ belongs to its own $P^*$-parabolic neighborhood
$P^*(x; A, -T^-, T^+)$ whenever $A > 0$, $T^-, T^+ \ge 0$, and $\mathfrak{t}(x) - T^- \in I$. -/
theorem self_mem_pStarNbhd (X : MetricFlow.{u}) (x : X.X) {A T_minus T_plus : ℝ}
    (hA : 0 < A) (hTm : 0 ≤ T_minus) (hTp : 0 ≤ T_plus) (hs : X.tf x - T_minus ∈ X.I) :
    x ∈ X.pStarNbhd x A T_minus T_plus := by
  have hst : X.tf x - T_minus ≤ X.tf x := sub_le_self (X.tf x) hTm
  refine ⟨⟨hst, le_add_of_nonneg_right hTp⟩, hs, hst, hst, ?_⟩
  rw [wassersteinOne_self]
  exact ENNReal.ofReal_pos.mpr hA

/-- Every point $x \in \mathcal{X}$ belongs to its own $P^*$-parabolic ball $P^*(x; r)$ whenever
$r > 0$ and $\mathfrak{t}(x) - r^2 \in I$. -/
theorem self_mem_pStarBall (X : MetricFlow.{u}) (x : X.X) {r : ℝ}
    (hr : 0 < r) (hs : X.tf x - r ^ 2 ∈ X.I) :
    x ∈ X.pStarBall x r :=
  X.self_mem_pStarNbhd x hr (sq_nonneg r) (sq_nonneg r) hs

/-- Monotonicity of $P^*(x; A, -T^-, T^+)$ in the spatial radius $A$ and forward duration $T^+$. -/
theorem pStarNbhd_mono (X : MetricFlow.{u}) (x : X.X) {A₁ A₂ T_minus T_plus₁ T_plus₂ : ℝ}
    (hA : A₁ ≤ A₂) (hTp : T_plus₁ ≤ T_plus₂) :
    X.pStarNbhd x A₁ T_minus T_plus₁ ⊆ X.pStarNbhd x A₂ T_minus T_plus₂ := by
  rintro x' ⟨⟨ht₁, ht₂⟩, hs, hst, hst', hw⟩
  refine ⟨⟨ht₁, ht₂.trans (add_le_add_right hTp (X.tf x))⟩, hs, hst, hst', ?_⟩
  exact hw.trans_le (ENNReal.ofReal_le_ofReal hA)

/-- The backward parabolic ball $P^{*-}(x; r)$ is contained in the two-sided parabolic ball
$P^*(x; r)$. -/
theorem pStarBallMinus_subset_pStarBall (X : MetricFlow.{u}) (x : X.X) (r : ℝ) :
    X.pStarBallMinus x r ⊆ X.pStarBall x r :=
  X.pStarNbhd_mono x le_rfl (sq_nonneg r)

/-- Monotonicity of `nu` under point equality. -/
theorem nu_congr_point (X : MetricFlow.{u}) {x₁ x₂ : X.X} (hx : x₁ = x₂)
    (s : ℝ) (hs : s ∈ X.I) (hst : s ≤ X.tf x₁) :
    X.nu x₁ s hs hst = X.nu x₂ s hs (hst.trans_eq (congrArg X.tf hx)) := by
  subst hx
  rfl

/-- Mutual absolute continuity of conjugate heat kernels at the same time (Bamler, Invent. Math.
233 (2023), Proposition 3.15(a) and Proposition 3.18(a), pp. 1146--1147; arXiv:2008.09298v2,
Proposition 3.11(a) and Proposition 3.12(a), lines 1149, 1169--1170, 1197): for any $s < t$ in $I$,
$x_1, x_2 \in \mathcal{X}_t$, and any Borel set $S \subseteq \mathcal{X}_s$,
$\nu_{x_1; s}(S) = 0 \iff \nu_{x_2; s}(S) = 0$. -/
theorem nu_apply_eq_zero_iff (X : MetricFlow.{u}) {s t : ℝ} (hs : s ∈ X.I) (ht : t ∈ X.I)
    (hst : s < t) (x₁ x₂ : X.Slice t) {S : Set (X.Slice s)} (hS : MeasurableSet S) :
    ((X.nu x₁.1 s hs (hst.le.trans_eq x₁.2.symm) : Measure (X.Slice s)) S) = 0 ↔
      ((X.nu x₂.1 s hs (hst.le.trans_eq x₂.2.symm) : Measure (X.Slice s)) S) = 0 := by
  have haux : ∀ a b : X.Slice t,
      ((X.nu a.1 s hs (hst.le.trans_eq a.2.symm) : Measure (X.Slice s)) S) = 0 →
        ((X.nu b.1 s hs (hst.le.trans_eq b.2.symm) : Measure (X.Slice s)) S) = 0 := by
    intro a b ha
    let u_s : X.Slice s → ℝ := S.indicator (fun _ => (1 : ℝ))
    have hu_meas : Measurable u_s := measurable_const.indicator hS
    have hu_range : ∀ y : X.Slice s, u_s y ∈ Icc (0 : ℝ) 1 := by
      intro y
      by_cases hy : y ∈ S <;> simp [u_s, hy]
    have hint : ∀ x : X.Slice t,
        (∫ y : X.Slice s, u_s y
          ∂(X.nu x.1 s hs (hst.le.trans_eq x.2.symm) : Measure (X.Slice s))) =
        (((X.nu x.1 s hs (hst.le.trans_eq x.2.symm) : Measure (X.Slice s)) S)).toReal := by
      intro x
      simp [u_s, integral_indicator_const _ hS, Measure.real_def]
    rcases X.phi_lipschitz s t hs ht hst 0 le_rfl u_s hu_meas hu_range
        (fun h => False.elim (lt_irrefl 0 h)) with ⟨c, hc⟩ | ⟨f_t, _, hf_eq⟩
    · have hca : c = 0 := by
        rw [← hc a, hint a, ha, ENNReal.toReal_zero]
      have hcb : (((X.nu b.1 s hs (hst.le.trans_eq b.2.symm) :
          Measure (X.Slice s)) S)).toReal = 0 := by
        rw [← hint b, hc b, hca]
      exact (ENNReal.toReal_eq_zero_iff _).mp hcb |>.resolve_right (measure_ne_top _ S)
    · have hfa : bamlerErf (f_t a) = 0 := by
        rw [← hf_eq a, hint a, ha, ENNReal.toReal_zero]
      exact False.elim ((bamlerErf_pos (f_t a)).ne' hfa)
  exact ⟨haux x₁ x₂, haux x₂ x₁⟩

/-- Full-measure equivalence of conjugate heat kernels at the same time (Bamler, Invent. Math.
233 (2023), Proposition 3.18(b), p. 1147; arXiv:2008.09298v2, Proposition 3.12(b), line 1198):
for any $s < t$ in $I$, $x_1, x_2 \in \mathcal{X}_t$, and any Borel set $S \subseteq \mathcal{X}_s$,
$\nu_{x_1; s}(S) = 1 \iff \nu_{x_2; s}(S) = 1$. -/
theorem nu_apply_eq_one_iff (X : MetricFlow.{u}) {s t : ℝ} (hs : s ∈ X.I) (ht : t ∈ X.I)
    (hst : s < t) (x₁ x₂ : X.Slice t) {S : Set (X.Slice s)} (hS : MeasurableSet S) :
    ((X.nu x₁.1 s hs (hst.le.trans_eq x₁.2.symm) : Measure (X.Slice s)) S) = 1 ↔
      ((X.nu x₂.1 s hs (hst.le.trans_eq x₂.2.symm) : Measure (X.Slice s)) S) = 1 := by
  have hprob : ∀ x : X.Slice t,
      ((X.nu x.1 s hs (hst.le.trans_eq x.2.symm) : Measure (X.Slice s)) S) = 1 ↔
        ((X.nu x.1 s hs (hst.le.trans_eq x.2.symm) : Measure (X.Slice s)) Sᶜ) = 0 := by
    intro x
    let μ : Measure (X.Slice s) := X.nu x.1 s hs (hst.le.trans_eq x.2.symm)
    rw [measure_compl hS (measure_ne_top μ S), measure_univ]
    constructor
    · intro h1
      rw [h1, tsub_self]
    · intro h0
      have hle : μ S ≤ 1 := by
        rw [← measure_univ (μ := μ)]
        exact measure_mono (subset_univ S)
      exact le_antisymm hle (tsub_eq_zero_iff_le.mp h0)
  rw [hprob x₁, hprob x₂]
  exact X.nu_apply_eq_zero_iff hs ht hst x₁ x₂ hS.compl

/-! ### $W_1$ bound for $H$-centers -/

/-- If $z \in \mathcal{X}_s$ is an $H$-center of $x \in \mathcal{X}$ at time
$s \le \mathfrak{t}(x)$, then $d^{\mathcal{X}_s}_{W_1}(\delta_z, \nu_{x; s}) \le
\sqrt{H(\mathfrak{t}(x) - s)}$ (Bamler, Invent. Math. 233 (2023), eq. (3.8), p. 1149;
arXiv:2008.09298v2, line 1287). Proved via
`DifferentialGeometry.wassersteinOne_sq_le_variance`. -/
theorem IsHCenter.wassersteinOne_le {X : MetricFlow.{u}} {H : ℝ} {x : X.X} {s : ℝ}
    {hs : s ∈ X.I} {hst : s ≤ X.tf x} {z : X.Slice s}
    (h : X.IsHCenter H x hs hst z) :
    wassersteinOne (diracProba z) (X.nu x s hs hst) ≤
      ENNReal.ofReal (Real.sqrt (H * (X.tf x - s))) := by
  have hr : 0 ≤ Real.sqrt (H * (X.tf x - s)) := Real.sqrt_nonneg _
  have hsq : wassersteinOne (diracProba z) (X.nu x s hs hst) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt (H * (X.tf x - s))) ^ 2 := by
    calc wassersteinOne (diracProba z) (X.nu x s hs hst) ^ 2
        ≤ variance (diracProba z) (X.nu x s hs hst) :=
          wassersteinOne_sq_le_variance (diracProba z) (X.nu x s hs hst)
      _ ≤ ENNReal.ofReal (H * (X.tf x - s)) := h
      _ ≤ ENNReal.ofReal (Real.sqrt (H * (X.tf x - s)) ^ 2) := by
          by_cases hnonneg : 0 ≤ H * (X.tf x - s)
          · rw [Real.sq_sqrt hnonneg]
          · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hnonneg)]
            exact zero_le
      _ = ENNReal.ofReal (Real.sqrt (H * (X.tf x - s))) ^ 2 :=
          ENNReal.ofReal_pow hr 2
  have hne : wassersteinOne (diracProba z) (X.nu x s hs hst) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_pow (by norm_num)] at hsq
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top (top_le_iff.mp hsq)
  have htoReal : (wassersteinOne (diracProba z) (X.nu x s hs hst)).toReal ^ 2 ≤
      Real.sqrt (H * (X.tf x - s)) ^ 2 := by
    have hmono := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hsq
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hr] using hmono
  have hle : (wassersteinOne (diracProba z) (X.nu x s hs hst)).toReal ≤
      Real.sqrt (H * (X.tf x - s)) := by
    nlinarith [ENNReal.toReal_nonneg (a := wassersteinOne (diracProba z) (X.nu x s hs hst))]
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hle

/-- Real-valued $W_1$ distance bound for an $H$-center:
$d^{\mathcal{X}_s}_{W_1}(\delta_z, \nu_{x; s}) \le \sqrt{H(\mathfrak{t}(x) - s)}$. -/
theorem IsHCenter.wassersteinOneReal_le {X : MetricFlow.{u}} {H : ℝ} {x : X.X} {s : ℝ}
    {hs : s ∈ X.I} {hst : s ≤ X.tf x} {z : X.Slice s}
    (h : X.IsHCenter H x hs hst z) :
    wassersteinOneReal (diracProba z) (X.nu x s hs hst) ≤
      Real.sqrt (H * (X.tf x - s)) := by
  unfold wassersteinOneReal
  calc (wassersteinOne (diracProba z) (X.nu x s hs hst)).toReal
      ≤ (ENNReal.ofReal (Real.sqrt (H * (X.tf x - s)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h.wassersteinOne_le
    _ = Real.sqrt (H * (X.tf x - s)) :=
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

end MetricFlow

/-! ### Reflexivity, symmetry, and transitivity of flow isometries -/

/-- The identity map on a metric flow is time-preserving. -/
theorem IsTimePreserving.id (X : MetricFlow.{u}) : IsTimePreserving X X _root_.id :=
  fun _ => rfl

@[simp]
theorem IsTimePreserving.sliceMap_id (X : MetricFlow.{u}) (t : ℝ) :
    (IsTimePreserving.id X).sliceMap t = _root_.id := by
  ext x
  rfl

/-- The composition of two time-preserving maps is time-preserving. -/
theorem IsTimePreserving.comp {X₁ X₂ X₃ : MetricFlow.{u}} {ψ : X₂.X → X₃.X} {φ : X₁.X → X₂.X}
    (hψ : IsTimePreserving X₂ X₃ ψ) (hφ : IsTimePreserving X₁ X₂ φ) :
    IsTimePreserving X₁ X₃ (ψ ∘ φ) :=
  fun x => (hψ (φ x)).trans (hφ x)

@[simp]
theorem IsTimePreserving.sliceMap_comp {X₁ X₂ X₃ : MetricFlow.{u}}
    {ψ : X₂.X → X₃.X} {φ : X₁.X → X₂.X}
    (hψ : IsTimePreserving X₂ X₃ ψ) (hφ : IsTimePreserving X₁ X₂ φ) (t : ℝ) :
    (hψ.comp hφ).sliceMap t = hψ.sliceMap t ∘ hφ.sliceMap t := by
  ext x
  rfl

/-- Reflexivity of `IsFlowIsometry`: the identity map on any metric flow $\mathcal{X}$ is a flow
isometry. -/
theorem IsFlowIsometry.refl (X : MetricFlow.{u}) : IsFlowIsometry X X _root_.id where
  time_set_eq := rfl
  time_preserving := IsTimePreserving.id X
  slice_isometry := fun t _ => by
    rw [IsTimePreserving.sliceMap_id]
    exact ⟨isometry_id, Function.surjective_id⟩
  map_nu := fun x s hs hst => by
    rw [IsTimePreserving.sliceMap_id, Measure.map_id]
    rfl

/-- Transitivity of `IsFlowIsometry`: the composition of two flow isometries is a flow isometry. -/
theorem IsFlowIsometry.trans {X₁ X₂ X₃ : MetricFlow.{u}} {ψ : X₂.X → X₃.X} {φ : X₁.X → X₂.X}
    (hψ : IsFlowIsometry X₂ X₃ ψ) (hφ : IsFlowIsometry X₁ X₂ φ) :
    IsFlowIsometry X₁ X₃ (ψ ∘ φ) where
  time_set_eq := hφ.time_set_eq.trans hψ.time_set_eq
  time_preserving := hψ.time_preserving.comp hφ.time_preserving
  slice_isometry := fun t ht => by
    rw [hψ.time_preserving.sliceMap_comp hφ.time_preserving t]
    have h₁ := hφ.slice_isometry t ht
    have h₂ := hψ.slice_isometry t (hφ.time_set_eq ▸ ht)
    exact ⟨h₂.1.comp h₁.1, h₂.2.comp h₁.2⟩
  map_nu := fun x s hs hst => by
    rw [hψ.time_preserving.sliceMap_comp hφ.time_preserving s]
    have h₁ := (hφ.slice_isometry s hs).1.continuous.measurable
    have h₂ := (hψ.slice_isometry s (hφ.time_set_eq ▸ hs)).1.continuous.measurable
    rw [← Measure.map_map h₂ h₁, hφ.map_nu x s hs hst]
    exact hψ.map_nu (φ x) s (hφ.time_set_eq ▸ hs) (hst.trans_eq (hφ.time_preserving x).symm)

/-- Any flow isometry $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ is injective on points. -/
theorem IsFlowIsometry.injective {X₁ X₂ : MetricFlow.{u}} {φ : X₁.X → X₂.X}
    (hφ : IsFlowIsometry X₁ X₂ φ) : Function.Injective φ := by
  intro x y hxy
  have htf : X₁.tf y = X₁.tf x := by
    rw [← hφ.time_preserving y, ← hxy, hφ.time_preserving x]
  let t := X₁.tf x
  have ht : t ∈ X₁.I := X₁.tf_mem x
  let x' : X₁.Slice t := ⟨x, rfl⟩
  let y' : X₁.Slice t := ⟨y, htf⟩
  have hslice : hφ.time_preserving.sliceMap t x' = hφ.time_preserving.sliceMap t y' :=
    Subtype.ext hxy
  have hinj := (hφ.slice_isometry t ht).1.injective hslice
  exact congrArg Subtype.val hinj

/-- Any flow isometry $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ is surjective on points. -/
theorem IsFlowIsometry.surjective {X₁ X₂ : MetricFlow.{u}} {φ : X₁.X → X₂.X}
    (hφ : IsFlowIsometry X₁ X₂ φ) : Function.Surjective φ := by
  intro z
  let t := X₂.tf z
  have ht : t ∈ X₁.I := hφ.time_set_eq.symm ▸ X₂.tf_mem z
  obtain ⟨x, hx⟩ := (hφ.slice_isometry t ht).2 ⟨z, rfl⟩
  exact ⟨x.1, congrArg Subtype.val hx⟩

/-- Any flow isometry $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ is bijective on points. -/
theorem IsFlowIsometry.bijective {X₁ X₂ : MetricFlow.{u}} {φ : X₁.X → X₂.X}
    (hφ : IsFlowIsometry X₁ X₂ φ) : Function.Bijective φ :=
  ⟨hφ.injective, hφ.surjective⟩

/-- The equivalence of point sets $\mathcal{X}^1 \simeq \mathcal{X}^2$ induced by a flow isometry
$\phi : \mathcal{X}^1 \to \mathcal{X}^2$. -/
def IsFlowIsometry.equiv {X₁ X₂ : MetricFlow.{u}} {φ : X₁.X → X₂.X}
    (hφ : IsFlowIsometry X₁ X₂ φ) : X₁.X ≃ X₂.X :=
  Equiv.ofBijective φ hφ.bijective

/-- Helper lemma for `map_nu` when the target point $y = \phi(x)$ is given with an equality. -/
theorem IsFlowIsometry.map_nu_eq {X₁ X₂ : MetricFlow.{u}} {φ : X₁.X → X₂.X}
    (hφ : IsFlowIsometry X₁ X₂ φ) (x : X₁.X) (y : X₂.X) (hy : φ x = y)
    (s : ℝ) (hs₁ : s ∈ X₁.I) (hs₂ : s ∈ X₂.I)
    (hst₁ : s ≤ X₁.tf x) (hst₂ : s ≤ X₂.tf y) :
    (X₁.nu x s hs₁ hst₁ : Measure (X₁.Slice s)).map (hφ.time_preserving.sliceMap s) =
      (X₂.nu y s hs₂ hst₂ : Measure (X₂.Slice s)) := by
  subst hy
  exact hφ.map_nu x s hs₁ hst₁

/-- If an equivalence $e : \mathcal{X}^1 \simeq \mathcal{X}^2$ is a flow isometry, then its inverse
$e^{-1}$ is time-preserving. -/
theorem IsFlowIsometry.timePreserving_symm_of_equiv {X₁ X₂ : MetricFlow.{u}}
    (e : X₁.X ≃ X₂.X) (he : IsFlowIsometry X₁ X₂ e) :
    IsTimePreserving X₂ X₁ e.symm := by
  intro y
  have h := he.time_preserving (e.symm y)
  rw [e.apply_symm_apply] at h
  exact h.symm

/-- Symmetry of `IsFlowIsometry` for an equivalence $e : \mathcal{X}^1 \simeq \mathcal{X}^2$:
if $e$ is a flow isometry, then $e^{-1} : \mathcal{X}^2 \to \mathcal{X}^1$ is a flow isometry. -/
theorem IsFlowIsometry.symm_of_equiv {X₁ X₂ : MetricFlow.{u}}
    (e : X₁.X ≃ X₂.X) (he : IsFlowIsometry X₁ X₂ e) :
    IsFlowIsometry X₂ X₁ e.symm where
  time_set_eq := he.time_set_eq.symm
  time_preserving := IsFlowIsometry.timePreserving_symm_of_equiv e he
  slice_isometry := fun t ht => by
    let φ_t := he.time_preserving.sliceMap t
    let ψ_t := (IsFlowIsometry.timePreserving_symm_of_equiv e he).sliceMap t
    have hleft : ∀ x : X₁.Slice t, ψ_t (φ_t x) = x := fun x =>
      Subtype.ext (e.symm_apply_apply x.1)
    have hright : ∀ y : X₂.Slice t, φ_t (ψ_t y) = y := fun y =>
      Subtype.ext (e.apply_symm_apply y.1)
    have hiso : Isometry φ_t := (he.slice_isometry t (he.time_set_eq.symm ▸ ht)).1
    refine ⟨fun y₁ y₂ => ?_, fun x => ⟨φ_t x, hleft x⟩⟩
    rw [← hiso.edist_eq (ψ_t y₁) (ψ_t y₂)]
    change edist (φ_t (ψ_t y₁)) (φ_t (ψ_t y₂)) = edist y₁ y₂
    rw [hright y₁, hright y₂]
  map_nu := fun y s hs hst => by
    let φ_s := he.time_preserving.sliceMap s
    let ψ_s := (IsFlowIsometry.timePreserving_symm_of_equiv e he).sliceMap s
    have hcomp : ψ_s ∘ φ_s = _root_.id := by
      ext x
      exact e.symm_apply_apply x.1
    have h₁ : Measurable φ_s :=
      (he.slice_isometry s (he.time_set_eq.symm ▸ hs)).1.continuous.measurable
    have hiso_ψ : Isometry ψ_s := by
      intro y₁ y₂
      have hiso_φ := (he.slice_isometry s (he.time_set_eq.symm ▸ hs)).1
      rw [← hiso_φ.edist_eq (ψ_s y₁) (ψ_s y₂)]
      change edist (φ_s (ψ_s y₁)) (φ_s (ψ_s y₂)) = edist y₁ y₂
      have hr₁ : φ_s (ψ_s y₁) = y₁ := Subtype.ext (e.apply_symm_apply y₁.1)
      have hr₂ : φ_s (ψ_s y₂) = y₂ := Subtype.ext (e.apply_symm_apply y₂.1)
      rw [hr₁, hr₂]
    have h₂ : Measurable ψ_s := hiso_ψ.continuous.measurable
    have hst₁ : s ≤ X₁.tf (e.symm y) :=
      hst.trans_eq ((IsFlowIsometry.timePreserving_symm_of_equiv e he) y).symm
    rw [← he.map_nu_eq (e.symm y) y (e.apply_symm_apply y) s (he.time_set_eq.symm ▸ hs) hs hst₁ hst]
    change ((X₁.nu (e.symm y) s (he.time_set_eq.symm ▸ hs) hst₁ : Measure _).map φ_s).map ψ_s = _
    rw [Measure.map_map h₂ h₁, hcomp, Measure.map_id]

/-- Symmetry of `IsFlowIsometry`: the inverse equivalence `hφ.equiv.symm` of any flow isometry
`hφ : IsFlowIsometry X₁ X₂ φ` is a flow isometry from `X₂` to `X₁`. -/
theorem IsFlowIsometry.symm {X₁ X₂ : MetricFlow.{u}} {φ : X₁.X → X₂.X}
    (hφ : IsFlowIsometry X₁ X₂ φ) :
    IsFlowIsometry X₂ X₁ hφ.equiv.symm :=
  IsFlowIsometry.symm_of_equiv hφ.equiv hφ

/-- Two metric flows $\mathcal{X}^1, \mathcal{X}^2$ are flow-isometric if there exists a flow
isometry $\phi : \mathcal{X}^1 \to \mathcal{X}^2$ between them (Bamler, Invent. Math. 233 (2023),
Definition 3.7, p. 1144; arXiv:2008.09298v2, lines 1019--1025). -/
def FlowIsometric (X₁ X₂ : MetricFlow.{u}) : Prop :=
  ∃ φ : X₁.X → X₂.X, IsFlowIsometry X₁ X₂ φ

/-- `FlowIsometric` is reflexive. -/
theorem FlowIsometric.refl (X : MetricFlow.{u}) : FlowIsometric X X :=
  ⟨_root_.id, IsFlowIsometry.refl X⟩

/-- `FlowIsometric` is symmetric. -/
theorem FlowIsometric.symm {X₁ X₂ : MetricFlow.{u}} (h : FlowIsometric X₁ X₂) :
    FlowIsometric X₂ X₁ := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨hφ.equiv.symm, hφ.symm⟩

/-- `FlowIsometric` is transitive. -/
theorem FlowIsometric.trans {X₁ X₂ X₃ : MetricFlow.{u}}
    (h₁₂ : FlowIsometric X₁ X₂) (h₂₃ : FlowIsometric X₂ X₃) :
    FlowIsometric X₁ X₃ := by
  obtain ⟨φ, hφ⟩ := h₁₂
  obtain ⟨ψ, hψ⟩ := h₂₃
  exact ⟨ψ ∘ φ, hψ.trans hφ⟩

/-- `FlowIsometric` is an equivalence relation on `MetricFlow`. -/
theorem flowIsometric_equivalence : Equivalence FlowIsometric.{u} :=
  ⟨FlowIsometric.refl, FlowIsometric.symm, FlowIsometric.trans⟩

/-! ### Parabolic rescaling and time-shift of a metric flow -/

namespace MetricFlow

/-- The parabolically rescaled and time-shifted time domain
$\lambda^2 I + t_0 := \{t' \in \mathbb{R} \mid (t' - t_0) / \lambda^2 \in I\}$
(Bamler, Invent. Math. 233 (2023), Lemma 3.4, p. 1143; arXiv:2008.09298v2, lines 982--986). -/
def rescaleTimeSet (I : Set ℝ) (lam t₀ : ℝ) : Set ℝ :=
  {t' : ℝ | (t' - t₀) / lam ^ 2 ∈ I}

/-- The original time parameter $t = (t' - t_0) / \lambda^2$ corresponding to a rescaled time
parameter $t'$. -/
abbrev origTime (lam t₀ t' : ℝ) : ℝ :=
  (t' - t₀) / lam ^ 2

@[simp]
theorem origTime_mem_iff {I : Set ℝ} {lam t₀ t' : ℝ} :
    origTime lam t₀ t' ∈ I ↔ t' ∈ rescaleTimeSet I lam t₀ :=
  Iff.rfl

/-- For $\lambda \ne 0$, `rescaleTimeSet I lam t₀` is the image of $I$ under
$t \mapsto \lambda^2 t + t_0$. -/
theorem rescaleTimeSet_eq_image (I : Set ℝ) {lam : ℝ} (hlam : lam ≠ 0) (t₀ : ℝ) :
    rescaleTimeSet I lam t₀ = (fun t => lam ^ 2 * t + t₀) '' I := by
  have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  ext t'
  simp only [rescaleTimeSet, mem_ofPred, mem_image]
  constructor
  · intro ht'
    refine ⟨(t' - t₀) / lam ^ 2, ht', ?_⟩
    rw [mul_div_cancel₀ _ hsq, sub_add_cancel]
  · rintro ⟨t, ht, rfl⟩
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ t hsq]

/-- The parabolically rescaled and time-shifted time-function
$\tilde{\mathfrak{t}}(x) = \lambda^2 \mathfrak{t}(x) + t_0$
(Bamler, Invent. Math. 233 (2023), Lemma 3.4, p. 1143; arXiv:2008.09298v2, lines 982--986). -/
abbrev rescaleTf (X : MetricFlow.{u}) (lam t₀ : ℝ) (x : X.X) : ℝ :=
  lam ^ 2 * X.tf x + t₀

theorem origTime_rescaleTf (X : MetricFlow.{u}) {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) (x : X.X) :
    origTime lam t₀ (X.rescaleTf lam t₀ x) = X.tf x := by
  have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  unfold origTime rescaleTf
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hsq]

theorem rescaleTf_mem (X : MetricFlow.{u}) {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) (x : X.X) :
    X.rescaleTf lam t₀ x ∈ rescaleTimeSet X.I lam t₀ := by
  change origTime lam t₀ (X.rescaleTf lam t₀ x) ∈ X.I
  rw [X.origTime_rescaleTf hlam t₀ x]
  exact X.tf_mem x

/-- The time-$t'$ slice of the parabolically rescaled and time-shifted flow. -/
abbrev RescaleSlice (X : MetricFlow.{u}) (lam t₀ t' : ℝ) : Type u :=
  MetricFlowSlice X.X (X.rescaleTf lam t₀) t'

/-- Canonical equivalence between the rescaled slice `X.RescaleSlice lam t₀ t'` at time $t'$ and
the original slice `X.Slice (origTime lam t₀ t')` at time $(t' - t_0)/\lambda^2$. -/
def rescaleSliceEquiv (X : MetricFlow.{u}) (lam : ℝ) (hlam : 0 < lam) (t₀ t' : ℝ) :
    X.RescaleSlice lam t₀ t' ≃ X.Slice (origTime lam t₀ t') where
  toFun x :=
    ⟨x.1, by
      rw [← X.origTime_rescaleTf hlam t₀ x.1, x.2]⟩
  invFun y :=
    ⟨y.1, by
      have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
      unfold rescaleTf
      rw [y.2]
      unfold origTime
      rw [mul_div_cancel₀ _ hsq, sub_add_cancel]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The parabolically rescaled metric space structure on `X.RescaleSlice lam t₀ t'`, with distance
scaled by $\lambda$: $\tilde{d}_{t'}(x, y) = \lambda \cdot d_{(t' - t_0)/\lambda^2}(x, y)$
(Bamler, Invent. Math. 233 (2023), Lemma 3.4, p. 1143; arXiv:2008.09298v2, lines 982--986). -/
instance instMetricSpaceRescaleSlice (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) : MetricSpace (X.RescaleSlice lam t₀ t') where
  dist x y :=
    lam * dist (X.rescaleSliceEquiv lam Fact.out t₀ t' x)
      (X.rescaleSliceEquiv lam Fact.out t₀ t' y)
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    have hlam : 0 < lam := Fact.out
    calc lam * dist (X.rescaleSliceEquiv lam hlam t₀ t' x)
          (X.rescaleSliceEquiv lam hlam t₀ t' z)
        ≤ lam * (dist (X.rescaleSliceEquiv lam hlam t₀ t' x)
            (X.rescaleSliceEquiv lam hlam t₀ t' y) +
          dist (X.rescaleSliceEquiv lam hlam t₀ t' y)
            (X.rescaleSliceEquiv lam hlam t₀ t' z)) :=
          mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hlam.le
      _ = lam * dist (X.rescaleSliceEquiv lam hlam t₀ t' x)
            (X.rescaleSliceEquiv lam hlam t₀ t' y) +
          lam * dist (X.rescaleSliceEquiv lam hlam t₀ t' y)
            (X.rescaleSliceEquiv lam hlam t₀ t' z) := by ring
  eq_of_dist_eq_zero {x y} h := by
    have hlam : 0 < lam := Fact.out
    have h0 : dist (X.rescaleSliceEquiv lam hlam t₀ t' x)
        (X.rescaleSliceEquiv lam hlam t₀ t' y) = 0 :=
      (mul_eq_zero.mp h).resolve_left hlam.ne'
    exact (X.rescaleSliceEquiv lam hlam t₀ t').injective (eq_of_dist_eq_zero h0)

theorem rescaleSlice_dist_eq (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) (x y : X.RescaleSlice lam t₀ t') :
    dist x y =
      lam * dist (X.rescaleSliceEquiv lam Fact.out t₀ t' x)
        (X.rescaleSliceEquiv lam Fact.out t₀ t' y) :=
  rfl

/-- `rescaleSliceEquiv` is Lipschitz with constant $\lambda^{-1}$. -/
theorem lipschitzWith_rescaleSliceEquiv (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) :
    LipschitzWith (Real.toNNReal lam⁻¹) (X.rescaleSliceEquiv lam Fact.out t₀ t') := by
  have hlam : 0 < lam := Fact.out
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlam.le), rescaleSlice_dist_eq,
    inv_mul_cancel_left₀ hlam.ne']

/-- `(rescaleSliceEquiv).symm` is Lipschitz with constant $\lambda$. -/
theorem lipschitzWith_rescaleSliceEquiv_symm (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) :
    LipschitzWith (Real.toNNReal lam) (X.rescaleSliceEquiv lam Fact.out t₀ t').symm := by
  have hlam : 0 < lam := Fact.out
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ hlam.le, rescaleSlice_dist_eq, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- `rescaleSliceEquiv` as a uniform equivalence. -/
def rescaleSliceUniformEquiv (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)] (t₀ t' : ℝ) :
    X.RescaleSlice lam t₀ t' ≃ᵤ X.Slice (origTime lam t₀ t') where
  toEquiv := X.rescaleSliceEquiv lam Fact.out t₀ t'
  uniformContinuous_toFun :=
    (X.lipschitzWith_rescaleSliceEquiv lam t₀ t').uniformContinuous
  uniformContinuous_invFun :=
    (X.lipschitzWith_rescaleSliceEquiv_symm lam t₀ t').uniformContinuous

/-- `rescaleSliceEquiv` as a homeomorphism. -/
def rescaleSliceHomeomorph (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)] (t₀ t' : ℝ) :
    X.RescaleSlice lam t₀ t' ≃ₜ X.Slice (origTime lam t₀ t') :=
  (X.rescaleSliceUniformEquiv lam t₀ t').toHomeomorph

instance instMeasurableSpaceRescaleSlice (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) : MeasurableSpace (X.RescaleSlice lam t₀ t') :=
  _root_.borel (X.RescaleSlice lam t₀ t')

instance instBorelSpaceRescaleSlice (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) : BorelSpace (X.RescaleSlice lam t₀ t') :=
  ⟨rfl⟩

/-- `rescaleSliceEquiv` as a measurable equivalence. -/
def rescaleSliceMeasurableEquiv (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)] (t₀ t' : ℝ) :
    X.RescaleSlice lam t₀ t' ≃ᵐ X.Slice (origTime lam t₀ t') where
  toEquiv := X.rescaleSliceEquiv lam Fact.out t₀ t'
  measurable_toFun := (X.rescaleSliceHomeomorph lam t₀ t').continuous_toFun.measurable
  measurable_invFun := (X.rescaleSliceHomeomorph lam t₀ t').continuous_invFun.measurable

instance instCompleteSpaceRescaleSlice (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) : CompleteSpace (X.RescaleSlice lam t₀ t') :=
  (X.rescaleSliceUniformEquiv lam t₀ t').completeSpace_iff.mpr inferInstance

instance instSeparableSpaceRescaleSlice (X : MetricFlow.{u}) (lam : ℝ) [Fact (0 < lam)]
    (t₀ t' : ℝ) : TopologicalSpace.SeparableSpace (X.RescaleSlice lam t₀ t') := by
  have : SecondCountableTopology (X.RescaleSlice lam t₀ t') :=
    (X.rescaleSliceHomeomorph lam t₀ t').isInducing.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

theorem div_sq_rpow_neg_half {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) :
    (a / lam ^ 2) ^ (-(1 : ℝ) / 2) = a ^ (-(1 : ℝ) / 2) * lam := by
  rw [div_eq_mul_inv, Real.mul_rpow ha (inv_nonneg.mpr (sq_nonneg lam))]
  have hlam_pow : ((lam ^ 2)⁻¹) ^ (-(1 : ℝ) / 2) = lam := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le]
    norm_num
  rw [hlam_pow]

/-- Parabolic rescaling and time-shift of a metric flow $\mathcal{X}$ by $\lambda > 0$ and
$t_0 \in \mathbb{R}$, with time-function $\tilde{\mathfrak{t}}(x) = \lambda^2 \mathfrak{t}(x) + t_0$
and slice distances scaled by $\lambda$
(Bamler, Invent. Math. 233 (2023), Lemma 3.4, p. 1143; arXiv:2008.09298v2, lines 982--986). -/
def rescale (X : MetricFlow.{u}) (lam : ℝ) (hlam : 0 < lam) (t₀ : ℝ) : MetricFlow.{u} :=
  letI : Fact (0 < lam) := ⟨hlam⟩
  { I := rescaleTimeSet X.I lam t₀
    X := X.X
    tf := X.rescaleTf lam t₀
    tf_mem := X.rescaleTf_mem hlam t₀
    metric := X.instMetricSpaceRescaleSlice lam t₀
    measurable := X.instMeasurableSpaceRescaleSlice lam t₀
    borel := X.instBorelSpaceRescaleSlice lam t₀
    complete := X.instCompleteSpaceRescaleSlice lam t₀
    separable := X.instSeparableSpaceRescaleSlice lam t₀
    nu := fun x s' hs' hst' =>
      let e := (X.rescaleSliceMeasurableEquiv lam t₀ s').symm
      have hst : origTime lam t₀ s' ≤ X.tf x := by
        rw [← X.origTime_rescaleTf hlam t₀ x]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hst' t₀) (sq_nonneg lam)
      ⟨(X.nu x (origTime lam t₀ s') hs' hst : Measure _).map e,
        ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
    nu_self := fun x => by
      let s' := X.rescaleTf lam t₀ x
      let e := (X.rescaleSliceMeasurableEquiv lam t₀ s').symm
      ext S hS
      simp only [ProbabilityMeasure.coe_mk, diracProba]
      rw [Measure.map_apply e.measurable hS]
      have hself : (X.nu x (origTime lam t₀ s') (X.rescaleTf_mem hlam t₀ x)
          (by rw [← X.origTime_rescaleTf hlam t₀ x]) :
          Measure (X.Slice (origTime lam t₀ s'))) =
          Measure.dirac ⟨x, (X.origTime_rescaleTf hlam t₀ x).symm⟩ :=
        congrArg Subtype.val
          (X.nu_eq_diracProba_of_tf_eq x (origTime lam t₀ s')
            (X.rescaleTf_mem hlam t₀ x) (X.origTime_rescaleTf hlam t₀ x).symm)
      rw [hself, Measure.dirac_apply' _ (e.measurable hS), Measure.dirac_apply' _ hS]
      rfl
    phi_lipschitz := fun s' t' hs' ht' hst' T' hT' u_s' hu_meas hu_range hu_lip => by
      let s := origTime lam t₀ s'
      let t := origTime lam t₀ t'
      let T := T' / lam ^ 2
      have hsq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
      have hst : s < t :=
        div_lt_div_of_pos_right (sub_lt_sub_right hst' t₀) hsq_pos
      have hT : 0 ≤ T := div_nonneg hT' hsq_pos.le
      let es := X.rescaleSliceMeasurableEquiv lam t₀ s'
      let et := X.rescaleSliceMeasurableEquiv lam t₀ t'
      let u_s : X.Slice s → ℝ := u_s' ∘ es.symm
      have hu_meas' : Measurable u_s := hu_meas.comp es.symm.measurable
      have hu_range' : ∀ y : X.Slice s, u_s y ∈ Icc (0 : ℝ) 1 := fun y => hu_range (es.symm y)
      have hu_lip' : 0 < T → ∃ f_s : X.Slice s → ℝ,
          LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s ∧ u_s = bamlerErf ∘ f_s := by
        intro hTpos
        have hT'pos : 0 < T' := by
          have := mul_pos hTpos hsq_pos
          rwa [div_mul_cancel₀ _ hsq_pos.ne'] at this
        obtain ⟨f_s', hf_lip', rfl⟩ := hu_lip hT'pos
        refine ⟨f_s' ∘ es.symm, ?_, rfl⟩
        have hcomp := hf_lip'.comp (X.lipschitzWith_rescaleSliceEquiv_symm lam t₀ s')
        have hconst : Real.toNNReal (T ^ (-(1 : ℝ) / 2)) =
            Real.toNNReal (T' ^ (-(1 : ℝ) / 2)) * Real.toNNReal lam := by
          change Real.toNNReal ((T' / lam ^ 2) ^ (-(1 : ℝ) / 2)) = _
          rw [div_sq_rpow_neg_half hT' hlam, Real.toNNReal_mul (by positivity)]
        rw [hconst]
        exact hcomp
      have hint_eq : ∀ x : X.RescaleSlice lam t₀ t',
          (∫ y, u_s' y ∂((X.nu x.1 s hs'
            (by
              rw [← X.origTime_rescaleTf hlam t₀ x.1]
              exact div_le_div_of_nonneg_right
                (sub_le_sub_right (hst'.le.trans_eq x.2.symm) t₀) hsq_pos.le) :
            Measure (X.Slice s)).map es.symm)) =
          ∫ y, u_s y ∂(X.nu (et x).1 s hs' (hst.le.trans_eq (et x).2.symm) :
            Measure (X.Slice s)) := by
        intro x
        exact integral_map es.symm.measurable.aemeasurable hu_meas.aestronglyMeasurable
      rcases X.phi_lipschitz s t hs' ht' hst T hT u_s hu_meas' hu_range' hu_lip' with
        ⟨c, hc⟩ | ⟨f_t, hf_lip, hf_eq⟩
      · left
        refine ⟨c, fun x => ?_⟩
        change (∫ y, u_s' y ∂((X.nu x.1 s hs' _ : Measure (X.Slice s)).map es.symm)) = c
        rw [hint_eq x]
        exact hc (et x)
      · right
        refine ⟨f_t ∘ et, ?_, fun x => ?_⟩
        · have hcomp :
              @LipschitzWith (X.RescaleSlice lam t₀ t') ℝ
                (X.instMetricSpaceRescaleSlice lam t₀ t').toPseudoMetricSpace.toPseudoEMetricSpace
                _ (Real.toNNReal ((t - s + T) ^ (-(1 : ℝ) / 2)) * Real.toNNReal lam⁻¹)
                (f_t ∘ et) :=
            hf_lip.comp (X.lipschitzWith_rescaleSliceEquiv lam t₀ t')
          have htsT : t - s + T = (t' - s' + T') / lam ^ 2 := by
            unfold t s T origTime
            ring
          have htsT_nonneg : 0 ≤ t' - s' + T' := by linarith
          have hconst : Real.toNNReal ((t' - s' + T') ^ (-(1 : ℝ) / 2)) =
              Real.toNNReal ((t - s + T) ^ (-(1 : ℝ) / 2)) * Real.toNNReal lam⁻¹ := by
            rw [htsT, div_sq_rpow_neg_half htsT_nonneg hlam,
              ← Real.toNNReal_mul (by positivity), mul_inv_cancel_right₀ hlam.ne']
          rw [hconst]
          exact hcomp
        · change (∫ y, u_s' y ∂((X.nu x.1 s hs' _ : Measure (X.Slice s)).map es.symm)) =
            bamlerErf (f_t (et x))
          rw [hint_eq x]
          exact hf_eq (et x)
    reproduction := fun t₁' t₂' t₃' ht₁' ht₂' ht₃' ht₁₂' ht₂₃' x S hS => by
      let t₁ := origTime lam t₀ t₁'
      let t₂ := origTime lam t₀ t₂'
      let t₃ := origTime lam t₀ t₃'
      have ht₁₂ : t₁ ≤ t₂ :=
        div_le_div_of_nonneg_right (sub_le_sub_right ht₁₂' t₀) (sq_nonneg lam)
      have ht₂₃ : t₂ ≤ t₃ :=
        div_le_div_of_nonneg_right (sub_le_sub_right ht₂₃' t₀) (sq_nonneg lam)
      let e₁ := X.rescaleSliceMeasurableEquiv lam t₀ t₁'
      let e₂ := X.rescaleSliceMeasurableEquiv lam t₀ t₂'
      let e₃ := X.rescaleSliceMeasurableEquiv lam t₀ t₃'
      have hS' : MeasurableSet (e₁.symm ⁻¹' S) := e₁.symm.measurable hS
      simp only [ProbabilityMeasure.coe_mk]
      rw [Measure.map_apply e₁.symm.measurable hS]
      have hrep := X.reproduction t₁ t₂ t₃ ht₁' ht₂' ht₃' ht₁₂ ht₂₃ (e₃ x) (e₁.symm ⁻¹' S) hS'
      have hmap₂ :
          ∫⁻ y : X.RescaleSlice lam t₀ t₂',
            ((X.nu y.1 t₁ ht₁'
              (by
                rw [← X.origTime_rescaleTf hlam t₀ y.1]
                exact div_le_div_of_nonneg_right
                  (sub_le_sub_right (ht₁₂'.trans_eq y.2.symm) t₀) (sq_nonneg lam)) :
              Measure (X.Slice t₁)).map e₁.symm) S
            ∂((X.nu x.1 t₂ ht₂'
              (by
                rw [← X.origTime_rescaleTf hlam t₀ x.1]
                exact div_le_div_of_nonneg_right
                  (sub_le_sub_right (ht₂₃'.trans_eq x.2.symm) t₀) (sq_nonneg lam)) :
              Measure (X.Slice t₂)).map e₂.symm) =
          ∫⁻ y : X.Slice t₂,
            ((X.nu y.1 t₁ ht₁' (ht₁₂.trans_eq y.2.symm) :
              Measure (X.Slice t₁)) (e₁.symm ⁻¹' S))
            ∂(X.nu (e₃ x).1 t₂ ht₂' (ht₂₃.trans_eq (e₃ x).2.symm) :
              Measure (X.Slice t₂)) := by
        rw [e₂.symm.measurableEmbedding.lintegral_map]
        congr 1
        ext y
        exact Measure.map_apply e₁.symm.measurable hS
      exact hrep.trans hmap₂.symm }

end MetricFlow

/-! ### Non-vacuity witness: the 1-point metric flow -/

/-- The time-$t$ slice of the 1-point metric flow over $I \subseteq \mathbb{R}$. -/
abbrev PointSlice (I : Set ℝ) (t : ℝ) : Type :=
  MetricFlowSlice {s : ℝ // s ∈ I} Subtype.val t

instance instSubsingletonPointSlice (I : Set ℝ) (t : ℝ) : Subsingleton (PointSlice I t) :=
  ⟨fun x y => Subtype.ext (Subtype.ext (x.2.trans y.2.symm))⟩

/-- The unique element of `PointSlice I t` when $t \in I$. -/
def pointSliceElem (I : Set ℝ) (t : ℝ) (ht : t ∈ I) : PointSlice I t :=
  ⟨⟨t, ht⟩, rfl⟩

instance instCompleteSpacePointSlice (I : Set ℝ) (t : ℝ) : CompleteSpace (PointSlice I t) where
  complete {f} hf := by
    have : Filter.NeBot f := hf.1
    obtain ⟨x⟩ := Filter.nonempty_of_neBot f
    refine ⟨x, fun U hU => ?_⟩
    have huniv : U = univ := eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y x]
      exact mem_of_mem_nhds hU
    rw [huniv]
    exact univ_mem

/-- The 1-point metric flow over an arbitrary time subset $I \subseteq \mathbb{R}$: each slice
$\mathcal{X}_t$ ($t \in I$) consists of a single point with zero metric and Dirac conjugate heat
kernel. -/
def pointMetricFlow (I : Set ℝ) : MetricFlow.{0} where
  I := I
  X := {t : ℝ // t ∈ I}
  tf := Subtype.val
  tf_mem := Subtype.property
  metric := fun _ => inferInstance
  measurable := fun _ => inferInstance
  borel := fun _ => inferInstance
  complete := instCompleteSpacePointSlice I
  separable := fun _ => TopologicalSpace.SecondCountableTopology.to_separableSpace
  nu := fun _ s hs _ => diracProba (pointSliceElem I s hs)
  nu_self := fun _ => rfl
  phi_lipschitz := fun s _ hs _ _ _ _ u_s _ _ _ =>
    Or.inl ⟨∫ y : PointSlice I s, u_s y ∂(diracProba (pointSliceElem I s hs) : Measure _),
      fun _ => rfl⟩
  reproduction := fun t₁ t₂ _ ht₁ ht₂ _ _ _ _ S _ => by
    simp [lintegral_const]

/-- The 1-point metric flow over the entire real line $\mathbb{R}$. -/
def pointMetricFlowReal : MetricFlow.{0} :=
  pointMetricFlow univ

/-- Non-vacuity theorem: for any $I \subseteq \mathbb{R}$ and any $H \ge 0$, the 1-point metric flow
`pointMetricFlow I` is $H$-concentrated. -/
theorem pointMetricFlow_isHConcentrated (I : Set ℝ) {H : ℝ} (_hH : 0 ≤ H) :
    (pointMetricFlow I).IsHConcentrated H := by
  intro s t hs _ _ _ _
  change variance (diracProba (pointSliceElem I s hs))
    (diracProba (pointSliceElem I s hs)) ≤ _
  rw [variance_dirac_self]
  exact zero_le

/-- Non-vacuity theorem: the 1-point metric flow over $\mathbb{R}$ is $H$-concentrated for every
$H \ge 0$. -/
theorem pointMetricFlowReal_isHConcentrated {H : ℝ} (hH : 0 ≤ H) :
    pointMetricFlowReal.IsHConcentrated H :=
  pointMetricFlow_isHConcentrated univ hH

/-- The 1-point metric flow over $I$ satisfies `ProdPhiLipschitz` with itself. -/
theorem pointMetricFlow_prodPhiLipschitz (I : Set ℝ) :
    (pointMetricFlow I).ProdPhiLipschitz (pointMetricFlow I) rfl := by
  intro s _ hs _ _ _ _ u_s _ _ _
  let p₀ : (pointMetricFlow I).ProdPoint (pointMetricFlow I) := ⟨(⟨s, hs⟩, ⟨s, hs⟩), rfl⟩
  refine Or.inl ⟨∫ y, u_s y
    ∂(MetricFlow.prodNu (pointMetricFlow I) (pointMetricFlow I) rfl p₀ s hs le_rfl : Measure _),
    fun _ => rfl⟩

/-- Concrete non-vacuous product metric flow: the Cartesian product of `pointMetricFlow I` with
itself over $I \subseteq \mathbb{R}$. -/
def pointMetricFlowProd (I : Set ℝ) : MetricFlow.{0} :=
  (pointMetricFlow I).prod (pointMetricFlow I) rfl (pointMetricFlow_prodPhiLipschitz I)

/-! ### Obstruction to 1-step $L^2$ tensorization of Definition 3.1(6) over discrete time sets -/

/-- On any 2-point time subset $I = \{a, b\} \subseteq \mathbb{R}$, any ordered triple
$t_1 \le t_2 \le t_3$ in $I$ satisfies $t_1 = t_2 \vee t_2 = t_3$, so the reproduction
formula (Definition 3.1(7)) reduces to Property (5) ($\nu_{x; \mathfrak{t}(x)} = \delta_x$)
and imposes no intermediate-time semigroup constraint on $\nu_{x; a}$ for $\mathfrak{t}(x) = b$. -/
theorem twoTime_eq_or_eq {a b t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ ({a, b} : Set ℝ)) (ht₂ : t₂ ∈ ({a, b} : Set ℝ)) (ht₃ : t₃ ∈ ({a, b} : Set ℝ))
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) :
    t₁ = t₂ ∨ t₂ = t₃ := by
  simp only [mem_insert_iff, mem_singleton_iff] at ht₁ ht₂ ht₃
  rcases ht₁ with h₁ | h₁ <;> rcases ht₂ with h₂ | h₂ <;> rcases ht₃ with h₃ | h₃
  · left; linarith
  · left; linarith
  · left; linarith
  · right; linarith
  · right; linarith
  · right; linarith
  · left; linarith
  · left; linarith

/-- Distance on the 2-point slice `Bool` with spacing $L$. -/
def boolDist (L : ℝ) (x y : Bool) : ℝ :=
  if x = y then 0 else L

/-- Euclidean $L^2$ product distance on `Bool × Bool` with spacing $L$:
$d^{12}((x_1, x_2), (y_1, y_2)) = \sqrt{d_0(x_1, y_1)^2 + d_0(x_2, y_2)^2}$. -/
def boolProdDist (L : ℝ) (p q : Bool × Bool) : ℝ :=
  Real.sqrt (boolDist L p.1 q.1 ^ 2 + boolDist L p.2 q.2 ^ 2)

/-- The 2D non-separable cone test function $F : \mathrm{Bool} \times \mathrm{Bool} \to \mathbb{R}$
used to refute 1-step $L^2$ tensorization of Definition 3.1(6) over $I = \{0, 1\}$:
$F(\mathrm{false}, \mathrm{false}) = a + \sqrt{2}\delta$,
$F(\mathrm{false}, \mathrm{true}) = F(\mathrm{true}, \mathrm{false}) = a + (\sqrt{2} - 1)\delta$,
$F(\mathrm{true}, \mathrm{true}) = a$. -/
def coneTestFn (a delta : ℝ) (p : Bool × Bool) : ℝ :=
  match p with
  | (false, false) => a + Real.sqrt 2 * delta
  | (false, true) => a + (Real.sqrt 2 - 1) * delta
  | (true, false) => a + (Real.sqrt 2 - 1) * delta
  | (true, true) => a

/-- For any $a \in \mathbb{R}$ and $\delta \ge 0$, `coneTestFn a delta` is $1$-Lipschitz with
respect to `boolProdDist delta` (equivalently $T^{-1/2}$-Lipschitz with respect to
`boolProdDist L` when $\delta = T^{-1/2} L$). -/
theorem coneTestFn_dist_le (a : ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) (p q : Bool × Bool) :
    |coneTestFn a delta p - coneTestFn a delta q| ≤ boolProdDist delta p q := by
  have hsqrt_ge : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsub_nonneg : 0 ≤ (Real.sqrt 2 - 1) * delta :=
    mul_nonneg (sub_nonneg.mpr hsqrt_ge) hdelta
  have hsub_le : (Real.sqrt 2 - 1) * delta ≤ delta := by
    nlinarith
  have hdiag : Real.sqrt (delta ^ 2 + delta ^ 2) = Real.sqrt 2 * delta := by
    have h2 : delta ^ 2 + delta ^ 2 = 2 * delta ^ 2 := by ring
    rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq hdelta]
  rcases p with ⟨⟨⟩ | ⟨⟩, ⟨⟩ | ⟨⟩⟩ <;> rcases q with ⟨⟨⟩ | ⟨⟩, ⟨⟩ | ⟨⟩⟩ <;>
    simp only [coneTestFn, boolProdDist, boolDist]
  · simp
  · have : a + Real.sqrt 2 * delta - (a + (Real.sqrt 2 - 1) * delta) = delta := by ring
    rw [this, abs_of_nonneg hdelta]
    simp [Real.sqrt_sq hdelta]
  · have : a + Real.sqrt 2 * delta - (a + (Real.sqrt 2 - 1) * delta) = delta := by ring
    rw [this, abs_of_nonneg hdelta]
    simp [Real.sqrt_sq hdelta]
  · have : a + Real.sqrt 2 * delta - a = Real.sqrt 2 * delta := by ring
    rw [this, abs_of_nonneg (by positivity), ← hdiag]
    simp
  · have : a + (Real.sqrt 2 - 1) * delta - (a + Real.sqrt 2 * delta) = -delta := by ring
    rw [this, abs_neg, abs_of_nonneg hdelta]
    simp [Real.sqrt_sq hdelta]
  · simp
  · simp
  · have : a + (Real.sqrt 2 - 1) * delta - a = (Real.sqrt 2 - 1) * delta := by ring
    rw [this, abs_of_nonneg hsub_nonneg]
    simpa [Real.sqrt_sq hdelta] using hsub_le
  · have : a + (Real.sqrt 2 - 1) * delta - (a + Real.sqrt 2 * delta) = -delta := by ring
    rw [this, abs_neg, abs_of_nonneg hdelta]
    simp [Real.sqrt_sq hdelta]
  · simp
  · simp
  · have : a + (Real.sqrt 2 - 1) * delta - a = (Real.sqrt 2 - 1) * delta := by ring
    rw [this, abs_of_nonneg hsub_nonneg]
    simpa [Real.sqrt_sq hdelta] using hsub_le
  · have : a - (a + Real.sqrt 2 * delta) = -(Real.sqrt 2 * delta) := by ring
    rw [this, abs_neg, abs_of_nonneg (by positivity), ← hdiag]
    simp
  · have : a - (a + (Real.sqrt 2 - 1) * delta) = -((Real.sqrt 2 - 1) * delta) := by ring
    rw [this, abs_neg, abs_of_nonneg hsub_nonneg]
    simpa [Real.sqrt_sq hdelta] using hsub_le
  · have : a - (a + (Real.sqrt 2 - 1) * delta) = -((Real.sqrt 2 - 1) * delta) := by ring
    rw [this, abs_neg, abs_of_nonneg hsub_nonneg]
    simpa [Real.sqrt_sq hdelta] using hsub_le
  · simp

/-- Expectation of `coneTestFn 0 1` under the product measure $\mu_q \otimes \mu_q$ where
$\mu_q(\mathrm{false}) = 1 - q$ and $\mu_q(\mathrm{true}) = q$. -/
def coneExpectation (q : ℝ) : ℝ :=
  (1 - q) ^ 2 * Real.sqrt 2 + 2 * q * (1 - q) * (Real.sqrt 2 - 1)

/-- Magnitude of the derivative of `coneExpectation` with respect to $q$:
$2(1 - (2 - \sqrt{2}) q)$. -/
def coneExpectationSlope (q : ℝ) : ℝ :=
  2 * (1 - (2 - Real.sqrt 2) * q)

/-- The derivative of `coneExpectation` at $q$ is `-coneExpectationSlope q`. -/
theorem hasDerivAt_coneExpectation (q : ℝ) :
    HasDerivAt coneExpectation (-coneExpectationSlope q) q := by
  have hpoly : coneExpectation =
      fun x : ℝ => Real.sqrt 2 - 2 * x + (2 - Real.sqrt 2) * x ^ 2 := by
    ext x
    unfold coneExpectation
    ring
  rw [hpoly]
  have hd : HasDerivAt (fun x : ℝ => Real.sqrt 2 - 2 * x + (2 - Real.sqrt 2) * x ^ 2)
      (0 - 2 * 1 + (2 - Real.sqrt 2) * (2 * q ^ (2 - 1))) q :=
    (((hasDerivAt_const q (Real.sqrt 2)).sub ((hasDerivAt_id q).const_mul 2)).add
      ((hasDerivAt_pow 2 q).const_mul (2 - Real.sqrt 2)))
  convert hd using 1
  unfold coneExpectationSlope
  ring

/-- For every $q < 1/2$, the 2D expectation shift rate `coneExpectationSlope q` strictly exceeds
the $L^2$ diagonal factor $\sqrt{2}$. -/
theorem coneExpectationSlope_gt_sqrt_two {q : ℝ} (hq : q < 1 / 2) :
    Real.sqrt 2 < coneExpectationSlope q := by
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  unfold coneExpectationSlope
  nlinarith

/-- At $q = 49/100$ ($\delta = 1/2 - q = 1/100$), the 2D expectation shift rate
`coneExpectationSlope (49/100)` strictly exceeds $\sqrt{2}(1 + 3(1/100)^2)$. -/
theorem coneExpectationSlope_q49_gt_quadBound :
    Real.sqrt 2 * (1 + 3 * (1 / 100 : ℝ) ^ 2) < coneExpectationSlope (49 / 100) := by
  have hsqrt_lt : Real.sqrt 2 < 142 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 142 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold coneExpectationSlope
  linarith

/-- The 2-point time domain $I = \{0, 1\} \subseteq \mathbb{R}$. -/
def twoPointI : Set ℝ :=
  {0, 1}

/-- The point set $\{0, 1\} \times \mathrm{Bool}$ of the 2-time, 2-point metric flow over
$I = \{0, 1\}$ with slice spacings $L, D_1$. -/
structure TwoPointX (L D₁ : ℝ) where
  /-- Time coordinate in $I = \{0, 1\}$. -/
  time : {t : ℝ // t ∈ twoPointI}
  /-- Boolean spatial coordinate. -/
  pt : Bool

/-- Time-function $\mathfrak{t}(t, b) = t$ on `TwoPointX L D₁`. -/
abbrev twoPointTf (L D₁ : ℝ) (x : TwoPointX L D₁) : ℝ :=
  x.time.1

/-- Time-$t$ slice of `TwoPointX L D₁`. -/
abbrev TwoPointSlice (L D₁ t : ℝ) : Type :=
  MetricFlowSlice (TwoPointX L D₁) (twoPointTf L D₁) t

/-- Projection from `TwoPointSlice L D₁ t` to `Bool`. -/
def twoPointSliceToBool (L D₁ t : ℝ) (x : TwoPointSlice L D₁ t) : Bool :=
  x.1.pt

theorem twoPointSliceToBool_injective (L D₁ t : ℝ) :
    Function.Injective (twoPointSliceToBool L D₁ t) := by
  intro ⟨⟨t₁, b₁⟩, ht₁⟩ ⟨⟨t₂, b₂⟩, ht₂⟩ hxy
  change b₁ = b₂ at hxy
  subst hxy
  have htime : t₁ = t₂ := Subtype.ext (ht₁.trans ht₂.symm)
  subst htime
  rfl

instance instFiniteTwoPointSlice (L D₁ t : ℝ) : Finite (TwoPointSlice L D₁ t) :=
  Finite.of_injective (twoPointSliceToBool L D₁ t) (twoPointSliceToBool_injective L D₁ t)

/-- Slice spacing equal to $L$ at $t = 0$ and $D_1$ otherwise. -/
def twoPointSliceScale (L D₁ t : ℝ) : ℝ :=
  if t = 0 then L else D₁

/-- Injection of `TwoPointSlice L D₁ t` into $\mathbb{R}$ mapping `false` to $0$ and `true` to
`twoPointSliceScale L D₁ t`. -/
def twoPointSliceToReal (L D₁ t : ℝ) (x : TwoPointSlice L D₁ t) : ℝ :=
  if x.1.pt then twoPointSliceScale L D₁ t else 0

theorem twoPointSliceToReal_injective {L D₁ : ℝ} (hL : 0 < L) (hD₁ : 0 < D₁) (t : ℝ) :
    Function.Injective (twoPointSliceToReal L D₁ t) := by
  have hscale : twoPointSliceScale L D₁ t ≠ 0 := by
    unfold twoPointSliceScale
    split_ifs <;> linarith
  intro x y hxy
  apply twoPointSliceToBool_injective L D₁ t
  unfold twoPointSliceToReal at hxy
  unfold twoPointSliceToBool
  rcases hxb : x.1.pt with ⟨⟩ | ⟨⟩ <;> rcases hyb : y.1.pt with ⟨⟩ | ⟨⟩
  · rfl
  · rw [hxb, hyb] at hxy
    simp only [Bool.false_eq_true, ↓reduceIte] at hxy
    exact False.elim (hscale hxy.symm)
  · rw [hxb, hyb] at hxy
    simp only [Bool.false_eq_true, ↓reduceIte] at hxy
    exact False.elim (hscale hxy)
  · rfl

/-- Metric space structure on `TwoPointSlice L D₁ t` with distance $L$ at $t = 0$ and $D_1$ at
$t = 1$. -/
instance instMetricSpaceTwoPointSlice (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] (t : ℝ) :
    MetricSpace (TwoPointSlice L D₁ t) :=
  MetricSpace.induced (twoPointSliceToReal L D₁ t)
    (twoPointSliceToReal_injective Fact.out Fact.out t) inferInstance

instance instDiscreteTopologyTwoPointSlice (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] (t : ℝ) :
    DiscreteTopology (TwoPointSlice L D₁ t) :=
  Finite.instDiscreteTopology

instance instMeasurableSpaceTwoPointSlice (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] (t : ℝ) :
    MeasurableSpace (TwoPointSlice L D₁ t) :=
  _root_.borel (TwoPointSlice L D₁ t)

instance instBorelSpaceTwoPointSlice (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] (t : ℝ) :
    BorelSpace (TwoPointSlice L D₁ t) :=
  ⟨rfl⟩

instance instDiscreteMeasurableSpaceTwoPointSlice (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (t : ℝ) : DiscreteMeasurableSpace (TwoPointSlice L D₁ t) :=
  inferInstance

instance instCompleteSpaceTwoPointSlice (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] (t : ℝ) :
    CompleteSpace (TwoPointSlice L D₁ t) :=
  inferInstance

instance instSeparableSpaceTwoPointSlice (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] (t : ℝ) :
    TopologicalSpace.SeparableSpace (TwoPointSlice L D₁ t) :=
  ⟨⟨univ, Set.to_countable univ, dense_univ⟩⟩

/-- Element `(0, b)` in the time-$0$ slice `TwoPointSlice L D₁ 0`. -/
def twoPointSliceZeroElem (L D₁ : ℝ) (b : Bool) : TwoPointSlice L D₁ 0 :=
  ⟨⟨⟨0, Or.inl rfl⟩, b⟩, rfl⟩

/-- Element `(1, b)` in the time-$1$ slice `TwoPointSlice L D₁ 1`. -/
def twoPointSliceOneElem (L D₁ : ℝ) (b : Bool) : TwoPointSlice L D₁ 1 :=
  ⟨⟨⟨1, Or.inr rfl⟩, b⟩, rfl⟩

/-- Bernoulli probability measure
$(1 - w)\delta_{(0, \mathrm{false})} + w\delta_{(0, \mathrm{true})}$ on `TwoPointSlice L D₁ 0` for
$w \in [0, 1]$. -/
def twoPointBernoulliProba (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    ProbabilityMeasure (TwoPointSlice L D₁ 0) := by
  refine ⟨ENNReal.ofReal (1 - w) • Measure.dirac (twoPointSliceZeroElem L D₁ false) +
    ENNReal.ofReal w • Measure.dirac (twoPointSliceZeroElem L D₁ true), ⟨?_⟩⟩
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Conjugate heat kernel family on `TwoPointX L D₁` with parameters $q, p \in [0, 1]$:
$\nu_{x; \mathfrak{t}(x)} = \delta_x$, and for $s = 0 < \mathfrak{t}(x) = 1$,
$\nu_{(1, \mathrm{false}); 0} =
(1 - q)\delta_{(0, \mathrm{false})} + q\delta_{(0, \mathrm{true})}$ and
$\nu_{(1, \mathrm{true}); 0} =
(1 - p)\delta_{(0, \mathrm{false})} + p\delta_{(0, \mathrm{true})}$. -/
def twoPointNu (L D₁ q p : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (x : TwoPointX L D₁) (s : ℝ) (_hs : s ∈ twoPointI) (_hst : s ≤ twoPointTf L D₁ x) :
    ProbabilityMeasure (TwoPointSlice L D₁ s) := by
  by_cases h : twoPointTf L D₁ x = s
  · exact diracProba ⟨x, h⟩
  · by_cases hs0 : s = 0
    · subst hs0
      exact twoPointBernoulliProba L D₁ (if x.pt then p else q) (by split_ifs <;> assumption)
    · exfalso
      have hx : x.time.1 = 0 ∨ x.time.1 = 1 := x.time.2
      have hs : s = 0 ∨ s = 1 := _hs
      rcases hx with h0 | h1 <;> rcases hs with hs0' | hs1'
      · exact hs0 hs0'
      · change x.time.1 ≥ s at _hst
        linarith
      · exact hs0 hs0'
      · exact h (h1.trans hs1'.symm)

theorem twoPointNu_self (L D₁ q p : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (x : TwoPointX L D₁) :
    twoPointNu L D₁ q p hq hp x (twoPointTf L D₁ x) x.time.2 le_rfl =
      diracProba ⟨x, rfl⟩ := by
  unfold twoPointNu
  simp

theorem twoPointNu_eq_diracProba_of_tf_eq (L D₁ q p : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (x : TwoPointX L D₁) (t : ℝ) (ht : t ∈ twoPointI) (hxt : twoPointTf L D₁ x = t) :
    twoPointNu L D₁ q p hq hp x t ht hxt.symm.le = diracProba ⟨x, hxt⟩ := by
  subst hxt
  exact twoPointNu_self L D₁ q p hq hp x

/-- Property (7) (reproduction formula) holds unconditionally for `twoPointNu` over
$I = \{0, 1\}$. -/
theorem twoPointReproduction (L D₁ q p : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ∈ twoPointI) (ht₂ : t₂ ∈ twoPointI) (ht₃ : t₃ ∈ twoPointI)
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) (x : TwoPointSlice L D₁ t₃)
    (S : Set (TwoPointSlice L D₁ t₁)) (hS : MeasurableSet S) :
    ((twoPointNu L D₁ q p hq hp x.1 t₁ ht₁ ((ht₁₂.trans ht₂₃).trans_eq x.2.symm) :
      Measure (TwoPointSlice L D₁ t₁)) S) =
    ∫⁻ y : TwoPointSlice L D₁ t₂,
      ((twoPointNu L D₁ q p hq hp y.1 t₁ ht₁ (ht₁₂.trans_eq y.2.symm) :
        Measure (TwoPointSlice L D₁ t₁)) S)
      ∂(twoPointNu L D₁ q p hq hp x.1 t₂ ht₂ (ht₂₃.trans_eq x.2.symm) :
        Measure (TwoPointSlice L D₁ t₂)) := by
  rcases twoTime_eq_or_eq ht₁ ht₂ ht₃ ht₁₂ ht₂₃ with rfl | rfl
  · have hcongr : (fun y : TwoPointSlice L D₁ t₁ =>
        (twoPointNu L D₁ q p hq hp y.1 t₁ ht₁ (ht₁₂.trans_eq y.2.symm) :
          Measure (TwoPointSlice L D₁ t₁)) S) =
        S.indicator 1 := by
      ext y
      rw [twoPointNu_eq_diracProba_of_tf_eq L D₁ q p hq hp y.1 t₁ ht₁ y.2]
      exact Measure.dirac_apply' y hS
    rw [hcongr, lintegral_indicator_one hS]
  · rw [twoPointNu_eq_diracProba_of_tf_eq L D₁ q p hq hp x.1 t₂ ht₂ x.2]
    change _ = ∫⁻ y : TwoPointSlice L D₁ t₂,
      (twoPointNu L D₁ q p hq hp y.1 t₁ ht₁ (ht₁₂.trans_eq y.2.symm) :
        Measure (TwoPointSlice L D₁ t₁)) S ∂Measure.dirac x
    rw [lintegral_dirac' x Measurable.of_discrete]

/-- 1D Property (6) (`phi_lipschitz`) predicate for the 2-time, 2-point flow over $I = \{0, 1\}$. -/
def TwoPointPhiLipschitz (L D₁ q p : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) : Prop :=
  ∀ (s t : ℝ) (hs : s ∈ twoPointI) (_ht : t ∈ twoPointI) (hst : s < t) (T : ℝ), 0 ≤ T →
    ∀ u_s : TwoPointSlice L D₁ s → ℝ,
      Measurable u_s →
      (∀ y : TwoPointSlice L D₁ s, u_s y ∈ Icc (0 : ℝ) 1) →
      (0 < T → ∃ f_s : TwoPointSlice L D₁ s → ℝ,
        LipschitzWith (Real.toNNReal (T ^ (-(1 : ℝ) / 2))) f_s ∧
        u_s = bamlerErf ∘ f_s) →
      (∃ c : ℝ, ∀ x : TwoPointSlice L D₁ t,
        (∫ y : TwoPointSlice L D₁ s, u_s y
          ∂(twoPointNu L D₁ q p hq hp x.1 s hs (hst.le.trans_eq x.2.symm) :
            Measure (TwoPointSlice L D₁ s))) = c) ∨
      (∃ f_t : TwoPointSlice L D₁ t → ℝ,
        LipschitzWith (Real.toNNReal ((t - s + T) ^ (-(1 : ℝ) / 2))) f_t ∧
        ∀ x : TwoPointSlice L D₁ t,
          (∫ y : TwoPointSlice L D₁ s, u_s y
            ∂(twoPointNu L D₁ q p hq hp x.1 s hs (hst.le.trans_eq x.2.symm) :
              Measure (TwoPointSlice L D₁ s))) = bamlerErf (f_t x))

/-- The 2-time, 2-point metric flow over $I = \{0, 1\}$ with slice spacings $L, D_1 > 0$ and
Bernoulli conjugate heat kernels with weights $q, p \in [0, 1]$. -/
def twoPointFlow (L D₁ q p : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (hq : q ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hphi : TwoPointPhiLipschitz L D₁ q p hq hp) : MetricFlow.{0} where
  I := twoPointI
  X := TwoPointX L D₁
  tf := twoPointTf L D₁
  tf_mem := fun x => x.time.2
  metric := instMetricSpaceTwoPointSlice L D₁
  measurable := instMeasurableSpaceTwoPointSlice L D₁
  borel := instBorelSpaceTwoPointSlice L D₁
  complete := instCompleteSpaceTwoPointSlice L D₁
  separable := instSeparableSpaceTwoPointSlice L D₁
  nu := twoPointNu L D₁ q p hq hp
  nu_self := twoPointNu_self L D₁ q p hq hp
  phi_lipschitz := hphi
  reproduction := twoPointReproduction L D₁ q p hq hp

/-- Distance between `(0, false)` and `(0, true)` on `TwoPointSlice L D₁ 0` is $L$. -/
theorem twoPointSliceZero_dist (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] :
    dist (twoPointSliceZeroElem L D₁ false) (twoPointSliceZeroElem L D₁ true) = L := by
  have hL : 0 < L := Fact.out
  change |twoPointSliceToReal L D₁ 0 (twoPointSliceZeroElem L D₁ false) -
    twoPointSliceToReal L D₁ 0 (twoPointSliceZeroElem L D₁ true)| = L
  simp [twoPointSliceToReal, twoPointSliceZeroElem, twoPointSliceScale, abs_of_pos hL]

/-- Distance between `(1, false)` and `(1, true)` on `TwoPointSlice L D₁ 1` is $D_1$. -/
theorem twoPointSliceOne_dist (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)] :
    dist (twoPointSliceOneElem L D₁ false) (twoPointSliceOneElem L D₁ true) = D₁ := by
  have hD₁ : 0 < D₁ := Fact.out
  change |twoPointSliceToReal L D₁ 1 (twoPointSliceOneElem L D₁ false) -
    twoPointSliceToReal L D₁ 1 (twoPointSliceOneElem L D₁ true)| = D₁
  simp [twoPointSliceToReal, twoPointSliceOneElem, twoPointSliceScale, abs_of_pos hD₁]

/-! ### Full Lean counterexample to unconditional `ProdPhiLipschitz` over $I = \{0, 1\}$ -/

/-- Derivative of `bamlerErf` written in terms of `bamlerErfIntegrand`. -/
theorem hasDerivAt_bamlerErf_integrand (x : ℝ) :
    HasDerivAt bamlerErf (bamlerErfIntegrand x) x :=
  hasDerivAt_bamlerErf x

/-- Derivative of `bamlerErfIntegrand`: $\Phi''(x) = -(x / 2) \Phi'(x)$. -/
theorem hasDerivAt_bamlerErfIntegrand (x : ℝ) :
    HasDerivAt bamlerErfIntegrand (-(x / 2) * bamlerErfIntegrand x) x := by
  unfold bamlerErfIntegrand
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 4) (-(2 * x) / 4) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const (4 : ℝ)
    simpa using this
  have h2 := (h1.exp).const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))
  convert h2 using 1
  ring

/-- Bamler's error function $\Phi$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_bamlerErf : StrictMono bamlerErf :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_bamlerErf_integrand x).deriv]
    exact bamlerErfIntegrand_pos x

/-- Bamler's error function $\Phi$ surjects onto $(0, 1)$. -/
theorem exists_bamlerErf_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ x : ℝ, bamlerErf x = u := by
  have hbot : ∀ᶠ x in atBot, bamlerErf x < u :=
    tendsto_bamlerErf_atBot.eventually (gt_mem_nhds hu.1)
  have htop : ∀ᶠ x in atTop, u < bamlerErf x :=
    tendsto_bamlerErf_atTop.eventually (lt_mem_nhds hu.2)
  obtain ⟨a, ha⟩ := hbot.exists
  obtain ⟨b, hb⟩ := htop.exists
  exact intermediate_value_univ₂ continuous_bamlerErf continuous_const ha.le hb.le

/-- Order isomorphism $\Phi : \mathbb{R} \simeq_o (0, 1)$ induced by `bamlerErf`. -/
def bamlerErfOrderIso : ℝ ≃o Ioo (0 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective
    (fun x => ⟨bamlerErf x, bamlerErf_pos x, bamlerErf_lt_one x⟩)
    (fun _ _ h => strictMono_bamlerErf h)
    (fun ⟨u, hu⟩ => by
      obtain ⟨x, hx⟩ := exists_bamlerErf_eq hu
      exact ⟨x, Subtype.ext hx⟩)

/-- Inverse $\Phi^{-1} : \mathbb{R} \to \mathbb{R}$ of `bamlerErf` on $(0, 1)$ (extended by $0$
outside $(0, 1)$). -/
def bamlerErfInv (u : ℝ) : ℝ :=
  if hu : u ∈ Ioo (0 : ℝ) 1 then bamlerErfOrderIso.symm ⟨u, hu⟩ else 0

theorem bamlerErf_bamlerErfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    bamlerErf (bamlerErfInv u) = u := by
  simp only [bamlerErfInv, hu, ↓reduceDIte]
  exact congrArg Subtype.val (bamlerErfOrderIso.apply_symm_apply ⟨u, hu⟩)

theorem bamlerErfInv_bamlerErf (x : ℝ) :
    bamlerErfInv (bamlerErf x) = x := by
  have hu : bamlerErf x ∈ Ioo (0 : ℝ) 1 := ⟨bamlerErf_pos x, bamlerErf_lt_one x⟩
  exact strictMono_bamlerErf.injective (by rw [bamlerErf_bamlerErfInv hu])

theorem strictMonoOn_bamlerErfInv : StrictMonoOn bamlerErfInv (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h := bamlerErfOrderIso.symm.strictMono (show (⟨u, hu⟩ : Ioo (0 : ℝ) 1) < ⟨v, hv⟩ from huv)
  simpa only [bamlerErfInv, hu, hv, ↓reduceDIte] using h

theorem continuousAt_bamlerErfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt bamlerErfInv u := by
  have hcont : ContinuousOn bamlerErfInv (Ioo (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Ioo (0 : ℝ) 1).domRestrict bamlerErfInv = ⇑bamlerErfOrderIso.symm := by
      ext ⟨y, hy⟩
      simp [bamlerErfInv, hy]
    rw [heq]
    exact bamlerErfOrderIso.symm.continuous
  exact hcont.continuousAt (isOpen_Ioo.mem_nhds hu)

theorem hasDerivAt_bamlerErfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt bamlerErfInv (bamlerErfIntegrand (bamlerErfInv u))⁻¹ u := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_bamlerErfInv hu)
    (hasDerivAt_bamlerErf_integrand (bamlerErfInv u)) (bamlerErfIntegrand_pos _).ne' ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
  exact bamlerErf_bamlerErfInv hy

/-- Left Mill's ratio bound on $(-\infty, -2]$: $\Phi(x) \le \Phi'(x)$ for all $x \le -2$. -/
theorem bamlerErf_le_integrand_of_le_neg_two {x : ℝ} (hx : x ≤ -2) :
    bamlerErf x ≤ bamlerErfIntegrand x := by
  let k : ℝ → ℝ := fun y => bamlerErfIntegrand y - bamlerErf y
  have hk_deriv : ∀ y, HasDerivAt k ((-(y / 2) - 1) * bamlerErfIntegrand y) y := by
    intro y
    have h := (hasDerivAt_bamlerErfIntegrand y).sub (hasDerivAt_bamlerErf_integrand y)
    convert h using 1
    ring
  have hk_mono : MonotoneOn k (Iic (-2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic (-2)) ?_ ?_ ?_
    · exact (continuous_bamlerErfIntegrand.sub continuous_bamlerErf).continuousOn
    · exact fun y _ => (hk_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hk_deriv y).deriv]
      have hy2 : 0 ≤ -(y / 2) - 1 := by linarith [mem_Iio.mp hy]
      exact mul_nonneg hy2 (bamlerErfIntegrand_nonneg y)
  have hlim : Tendsto (fun y => -bamlerErf y) atBot (𝓝 0) := by
    simpa using tendsto_bamlerErf_atBot.neg
  have hle : ∀ᶠ y in atBot, -bamlerErf y ≤ k x := by
    filter_upwards [eventually_le_atBot x] with y hyx
    have hy2 : y ∈ Iic (-2 : ℝ) := hyx.trans hx
    have hky : k y ≤ k x := hk_mono hy2 hx hyx
    have hpos : 0 ≤ bamlerErfIntegrand y := bamlerErfIntegrand_nonneg y
    linarith
  have h0 : 0 ≤ k x := le_of_tendsto hlim hle
  linarith

/-- Right Mill's ratio bound on $[2, \infty)$: $1 - \Phi(x) \le \Phi'(x)$ for all $x \ge 2$. -/
theorem one_sub_bamlerErf_le_integrand_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    1 - bamlerErf x ≤ bamlerErfIntegrand x := by
  let k : ℝ → ℝ := fun y => bamlerErfIntegrand y + bamlerErf y - 1
  have hk_deriv : ∀ y, HasDerivAt k ((-(y / 2) + 1) * bamlerErfIntegrand y) y := by
    intro y
    have h := ((hasDerivAt_bamlerErfIntegrand y).add
      (hasDerivAt_bamlerErf_integrand y)).sub_const 1
    convert h using 1
    ring
  have hk_anti : AntitoneOn k (Ici (2 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
    · exact ((continuous_bamlerErfIntegrand.add continuous_bamlerErf).sub
        continuous_const).continuousOn
    · exact fun y _ => (hk_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hk_deriv y).deriv]
      have hy2 : -(y / 2) + 1 ≤ 0 := by linarith [mem_Ioi.mp hy]
      exact mul_nonpos_of_nonpos_of_nonneg hy2 (bamlerErfIntegrand_nonneg y)
  have hlim : Tendsto (fun y => bamlerErf y - 1) atTop (𝓝 0) := by
    simpa using tendsto_bamlerErf_atTop.sub_const 1
  have hle : ∀ᶠ y in atTop, bamlerErf y - 1 ≤ k x := by
    filter_upwards [eventually_ge_atTop x] with y hxy
    have hy2 : y ∈ Ici (2 : ℝ) := hx.trans hxy
    have hky : k y ≤ k x := hk_anti hx hy2 hxy
    have hpos : 0 ≤ bamlerErfIntegrand y := bamlerErfIntegrand_nonneg y
    linarith
  have h0 : 0 ≤ k x := le_of_tendsto hlim hle
  linarith

theorem bamlerErfIntegrand_le_zero (x : ℝ) :
    bamlerErfIntegrand x ≤ bamlerErfIntegrand 0 := by
  unfold bamlerErfIntegrand
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

theorem bamlerErfIntegrand_two_ge :
    (1 / 18 : ℝ) ≤ bamlerErfIntegrand (-2) := by
  have h_left : bamlerErf (-2) ≤ bamlerErfIntegrand (-2) :=
    bamlerErf_le_integrand_of_le_neg_two le_rfl
  have h_right : 1 - bamlerErf 2 ≤ bamlerErfIntegrand 2 :=
    one_sub_bamlerErf_le_integrand_of_two_le le_rfl
  have h_symm : bamlerErfIntegrand 2 = bamlerErfIntegrand (-2) := by
    unfold bamlerErfIntegrand
    congr 2
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope bamlerErf bamlerErfIntegrand
    (by norm_num : (-2 : ℝ) < 2) continuous_bamlerErf.continuousOn
    (fun y _ => hasDerivAt_bamlerErf_integrand y)
  have h_mid1 : bamlerErf 2 - bamlerErf (-2) = 4 * bamlerErfIntegrand c := by
    linarith [div_eq_iff (by norm_num : (2 - (-2) : ℝ) ≠ 0) |>.mp hc.symm]
  have h_mid2 : bamlerErfIntegrand c ≤ bamlerErfIntegrand 0 := bamlerErfIntegrand_le_zero c
  have h_exp : Real.exp 0 ≤ 4 * Real.exp (-1) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2)]
    have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
      nlinarith
    rw [← Real.exp_add] at h2
    have h3 : (-1 / 2 : ℝ) + (-1 / 2) = -1 := by ring
    rw [h3] at h2
    rw [Real.exp_zero]
    linarith
  have h_zero_le : bamlerErfIntegrand 0 ≤ 4 * bamlerErfIntegrand (-2) := by
    unfold bamlerErfIntegrand
    have hpi : 0 < (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
    have h1 : -(-2 : ℝ) ^ 2 / 4 = -1 := by ring
    have h0 : -(0 : ℝ) ^ 2 / 4 = 0 := by ring
    rw [h0, h1]
    nlinarith
  linarith

/-- Global lower bound $\Phi'(x) \ge \frac{1}{18} \min(\Phi(x), 1 - \Phi(x))$ for all
$x \in \mathbb{R}$. -/
theorem bamlerErfIntegrand_ge_div_eighteen (x : ℝ) :
    (1 / 18 : ℝ) * min (bamlerErf x) (1 - bamlerErf x) ≤ bamlerErfIntegrand x := by
  have hpos := bamlerErf_pos x
  have hlt := bamlerErf_lt_one x
  have hmin0 : 0 ≤ min (bamlerErf x) (1 - bamlerErf x) :=
    le_min hpos.le (sub_nonneg.mpr hlt.le)
  have hmin1 : min (bamlerErf x) (1 - bamlerErf x) ≤ bamlerErf x := min_le_left _ _
  have hmin2 : min (bamlerErf x) (1 - bamlerErf x) ≤ 1 - bamlerErf x := min_le_right _ _
  by_cases hx1 : x ≤ -2
  · calc (1 / 18 : ℝ) * min (bamlerErf x) (1 - bamlerErf x)
        ≤ bamlerErf x := by linarith
      _ ≤ bamlerErfIntegrand x := bamlerErf_le_integrand_of_le_neg_two hx1
  · by_cases hx2 : 2 ≤ x
    · calc (1 / 18 : ℝ) * min (bamlerErf x) (1 - bamlerErf x)
          ≤ 1 - bamlerErf x := by linarith
        _ ≤ bamlerErfIntegrand x := one_sub_bamlerErf_le_integrand_of_two_le hx2
    · have hx1' : -2 < x := not_le.mp hx1
      have hx2' : x < 2 := not_le.mp hx2
      have hsq : -(-2 : ℝ) ^ 2 / 4 ≤ -x ^ 2 / 4 := by nlinarith
      have hge : bamlerErfIntegrand (-2) ≤ bamlerErfIntegrand x :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
      calc (1 / 18 : ℝ) * min (bamlerErf x) (1 - bamlerErf x)
          ≤ 1 / 18 := by linarith
        _ ≤ bamlerErfIntegrand (-2) := bamlerErfIntegrand_two_ge
        _ ≤ bamlerErfIntegrand x := hge

/-- Reciprocal Gaussian density $g(z) = (\Phi'(z))^{-1}$. -/
def bamlerInvG (z : ℝ) : ℝ :=
  (bamlerErfIntegrand z)⁻¹

theorem hasDerivAt_bamlerInvG (z : ℝ) :
    HasDerivAt bamlerInvG ((z / 2) * bamlerInvG z) z := by
  unfold bamlerInvG
  have h := (hasDerivAt_bamlerErfIntegrand z).inv (bamlerErfIntegrand_pos z).ne'
  refine h.congr_deriv ?_
  have hne : bamlerErfIntegrand z ≠ 0 := (bamlerErfIntegrand_pos z).ne'
  rw [sq, neg_mul, neg_neg, mul_div_mul_right _ _ hne, div_eq_mul_inv]

/-- Second-derivative profile $J(z) = (z / 2) (\Phi'(z))^{-2}$ of $\Phi^{-1}$. -/
def bamlerInvJ (z : ℝ) : ℝ :=
  (z / 2) * (bamlerInvG z) ^ 2

theorem hasDerivAt_bamlerInvJ (z : ℝ) :
    HasDerivAt bamlerInvJ (((1 + z ^ 2) / 2) * (bamlerInvG z) ^ 2) z := by
  unfold bamlerInvJ
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) z :=
    (hasDerivAt_id z).div_const 2
  have h2 : HasDerivAt (fun y : ℝ => (bamlerInvG y) ^ 2)
      (2 * bamlerInvG z ^ (2 - 1) * ((z / 2) * bamlerInvG z)) z :=
    (hasDerivAt_bamlerInvG z).pow 2
  have h3 := h1.mul h2
  convert h3 using 1
  ring

theorem monotone_bamlerInvJ : Monotone bamlerInvJ := by
  refine monotone_of_deriv_nonneg
    (fun z => (hasDerivAt_bamlerInvJ z).differentiableAt) (fun z => ?_)
  rw [(hasDerivAt_bamlerInvJ z).deriv]
  positivity

/-- First derivative $H(u) = (\Phi^{-1})'(u) = (\Phi'(\Phi^{-1}(u)))^{-1}$ of $\Phi^{-1}$ on
$(0, 1)$. -/
def bamlerInvH (u : ℝ) : ℝ :=
  bamlerInvG (bamlerErfInv u)

theorem hasDerivAt_bamlerErfInv_H {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt bamlerErfInv (bamlerInvH u) u :=
  hasDerivAt_bamlerErfInv hu

theorem hasDerivAt_bamlerInvH {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt bamlerInvH (bamlerInvJ (bamlerErfInv u)) u := by
  have h1 := hasDerivAt_bamlerInvG (bamlerErfInv u)
  have h2 : HasDerivAt bamlerErfInv (bamlerInvG (bamlerErfInv u)) u :=
    hasDerivAt_bamlerErfInv hu
  have h3 : HasDerivAt bamlerInvH
      (bamlerErfInv u / 2 * bamlerInvG (bamlerErfInv u) * bamlerInvG (bamlerErfInv u)) u :=
    h1.comp u h2
  exact h3.congr_deriv (by unfold bamlerInvJ; ring)

/-- Symmetric chord inequality for $\Phi^{-1}$: because $(\Phi^{-1})'$ is convex on $(0, 1)$, the
average slope of $\Phi^{-1}$ on $[m - r, m + r]$ is bounded by its average slope on
$[m - R, m + R]$ whenever $0 \le r \le R$ and $[m - R, m + R] \subseteq (0, 1)$. -/
theorem bamlerErfInv_symm_sub_le {m r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hm_low : 0 < m - R) (hm_high : m + R < 1) :
    R * (bamlerErfInv (m + r) - bamlerErfInv (m - r)) ≤
      r * (bamlerErfInv (m + R) - bamlerErfInv (m - R)) := by
  have h_in : ∀ s ∈ Icc (0 : ℝ) R, m + s ∈ Ioo (0 : ℝ) 1 ∧ m - s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    exact ⟨⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩,
      ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩⟩
  let ψ : ℝ → ℝ := fun s => bamlerInvH (m + s) + bamlerInvH (m - s)
  have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) R,
      HasDerivAt ψ (bamlerInvJ (bamlerErfInv (m + s)) - bamlerInvJ (bamlerErfInv (m - s))) s := by
    intro s hs
    obtain ⟨hp, hm⟩ := h_in s hs
    have hadd : HasDerivAt (fun x : ℝ => m + x) 1 s := (hasDerivAt_id s).const_add m
    have hsub : HasDerivAt (fun x : ℝ => m - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub m
    have h1 : HasDerivAt (fun x => bamlerInvH (m + x))
        (bamlerInvJ (bamlerErfInv (m + s)) * 1) s :=
      (hasDerivAt_bamlerInvH hp).comp s hadd
    have h2 : HasDerivAt (fun x => bamlerInvH (m - x))
        (bamlerInvJ (bamlerErfInv (m - s)) * (-1)) s :=
      (hasDerivAt_bamlerInvH hm).comp s hsub
    exact (h1.add h2).congr_deriv (by ring)
  have hψ_mono : MonotoneOn ψ (Icc (0 : ℝ) R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) ?_ ?_ ?_
    · exact fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc (0 : ℝ) R := interior_subset hs
      rw [(hψ_deriv s hs').deriv]
      obtain ⟨hp, hm⟩ := h_in s hs'
      have hle : bamlerErfInv (m - s) ≤ bamlerErfInv (m + s) :=
        strictMonoOn_bamlerErfInv.monotoneOn hm hp (by linarith [hs'.1])
      exact sub_nonneg.mpr (monotone_bamlerInvJ hle)
  let F : ℝ → ℝ := fun t =>
    R * (bamlerErfInv (m + r * t) - bamlerErfInv (m - r * t)) -
      r * (bamlerErfInv (m + R * t) - bamlerErfInv (m - R * t))
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (R * r * (ψ (r * t) - ψ (R * t))) t := by
    intro t ht
    have hrt : r * t ∈ Icc (0 : ℝ) R := ⟨mul_nonneg hr ht.1, by nlinarith [ht.2]⟩
    have hRt : R * t ∈ Icc (0 : ℝ) R := ⟨by nlinarith [hr, ht.1], by nlinarith [ht.2]⟩
    obtain ⟨hrp, hrm⟩ := h_in (r * t) hrt
    obtain ⟨hRp, hRm⟩ := h_in (R * t) hRt
    have da1 : HasDerivAt (fun x : ℝ => m + r * x) r t := by
      simpa using ((hasDerivAt_id t).const_mul r).const_add m
    have da2 : HasDerivAt (fun x : ℝ => m - r * x) (-r) t := by
      simpa using ((hasDerivAt_id t).const_mul r).const_sub m
    have da3 : HasDerivAt (fun x : ℝ => m + R * x) R t := by
      simpa using ((hasDerivAt_id t).const_mul R).const_add m
    have da4 : HasDerivAt (fun x : ℝ => m - R * x) (-R) t := by
      simpa using ((hasDerivAt_id t).const_mul R).const_sub m
    have d1 : HasDerivAt (fun x => bamlerErfInv (m + r * x)) (bamlerInvH (m + r * t) * r) t :=
      HasDerivAt.comp (hh₂ := hasDerivAt_bamlerErfInv_H hrp) (hh := da1) t
    have d2 : HasDerivAt (fun x => bamlerErfInv (m - r * x)) (bamlerInvH (m - r * t) * (-r)) t :=
      HasDerivAt.comp (hh₂ := hasDerivAt_bamlerErfInv_H hrm) (hh := da2) t
    have d3 : HasDerivAt (fun x => bamlerErfInv (m + R * x)) (bamlerInvH (m + R * t) * R) t :=
      HasDerivAt.comp (hh₂ := hasDerivAt_bamlerErfInv_H hRp) (hh := da3) t
    have d4 : HasDerivAt (fun x => bamlerErfInv (m - R * x)) (bamlerInvH (m - R * t) * (-R)) t :=
      HasDerivAt.comp (hh₂ := hasDerivAt_bamlerErfInv_H hRm) (hh := da4) t
    have dF := ((d1.sub d2).const_mul R).sub ((d3.sub d4).const_mul r)
    exact dF.congr_deriv (by simp only [ψ]; ring)
  have hF_anti : AntitoneOn F (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hF_deriv t ht').deriv]
      have hrt : r * t ∈ Icc (0 : ℝ) R := ⟨mul_nonneg hr ht'.1, by nlinarith [ht'.2]⟩
      have hRt : R * t ∈ Icc (0 : ℝ) R := ⟨by nlinarith [hr, ht'.1], by nlinarith [ht'.2]⟩
      have hle : ψ (r * t) ≤ ψ (R * t) := hψ_mono hrt hRt (by nlinarith [ht'.1])
      have hRR : 0 ≤ R * r := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hRR (sub_nonpos.mpr hle)
  have h01 : F 1 ≤ F 0 := hF_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = R * (bamlerErfInv (m + r) - bamlerErfInv (m - r)) -
      r * (bamlerErfInv (m + R) - bamlerErfInv (m - R)) := by
    simp [F]
  linarith

theorem bamlerErf_sub_bounds_of_nonpos {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    bamlerErfIntegrand x * (y - x) ≤ bamlerErf y - bamlerErf x ∧
      bamlerErf y - bamlerErf x ≤ bamlerErfIntegrand y * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope bamlerErf bamlerErfIntegrand hlt
      continuous_bamlerErf.continuousOn (fun z _ => hasDerivAt_bamlerErf_integrand z)
    have hslope : bamlerErf y - bamlerErf x = bamlerErfIntegrand c * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      linarith [div_eq_iff hne |>.mp hc.symm]
    have hx_le_c : bamlerErfIntegrand x ≤ bamlerErfIntegrand c := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hc_mem.1, hc_mem.2]
    have hc_le_y : bamlerErfIntegrand c ≤ bamlerErfIntegrand y := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hc_mem.1, hc_mem.2]
    have hpos : 0 ≤ y - x := sub_nonneg.mpr hxy
    exact ⟨by nlinarith, by nlinarith⟩

/-- Hermite-Hadamard midpoint lower bound for $\Phi$ on $(-\infty, -\sqrt{2}]$: since
$\Phi'''(x) = \frac{x^2 - 2}{4} \Phi'(x) \ge 0$ for $x \le -\sqrt{2}$, $\Phi'$ is convex on
$[a, b] \subseteq (-\infty, -\sqrt{2}]$, so $\Phi(b) - \Phi(a) \ge \Phi'((a + b) / 2) (b - a)$. -/
theorem bamlerErf_sub_ge_midpoint_of_le_neg_sqrt_two {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ -Real.sqrt 2) :
    bamlerErfIntegrand ((a + b) / 2) * (b - a) ≤ bamlerErf b - bamlerErf a := by
  let d1 : ℝ → ℝ := fun x => -(x / 2) * bamlerErfIntegrand x
  have hd1_deriv : ∀ x, HasDerivAt d1 (((x ^ 2 - 2) / 4) * bamlerErfIntegrand x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -(y / 2)) (-(1 / 2 : ℝ)) x :=
      ((hasDerivAt_id x).div_const 2).neg
    have h2 := h1.mul (hasDerivAt_bamlerErfIntegrand x)
    exact h2.congr_deriv (by ring)
  have hd1_mono : MonotoneOn d1 (Iic (-Real.sqrt 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic (-Real.sqrt 2)) ?_ ?_ ?_
    · exact fun x _ => (hd1_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd1_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      rw [(hd1_deriv x).deriv]
      have hx_lt : x < -Real.sqrt 2 := mem_Iio.mp hx
      have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hx2 : 2 ≤ x ^ 2 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      exact mul_nonneg (by linarith) (bamlerErfIntegrand_nonneg x)
  let m : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hR : 0 ≤ R := by dsimp [R]; linarith
  let φ : ℝ → ℝ := fun t => bamlerErfIntegrand (m + t) + bamlerErfIntegrand (m - t)
  have hφ_deriv : ∀ t, HasDerivAt φ (d1 (m + t) - d1 (m - t)) t := by
    intro t
    have ha1 : HasDerivAt (fun x : ℝ => m + x) 1 t := (hasDerivAt_id t).const_add m
    have ha2 : HasDerivAt (fun x : ℝ => m - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub m
    have h1 : HasDerivAt (fun x => bamlerErfIntegrand (m + x)) (d1 (m + t) * 1) t :=
      (hasDerivAt_bamlerErfIntegrand (m + t)).comp t ha1
    have h2 : HasDerivAt (fun x => bamlerErfIntegrand (m - x)) (d1 (m - t) * (-1)) t :=
      (hasDerivAt_bamlerErfIntegrand (m - t)).comp t ha2
    exact (h1.add h2).congr_deriv (by ring)
  have hφ_mono : MonotoneOn φ (Icc (0 : ℝ) R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) ?_ ?_ ?_
    · exact fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) R := interior_subset ht
      rw [(hφ_deriv t).deriv]
      have hm1 : m - t ∈ Iic (-Real.sqrt 2) := by
        change m - t ≤ -Real.sqrt 2; dsimp [m, R] at ht' ⊢; linarith [ht'.1, ht'.2]
      have hm2 : m + t ∈ Iic (-Real.sqrt 2) := by
        change m + t ≤ -Real.sqrt 2; dsimp [m, R] at ht' ⊢; linarith [ht'.1, ht'.2]
      exact sub_nonneg.mpr (hd1_mono hm1 hm2 (by linarith [ht'.1]))
  let g : ℝ → ℝ := fun t =>
    bamlerErf (m + t) - bamlerErf (m - t) - 2 * bamlerErfIntegrand m * t
  have hg_deriv : ∀ t, HasDerivAt g (φ t - φ 0) t := by
    intro t
    have ha1 : HasDerivAt (fun x : ℝ => m + x) 1 t := (hasDerivAt_id t).const_add m
    have ha2 : HasDerivAt (fun x : ℝ => m - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub m
    have h1 : HasDerivAt (fun x => bamlerErf (m + x)) (bamlerErfIntegrand (m + t) * 1) t :=
      (hasDerivAt_bamlerErf_integrand (m + t)).comp t ha1
    have h2 : HasDerivAt (fun x => bamlerErf (m - x)) (bamlerErfIntegrand (m - t) * (-1)) t :=
      (hasDerivAt_bamlerErf_integrand (m - t)).comp t ha2
    have h3 : HasDerivAt (fun x => 2 * bamlerErfIntegrand m * x) (2 * bamlerErfIntegrand m) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * bamlerErfIntegrand m)
    exact ((h1.sub h2).sub h3).congr_deriv (by simp only [φ, add_zero, sub_zero]; ring)
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) ?_ ?_ ?_
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) R := interior_subset ht
      rw [(hg_deriv t).deriv]
      exact sub_nonneg.mpr (hφ_mono ⟨le_rfl, hR⟩ ht' ht'.1)
  have h0R : g 0 ≤ g R := hg_mono ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR
  have hg0 : g 0 = 0 := by simp [g]
  have h_mpR : m + R = b := by dsimp [m, R]; ring
  have h_mmR : m - R = a := by dsimp [m, R]; ring
  have hgR : g R = bamlerErf b - bamlerErf a - bamlerErfIntegrand m * (b - a) := by
    dsimp [g]
    rw [h_mpR, h_mmR]
    dsimp [R]
    ring
  linarith

/-- Base value $a = -2$ of the 2D cone test function. -/
def coneA : ℝ := -2

/-- Top value $b = -2 + \sqrt{2} / 10$ of the 2D cone test function. -/
def coneB : ℝ := -2 + Real.sqrt 2 * (1 / 10)

/-- Off-diagonal value $c = -2 + (\sqrt{2} - 1) / 10$ of the 2D cone test function. -/
def coneC : ℝ := -2 + (Real.sqrt 2 - 1) * (1 / 10)

/-- Intermediate separation point $z_* = -2 + \frac{9}{200}\sqrt{2} < (a + b) / 2$. -/
def coneZStar : ℝ := -2 + (9 / 20) * Real.sqrt 2 * (1 / 10)

/-- Midpoint $m = (a + b) / 2 = -2 + \frac{1}{20}\sqrt{2}$. -/
def coneM : ℝ := (coneA + coneB) / 2

/-- 2D Gaussian convexity violation lemma: when $q = 49 / 100$ and $p = 51 / 100$, the $\Phi$-shifts
$z_{00}, z_{11}$ of the 2D expectations of $\Phi \circ \mathrm{coneTestFn}(-2, 1/10)$ satisfy
$z_{00} - z_{11} \ge \frac{201}{100000}\sqrt{2} > \frac{1}{500}\sqrt{2}$. -/
theorem bamlerErf_cone_violation {z₀₀ z₁₁ : ℝ}
    (hz₀₀ : bamlerErf z₀₀ =
      (1 - 49 / 100) ^ 2 * bamlerErf coneB +
      2 * (49 / 100) * (1 - 49 / 100) * bamlerErf coneC +
      (49 / 100) ^ 2 * bamlerErf coneA)
    (hz₁₁ : bamlerErf z₁₁ =
      (1 - 51 / 100) ^ 2 * bamlerErf coneB +
      2 * (51 / 100) * (1 - 51 / 100) * bamlerErf coneC +
      (51 / 100) ^ 2 * bamlerErf coneA) :
    (201 / 100000 : ℝ) * Real.sqrt 2 ≤ z₀₀ - z₁₁ := by
  have hsqrt_ge : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_le : Real.sqrt 2 ≤ 29 / 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 20)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hac : coneA ≤ coneC := by unfold coneA coneC; linarith
  have hcz : coneC ≤ coneZStar := by unfold coneC coneZStar; linarith
  have hzm : coneZStar ≤ coneM := by unfold coneZStar coneM coneA coneB; linarith
  have hmb : coneM ≤ coneB := by unfold coneM coneA coneB; linarith
  have hb_sqrt : coneB ≤ -Real.sqrt 2 := by unfold coneB; linarith
  have hb0 : coneB ≤ 0 := by unfold coneB; linarith
  have hzstar0 : coneZStar ≤ 0 := hzm.trans (hmb.trans hb0)
  have hc0 : coneC ≤ 0 := hcz.trans hzstar0
  have h_b_z : bamlerErf coneB - bamlerErf coneZStar ≤
      bamlerErfIntegrand coneB * (coneB - coneZStar) :=
    (bamlerErf_sub_bounds_of_nonpos (hzm.trans hmb) hb0).2
  have h_z_c : bamlerErfIntegrand coneA * (coneZStar - coneC) ≤
      bamlerErf coneZStar - bamlerErf coneC := by
    have h1 := (bamlerErf_sub_bounds_of_nonpos hcz hzstar0).1
    have h2 : bamlerErfIntegrand coneA ≤ bamlerErfIntegrand coneC := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hac, hc0]
    have h3 : 0 ≤ coneZStar - coneC := sub_nonneg.mpr hcz
    exact (mul_le_mul_of_nonneg_right h2 h3).trans h1
  have h_z_a : bamlerErfIntegrand coneA * (coneZStar - coneA) ≤
      bamlerErf coneZStar - bamlerErf coneA :=
    (bamlerErf_sub_bounds_of_nonpos (hac.trans hcz) hzstar0).1
  have h_int_b_a : bamlerErfIntegrand coneB ≤ (6 / 5 : ℝ) * bamlerErfIntegrand coneA := by
    have hexp_diff : -coneB ^ 2 / 4 ≤ -coneA ^ 2 / 4 + 1 / 6 := by
      have hpoly : -coneB ^ 2 / 4 - (-coneA ^ 2 / 4) =
          Real.sqrt 2 / 10 - (Real.sqrt 2) ^ 2 / 400 := by
        unfold coneA coneB; ring
      linarith
    have hexp1 : Real.exp (-coneB ^ 2 / 4) ≤ Real.exp (-coneA ^ 2 / 4) * Real.exp (1 / 6) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_diff
    have hexp6 : Real.exp (1 / 6) ≤ 6 / 5 := by
      have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
        linarith [Real.add_one_le_exp (-1 / 6)]
      have h2 : Real.exp (1 / 6) * Real.exp (-1 / 6) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : 0 < Real.exp (1 / 6) := Real.exp_pos _
      nlinarith
    unfold bamlerErfIntegrand
    calc (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-coneB ^ 2 / 4)
        ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.exp (-coneA ^ 2 / 4) * Real.exp (1 / 6)) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.exp (-coneA ^ 2 / 4) * (6 / 5)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp6 (Real.exp_nonneg _)) (by positivity)
      _ = (6 / 5 : ℝ) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-coneA ^ 2 / 4)) := by ring
  have h_z00_le_zstar : z₀₀ ≤ coneZStar := by
    apply strictMono_bamlerErf.le_iff_le.mp
    have hdecomp : bamlerErf z₀₀ - bamlerErf coneZStar =
        (51 / 100) ^ 2 * (bamlerErf coneB - bamlerErf coneZStar) -
        2 * (49 / 100) * (51 / 100) * (bamlerErf coneZStar - bamlerErf coneC) -
        (49 / 100) ^ 2 * (bamlerErf coneZStar - bamlerErf coneA) := by
      rw [hz₀₀]; ring
    have hbz_pos : 0 ≤ coneB - coneZStar := sub_nonneg.mpr (hzm.trans hmb)
    have h_b_z' : bamlerErf coneB - bamlerErf coneZStar ≤
        (6 / 5 : ℝ) * bamlerErfIntegrand coneA * (coneB - coneZStar) :=
      h_b_z.trans (mul_le_mul_of_nonneg_right h_int_b_a hbz_pos)
    have h_comb : (51 / 100 : ℝ) ^ 2 * ((6 / 5 : ℝ) * (coneB - coneZStar)) -
        2 * (49 / 100) * (51 / 100) * (coneZStar - coneC) -
        (49 / 100) ^ 2 * (coneZStar - coneA) ≤ 0 := by
      unfold coneA coneB coneC coneZStar
      linarith
    have h_factor : bamlerErf z₀₀ - bamlerErf coneZStar ≤
        bamlerErfIntegrand coneA *
          ((51 / 100 : ℝ) ^ 2 * ((6 / 5 : ℝ) * (coneB - coneZStar)) -
          2 * (49 / 100) * (51 / 100) * (coneZStar - coneC) -
          (49 / 100) ^ 2 * (coneZStar - coneA)) := by
      linarith
    have h_nonpos : bamlerErf z₀₀ - bamlerErf coneZStar ≤ 0 :=
      h_factor.trans (mul_nonpos_of_nonneg_of_nonpos (bamlerErfIntegrand_nonneg coneA) h_comb)
    linarith
  have h_diff_00_11 : bamlerErf z₀₀ - bamlerErf z₁₁ =
      (1 / 50 : ℝ) * (bamlerErf coneB - bamlerErf coneA) := by
    rw [hz₀₀, hz₁₁]; ring
  have hab : coneA ≤ coneB := (hac.trans hcz).trans (hzm.trans hmb)
  have h_ab_mid : bamlerErfIntegrand coneM * (coneB - coneA) ≤
      bamlerErf coneB - bamlerErf coneA :=
    bamlerErf_sub_ge_midpoint_of_le_neg_sqrt_two hab hb_sqrt
  have h_z11_le_z00 : z₁₁ ≤ z₀₀ := by
    apply strictMono_bamlerErf.le_iff_le.mp
    have : bamlerErf coneA ≤ bamlerErf coneB := strictMono_bamlerErf.monotone hab
    linarith
  have h_z00_z11_ub : bamlerErf z₀₀ - bamlerErf z₁₁ ≤
      bamlerErfIntegrand coneZStar * (z₀₀ - z₁₁) := by
    have h1 := (bamlerErf_sub_bounds_of_nonpos h_z11_le_z00 (h_z00_le_zstar.trans hzstar0)).2
    have h2 : bamlerErfIntegrand z₀₀ ≤ bamlerErfIntegrand coneZStar := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [h_z00_le_zstar, hzstar0]
    have h3 : 0 ≤ z₀₀ - z₁₁ := sub_nonneg.mpr h_z11_le_z00
    exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
  have h_int_m_zstar :
      (201 / 200 : ℝ) * bamlerErfIntegrand coneZStar ≤ bamlerErfIntegrand coneM := by
    have hexp_diff : -coneZStar ^ 2 / 4 + 1 / 200 ≤ -coneM ^ 2 / 4 := by
      have hpoly : -coneM ^ 2 / 4 - (-coneZStar ^ 2 / 4) =
          Real.sqrt 2 / 200 - 19 * (Real.sqrt 2) ^ 2 / 160000 := by
        unfold coneM coneZStar coneA coneB; ring
      linarith
    have hexp1 :
        Real.exp (-coneZStar ^ 2 / 4) * Real.exp (1 / 200) ≤ Real.exp (-coneM ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_diff
    have hexp200 : (201 / 200 : ℝ) ≤ Real.exp (1 / 200) := by
      linarith [Real.add_one_le_exp (1 / 200)]
    unfold bamlerErfIntegrand
    calc (201 / 200 : ℝ) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-coneZStar ^ 2 / 4))
        = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.exp (-coneZStar ^ 2 / 4) * (201 / 200)) := by
          ring
      _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
            (Real.exp (-coneZStar ^ 2 / 4) * Real.exp (1 / 200)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp200 (Real.exp_nonneg _)) (by positivity)
      _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-coneM ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hba_eq : coneB - coneA = Real.sqrt 2 * (1 / 10) := by unfold coneA coneB; ring
  have h_chain :
      bamlerErfIntegrand coneZStar * ((201 / 100000 : ℝ) * Real.sqrt 2) ≤
        bamlerErfIntegrand coneZStar * (z₀₀ - z₁₁) := by
    have hba_pos : 0 ≤ coneB - coneA := sub_nonneg.mpr hab
    have h1 : (201 / 200 : ℝ) * bamlerErfIntegrand coneZStar * (coneB - coneA) ≤
        bamlerErfIntegrand coneM * (coneB - coneA) :=
      mul_le_mul_of_nonneg_right h_int_m_zstar hba_pos
    have h2 : (201 / 200 : ℝ) * bamlerErfIntegrand coneZStar * (coneB - coneA) ≤
        bamlerErf coneB - bamlerErf coneA :=
      h1.trans h_ab_mid
    rw [hba_eq] at h2
    linarith
  exact le_of_mul_le_mul_left h_chain (bamlerErfIntegrand_pos coneZStar)

/-- Uniform $T \ge 0$ 1D $\Phi$-shift bound $|z_p - z_q| \le 1$ for $q = 49 / 100$,
$p = 51 / 100$ over all $y_0, y_1 \in [0, 1]$. -/
theorem abs_sub_le_one_of_bamlerErf_q49_p51 {y₀ y₁ zq zp : ℝ}
    (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Icc (0 : ℝ) 1)
    (hzq : bamlerErf zq = (1 - 49 / 100) * y₀ + (49 / 100) * y₁)
    (hzp : bamlerErf zp = (1 - 51 / 100) * y₀ + (51 / 100) * y₁) :
    |zp - zq| ≤ 1 := by
  have hsub : ∀ {a b za zb : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      bamlerErf za = (1 - 49 / 100) * a + (49 / 100) * b →
      bamlerErf zb = (1 - 51 / 100) * a + (51 / 100) * b →
      zb - za ≤ 1 := by
    intro a b za zb ha hb hab hza hzb
    have hza_lt_zb : za < zb := by
      apply strictMono_bamlerErf.lt_iff_lt.mp
      rw [hza, hzb]; linarith
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope bamlerErf bamlerErfIntegrand hza_lt_zb
      continuous_bamlerErf.continuousOn (fun y _ => hasDerivAt_bamlerErf_integrand y)
    have hslope : bamlerErf zb - bamlerErf za = bamlerErfIntegrand c * (zb - za) := by
      have hne : zb - za ≠ 0 := sub_ne_zero.mpr hza_lt_zb.ne'
      linarith [div_eq_iff hne |>.mp hc.symm]
    have hdiff : bamlerErf zb - bamlerErf za = (2 / 100 : ℝ) * (b - a) := by
      rw [hza, hzb]; ring
    have h_c_gt : bamlerErf za < bamlerErf c := strictMono_bamlerErf hc_mem.1
    have h_c_lt : bamlerErf c < bamlerErf zb := strictMono_bamlerErf hc_mem.2
    have h_min : (49 / 100 : ℝ) * (b - a) ≤ min (bamlerErf c) (1 - bamlerErf c) :=
      le_min (by linarith [ha.1]) (by linarith [hb.2])
    have h_int : (1 / 18 : ℝ) * ((49 / 100 : ℝ) * (b - a)) ≤ bamlerErfIntegrand c := by
      calc (1 / 18 : ℝ) * ((49 / 100 : ℝ) * (b - a))
          ≤ (1 / 18 : ℝ) * min (bamlerErf c) (1 - bamlerErf c) := by linarith
        _ ≤ bamlerErfIntegrand c := bamlerErfIntegrand_ge_div_eighteen c
    have hpos : 0 < b - a := sub_pos.mpr hab
    nlinarith
  rcases lt_trichotomy y₀ y₁ with hlt | rfl | hgt
  · have h1 := hsub hy₀ hy₁ hlt hzq hzp
    have h2 : zq < zp := by
      apply strictMono_bamlerErf.lt_iff_lt.mp
      rw [hzq, hzp]; linarith
    rw [abs_of_pos (sub_pos.mpr h2)]
    exact h1
  · have heq : bamlerErf zq = bamlerErf zp := by rw [hzq, hzp]; ring
    have hzz : zq = zp := strictMono_bamlerErf.injective heq
    simp [hzz]
  · have hzq' : bamlerErf zp = (1 - 49 / 100) * y₁ + (49 / 100) * y₀ := by rw [hzp]; ring
    have hzp' : bamlerErf zq = (1 - 51 / 100) * y₁ + (51 / 100) * y₀ := by rw [hzq]; ring
    have h1 := hsub hy₁ hy₀ hgt hzq' hzp'
    have h2 : zp < zq := by
      apply strictMono_bamlerErf.lt_iff_lt.mp
      rw [hzq, hzp]; linarith
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)]
    exact h1

/-- Exact symmetric 1D $\Phi$-slope bound $|z_p - z_q| \le \frac{1}{50} |b - a|$ for
$q = 49 / 100$, $p = 51 / 100$ over all $a, b \in \mathbb{R}$. -/
theorem abs_sub_le_of_bamlerErf_q49_p51_symm {a b zq zp : ℝ}
    (hzq : bamlerErf zq = (1 - 49 / 100) * bamlerErf a + (49 / 100) * bamlerErf b)
    (hzp : bamlerErf zp = (1 - 51 / 100) * bamlerErf a + (51 / 100) * bamlerErf b) :
    |zp - zq| ≤ (1 / 50 : ℝ) * |b - a| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hua : bamlerErf a ∈ Ioo (0 : ℝ) 1 := ⟨bamlerErf_pos a, bamlerErf_lt_one a⟩
    have hub : bamlerErf b ∈ Ioo (0 : ℝ) 1 := ⟨bamlerErf_pos b, bamlerErf_lt_one b⟩
    let m : ℝ := (bamlerErf a + bamlerErf b) / 2
    let R : ℝ := (bamlerErf b - bamlerErf a) / 2
    let r : ℝ := (1 / 50 : ℝ) * R
    have huab : bamlerErf a < bamlerErf b := strictMono_bamlerErf hlt
    have hR : 0 < R := by dsimp [R]; linarith
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrR : r ≤ R := by dsimp [r]; linarith
    have hm_low : 0 < m - R := by
      have : m - R = bamlerErf a := by dsimp [m, R]; ring
      rw [this]; exact hua.1
    have hm_high : m + R < 1 := by
      have : m + R = bamlerErf b := by dsimp [m, R]; ring
      rw [this]; exact hub.2
    have hsymm := bamlerErfInv_symm_sub_le hr hrR hm_low hm_high
    have h_mr : m - r = bamlerErf zq := by rw [hzq]; dsimp [m, r, R]; ring
    have h_pr : m + r = bamlerErf zp := by rw [hzp]; dsimp [m, r, R]; ring
    have h_mR : m - R = bamlerErf a := by dsimp [m, R]; ring
    have h_pR : m + R = bamlerErf b := by dsimp [m, R]; ring
    rw [h_mr, h_pr, h_mR, h_pR, bamlerErfInv_bamlerErf, bamlerErfInv_bamlerErf,
      bamlerErfInv_bamlerErf, bamlerErfInv_bamlerErf] at hsymm
    have hzq_lt_zp : zq < zp := by
      apply strictMono_bamlerErf.lt_iff_lt.mp
      rw [hzq, hzp]; linarith
    rw [abs_of_pos (sub_pos.mpr hzq_lt_zp), abs_of_pos (sub_pos.mpr hlt)]
    have h2 : R * (zp - zq) ≤ R * ((1 / 50 : ℝ) * (b - a)) := by
      dsimp [r] at hsymm
      linarith
    exact le_of_mul_le_mul_left h2 hR
  · have heq : bamlerErf zq = bamlerErf zp := by rw [hzq, hzp]; ring
    have hzz : zq = zp := strictMono_bamlerErf.injective heq
    simp [hzz]
  · have hua : bamlerErf b ∈ Ioo (0 : ℝ) 1 := ⟨bamlerErf_pos b, bamlerErf_lt_one b⟩
    have hub : bamlerErf a ∈ Ioo (0 : ℝ) 1 := ⟨bamlerErf_pos a, bamlerErf_lt_one a⟩
    let m : ℝ := (bamlerErf b + bamlerErf a) / 2
    let R : ℝ := (bamlerErf a - bamlerErf b) / 2
    let r : ℝ := (1 / 50 : ℝ) * R
    have huab : bamlerErf b < bamlerErf a := strictMono_bamlerErf hgt
    have hR : 0 < R := by dsimp [R]; linarith
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrR : r ≤ R := by dsimp [r]; linarith
    have hm_low : 0 < m - R := by
      have : m - R = bamlerErf b := by dsimp [m, R]; ring
      rw [this]; exact hua.1
    have hm_high : m + R < 1 := by
      have : m + R = bamlerErf a := by dsimp [m, R]; ring
      rw [this]; exact hub.2
    have hsymm := bamlerErfInv_symm_sub_le hr hrR hm_low hm_high
    have h_mr : m - r = bamlerErf zp := by rw [hzp]; dsimp [m, r, R]; ring
    have h_pr : m + r = bamlerErf zq := by rw [hzq]; dsimp [m, r, R]; ring
    have h_mR : m - R = bamlerErf b := by dsimp [m, R]; ring
    have h_pR : m + R = bamlerErf a := by dsimp [m, R]; ring
    rw [h_mr, h_pr, h_mR, h_pR, bamlerErfInv_bamlerErf, bamlerErfInv_bamlerErf,
      bamlerErfInv_bamlerErf, bamlerErfInv_bamlerErf] at hsymm
    have hzp_lt_zq : zp < zq := by
      apply strictMono_bamlerErf.lt_iff_lt.mp
      rw [hzq, hzp]; linarith
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hzp_lt_zq),
      abs_sub_comm b a, abs_of_pos (sub_pos.mpr hgt)]
    have h2 : R * (zq - zp) ≤ R * ((1 / 50 : ℝ) * (a - b)) := by
      dsimp [r] at hsymm
      linarith
    exact le_of_mul_le_mul_left h2 hR

theorem rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
  have h : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
  rw [h, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

/-- Bochner integral of a function on `TwoPointSlice L D₁ 0` against `twoPointBernoulliProba`. -/
theorem integral_twoPointBernoulliProba (L D₁ : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (f : TwoPointSlice L D₁ 0 → ℝ) :
    (∫ y : TwoPointSlice L D₁ 0, f y
      ∂(twoPointBernoulliProba L D₁ w hw : Measure (TwoPointSlice L D₁ 0))) =
      (1 - w) * f (twoPointSliceZeroElem L D₁ false) +
        w * f (twoPointSliceZeroElem L D₁ true) := by
  let x₀ := twoPointSliceZeroElem L D₁ false
  let x₁ := twoPointSliceZeroElem L D₁ true
  let μ₀ : Measure (TwoPointSlice L D₁ 0) := ENNReal.ofReal (1 - w) • Measure.dirac x₀
  let μ₁ : Measure (TwoPointSlice L D₁ 0) := ENNReal.ofReal w • Measure.dirac x₁
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, ENNReal.ofReal_lt_top]⟩
  change (∫ y, f y ∂(μ₀ + μ₁)) = (1 - w) * f x₀ + w * f x₁
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [μ₀, μ₁, integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2), ENNReal.toReal_ofReal hw.1]

theorem twoPointSlice_dist_eq (L D₁ t : ℝ) [Fact (0 < L)] [Fact (0 < D₁)]
    (x y : TwoPointSlice L D₁ t) :
    dist x y = boolDist (twoPointSliceScale L D₁ t) x.1.pt y.1.pt := by
  have hL : 0 < L := Fact.out
  have hD₁ : 0 < D₁ := Fact.out
  have hscale : 0 < twoPointSliceScale L D₁ t := by
    unfold twoPointSliceScale; split_ifs <;> assumption
  change |twoPointSliceToReal L D₁ t x - twoPointSliceToReal L D₁ t y| = _
  unfold twoPointSliceToReal boolDist
  rcases x.1.pt with ⟨⟩ | ⟨⟩ <;> rcases y.1.pt with ⟨⟩ | ⟨⟩ <;>
    simp [abs_of_pos hscale]

instance instFactPosCounterL : Fact ((0 : ℝ) < 800) := ⟨by norm_num⟩
instance instFactPosCounterD₁ : Fact ((0 : ℝ) < 401 / 25) := ⟨by norm_num⟩

/-- Proof of 1D Property (6) (`TwoPointPhiLipschitz`) for the 2-time, 2-point flow over
$I = \{0, 1\}$ with parameters $L = 800$, $D_1 = 401 / 25$, $q = 49 / 100$, $p = 51 / 100$. -/
theorem twoPointPhiLipschitz_counterexample :
    TwoPointPhiLipschitz 800 (401 / 25) (49 / 100) (51 / 100)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ := by
  intro s t hs ht hst T hT u_s _ hu_s hT_lip
  have hs0 : s = 0 := by
    rcases hs with rfl | rfl
    · rfl
    · rcases ht with rfl | rfl <;> linarith
  have ht1 : t = 1 := by
    rcases ht with rfl | rfl
    · linarith
    · rfl
  subst hs0; subst ht1
  let x₀ := twoPointSliceZeroElem 800 (401 / 25) false
  let x₁ := twoPointSliceZeroElem 800 (401 / 25) true
  let y₀ := u_s x₀
  let y₁ := u_s x₁
  have hy₀ : y₀ ∈ Icc (0 : ℝ) 1 := hu_s x₀
  have hy₁ : y₁ ∈ Icc (0 : ℝ) 1 := hu_s x₁
  have hint_eq : ∀ x : TwoPointSlice 800 (401 / 25) 1,
      (∫ y : TwoPointSlice 800 (401 / 25) 0, u_s y
        ∂(twoPointNu 800 (401 / 25) (49 / 100) (51 / 100)
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          x.1 0 (Or.inl rfl) (by linarith [x.2]) : Measure _)) =
      (1 - (if x.1.pt then (51 / 100 : ℝ) else 49 / 100)) * y₀ +
        (if x.1.pt then (51 / 100 : ℝ) else 49 / 100) * y₁ := by
    intro x
    have hnu : twoPointNu 800 (401 / 25) (49 / 100) (51 / 100)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        x.1 0 (Or.inl rfl) (by linarith [x.2]) =
      twoPointBernoulliProba 800 (401 / 25) (if x.1.pt then 51 / 100 else 49 / 100)
        (by split_ifs <;> constructor <;> norm_num) := by
      unfold twoPointNu
      have htf : twoPointTf 800 (401 / 25) x.1 ≠ 0 := by rw [x.2]; norm_num
      simp [htf]
    rw [hnu, integral_twoPointBernoulliProba]
  by_cases hy : y₀ = y₁
  · left
    refine ⟨y₀, fun x => ?_⟩
    rw [hint_eq x, ← hy]
    ring
  · right
    let Iq : ℝ := (1 - 49 / 100) * y₀ + (49 / 100) * y₁
    let Ip : ℝ := (1 - 51 / 100) * y₀ + (51 / 100) * y₁
    have hIq : Iq ∈ Ioo (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact ⟨by dsimp [Iq]; linarith [hy₀.1], by dsimp [Iq]; linarith [hy₁.2]⟩
      · exact ⟨by dsimp [Iq]; linarith [hy₁.1], by dsimp [Iq]; linarith [hy₀.2]⟩
    have hIp : Ip ∈ Ioo (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact ⟨by dsimp [Ip]; linarith [hy₀.1], by dsimp [Ip]; linarith [hy₁.2]⟩
      · exact ⟨by dsimp [Ip]; linarith [hy₁.1], by dsimp [Ip]; linarith [hy₀.2]⟩
    let zq := bamlerErfInv Iq
    let zp := bamlerErfInv Ip
    have hzq : bamlerErf zq = (1 - 49 / 100) * y₀ + (49 / 100) * y₁ := bamlerErf_bamlerErfInv hIq
    have hzp : bamlerErf zp = (1 - 51 / 100) * y₀ + (51 / 100) * y₁ := bamlerErf_bamlerErfInv hIp
    let f_t : TwoPointSlice 800 (401 / 25) 1 → ℝ := fun x => if x.1.pt then zp else zq
    refine ⟨f_t, ?_, fun x => ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x₁' x₂'
      have h1T_pos : 0 < 1 - (0 : ℝ) + T := by linarith
      rw [Real.coe_toNNReal _ (by positivity), rpow_neg_half_eq_inv_sqrt h1T_pos.le,
        twoPointSlice_dist_eq]
      have hscale : twoPointSliceScale 800 (401 / 25) 1 = 401 / 25 := by
        unfold twoPointSliceScale; norm_num
      rw [hscale]
      have hbound : |zp - zq| ≤ (Real.sqrt (1 + T))⁻¹ * (401 / 25) := by
        have h1T_eq : 1 - (0 : ℝ) + T = 1 + T := by ring
        rw [← h1T_eq]
        by_cases hT200 : T ≤ 200
        · have h1 : |zp - zq| ≤ 1 := abs_sub_le_one_of_bamlerErf_q49_p51 hy₀ hy₁ hzq hzp
          have hsqrt_le : Real.sqrt (1 - 0 + T) ≤ 15 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)]
            exact Real.sqrt_le_sqrt (by linarith)
          have hsqrt_pos : 0 < Real.sqrt (1 - 0 + T) := Real.sqrt_pos.mpr h1T_pos
          have hinv : (15 : ℝ)⁻¹ ≤ (Real.sqrt (1 - 0 + T))⁻¹ :=
            inv_anti₀ hsqrt_pos hsqrt_le
          linarith
        · have hT200' : 200 < T := not_le.mp hT200
          have hT_pos : 0 < T := by linarith
          obtain ⟨f_s, hf_s_lip, hfs_eq⟩ := hT_lip hT_pos
          have hy₀_eq : y₀ = bamlerErf (f_s x₀) := congrFun hfs_eq x₀
          have hy₁_eq : y₁ = bamlerErf (f_s x₁) := congrFun hfs_eq x₁
          rw [hy₀_eq, hy₁_eq] at hzq hzp
          have h_symm := abs_sub_le_of_bamlerErf_q49_p51_symm hzq hzp
          have hfs_dist := lipschitzWith_iff_dist_le_mul.mp hf_s_lip x₁ x₀
          rw [Real.coe_toNNReal _ (by positivity), rpow_neg_half_eq_inv_sqrt hT_pos.le,
            Real.dist_eq, dist_comm x₁ x₀, twoPointSliceZero_dist] at hfs_dist
          have hsqrt_ratio : Real.sqrt (1 - 0 + T) ≤ (401 / 400 : ℝ) * Real.sqrt T := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 401 / 400),
              ← Real.sqrt_mul (by norm_num)]
            exact Real.sqrt_le_sqrt (by linarith)
          have hsqrt1_pos : 0 < Real.sqrt (1 - 0 + T) := Real.sqrt_pos.mpr h1T_pos
          have hinv_ratio : ((401 / 400 : ℝ) * Real.sqrt T)⁻¹ ≤ (Real.sqrt (1 - 0 + T))⁻¹ :=
            inv_anti₀ hsqrt1_pos hsqrt_ratio
          rw [mul_inv] at hinv_ratio
          linarith
      have hbound' : |zq - zp| ≤ (Real.sqrt (1 + T))⁻¹ * (401 / 25) := by
        rwa [abs_sub_comm]
      dsimp [f_t, boolDist]
      rcases x₁'.1.pt with ⟨⟩ | ⟨⟩ <;> rcases x₂'.1.pt with ⟨⟩ | ⟨⟩ <;>
        simp [Real.dist_eq, hbound, hbound']
    · rw [hint_eq x]
      dsimp [f_t]
      split_ifs with hpt
      · rw [hzp]
      · rw [hzq]

/-- Unconditional 2-time, 2-point `MetricFlow` over $I = \{0, 1\}$ with parameters $L = 800$,
$D_1 = 401 / 25$, $q = 49 / 100$, $p = 51 / 100$. -/
def counterexampleFlow : MetricFlow.{0} :=
  twoPointFlow 800 (401 / 25) (49 / 100) (51 / 100)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    twoPointPhiLipschitz_counterexample

/-- Element `(b₁, b₂)` in the time-$1$ product slice of `counterexampleFlow` with itself. -/
def counterexampleProdSliceOneElem (b₁ b₂ : Bool) :
    counterexampleFlow.ProdSlice counterexampleFlow 1 :=
  ⟨⟨((twoPointSliceOneElem 800 (401 / 25) b₁).1,
     (twoPointSliceOneElem 800 (401 / 25) b₂).1), rfl⟩, rfl⟩

/-- The 2D cone test function `coneTestFn (-2) (1 / 10)` on the time-$0$ product slice of
`counterexampleFlow`. -/
def counterexampleConeFn
    (y : counterexampleFlow.ProdSlice counterexampleFlow 0) : ℝ :=
  coneTestFn (-2) (1 / 10) (y.1.1.1.pt, y.1.1.2.pt)

theorem lipschitzWith_counterexampleConeFn :
    LipschitzWith (Real.toNNReal ((64000000 : ℝ) ^ (-(1 : ℝ) / 2)))
      counterexampleConeFn := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  have hsqrt : Real.sqrt 64000000 = 8000 := by
    rw [show (64000000 : ℝ) = 8000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.coe_toNNReal _ (by positivity), rpow_neg_half_eq_inv_sqrt (by norm_num),
    hsqrt, Real.dist_eq, MetricFlow.prodSlice_dist_eq]
  have h1 : dist (MetricFlow.prodSliceEquiv counterexampleFlow counterexampleFlow 0 y₁).1
      (MetricFlow.prodSliceEquiv counterexampleFlow counterexampleFlow 0 y₂).1 =
      8000 * boolDist (1 / 10) y₁.1.1.1.pt y₂.1.1.1.pt := by
    change dist (⟨y₁.1.1.1, y₁.2⟩ : TwoPointSlice 800 (401 / 25) 0) ⟨y₂.1.1.1, y₂.2⟩ = _
    rw [twoPointSlice_dist_eq]
    unfold twoPointSliceScale boolDist
    rcases y₁.1.1.1.pt with ⟨⟩ | ⟨⟩ <;> rcases y₂.1.1.1.pt with ⟨⟩ | ⟨⟩ <;> norm_num
  have h2 : dist (MetricFlow.prodSliceEquiv counterexampleFlow counterexampleFlow 0 y₁).2
      (MetricFlow.prodSliceEquiv counterexampleFlow counterexampleFlow 0 y₂).2 =
      8000 * boolDist (1 / 10) y₁.1.1.2.pt y₂.1.1.2.pt := by
    change dist (⟨y₁.1.1.2, y₁.1.2.symm.trans y₁.2⟩ : TwoPointSlice 800 (401 / 25) 0)
      ⟨y₂.1.1.2, y₂.1.2.symm.trans y₂.2⟩ = _
    rw [twoPointSlice_dist_eq]
    unfold twoPointSliceScale boolDist
    rcases y₁.1.1.2.pt with ⟨⟩ | ⟨⟩ <;> rcases y₂.1.1.2.pt with ⟨⟩ | ⟨⟩ <;> norm_num
  rw [h1, h2]
  have hsq : (8000 * boolDist (1 / 10) y₁.1.1.1.pt y₂.1.1.1.pt) ^ 2 +
      (8000 * boolDist (1 / 10) y₁.1.1.2.pt y₂.1.1.2.pt) ^ 2 =
      8000 ^ 2 * (boolDist (1 / 10) y₁.1.1.1.pt y₂.1.1.1.pt ^ 2 +
        boolDist (1 / 10) y₁.1.1.2.pt y₂.1.1.2.pt ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcone := coneTestFn_dist_le (-2) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (y₁.1.1.1.pt, y₁.1.1.2.pt) (y₂.1.1.1.pt, y₂.1.1.2.pt)
  unfold counterexampleConeFn
  unfold boolProdDist at hcone
  linarith

theorem integral_prodNu_counterexample (b : Bool) :
    (∫ y : counterexampleFlow.ProdSlice counterexampleFlow 0,
      (bamlerErf ∘ counterexampleConeFn) y
      ∂(MetricFlow.prodNu counterexampleFlow counterexampleFlow rfl
        (counterexampleProdSliceOneElem b b).1 0 (Or.inl rfl)
        (by change (0 : ℝ) ≤ 1; norm_num) : Measure _)) =
    (1 - (if b then (51 / 100 : ℝ) else 49 / 100)) ^ 2 * bamlerErf coneB +
      2 * (if b then (51 / 100 : ℝ) else 49 / 100) *
        (1 - (if b then (51 / 100 : ℝ) else 49 / 100)) * bamlerErf coneC +
      (if b then (51 / 100 : ℝ) else 49 / 100) ^ 2 * bamlerErf coneA := by
  let X := counterexampleFlow
  let e := (MetricFlow.prodSliceMeasurableEquiv X X 0).symm
  let w : ℝ := if b then 51 / 100 else 49 / 100
  have hw : w ∈ Icc (0 : ℝ) 1 := by
    dsimp [w]; split_ifs <;> constructor <;> norm_num
  dsimp only [MetricFlow.prodNu, ProbabilityMeasure.coe_mk]
  rw [integral_map_equiv e]
  have : Finite (X.Slice 0 × X.Slice 0) := by
    change Finite (TwoPointSlice 800 (401 / 25) 0 × TwoPointSlice 800 (401 / 25) 0)
    infer_instance
  have : DiscreteMeasurableSpace (X.Slice 0 × X.Slice 0) := by
    change DiscreteMeasurableSpace
      (TwoPointSlice 800 (401 / 25) 0 × TwoPointSlice 800 (401 / 25) 0)
    infer_instance
  rw [integral_prod _ Integrable.of_finite]
  have hnu : (X.nu (counterexampleProdSliceOneElem b b).1.1.1 0 (Or.inl rfl)
      (by change (0 : ℝ) ≤ 1; norm_num) : Measure (X.Slice 0)) =
      (twoPointBernoulliProba 800 (401 / 25) w hw : Measure (TwoPointSlice 800 (401 / 25) 0)) := by
    change (twoPointNu 800 (401 / 25) (49 / 100) (51 / 100)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (twoPointSliceOneElem 800 (401 / 25) b).1 0 (Or.inl rfl)
      (by change (0 : ℝ) ≤ 1; norm_num) : Measure (TwoPointSlice 800 (401 / 25) 0)) = _
    unfold twoPointNu twoPointTf twoPointSliceOneElem
    simp [w]
  have h1 : ∀ f : X.Slice 0 → ℝ,
      (∫ z : X.Slice 0, f z ∂(X.nu (counterexampleProdSliceOneElem b b).1.1.1 0 (Or.inl rfl)
        (by change (0 : ℝ) ≤ 1; norm_num) : Measure (X.Slice 0))) =
      (1 - w) * f (twoPointSliceZeroElem 800 (401 / 25) false) +
        w * f (twoPointSliceZeroElem 800 (401 / 25) true) := by
    intro f
    rw [← integral_twoPointBernoulliProba 800 (401 / 25) w hw f]
    exact congrArg (fun μ : Measure (TwoPointSlice 800 (401 / 25) 0) => ∫ z, f z ∂μ) hnu
  have h2 : ∀ z₁ : X.Slice 0,
      (∫ z₂ : X.Slice 0, (bamlerErf ∘ counterexampleConeFn) (e (z₁, z₂))
        ∂(X.nu (counterexampleProdSliceOneElem b b).1.1.2 0 (Or.inl rfl)
          (by change (0 : ℝ) ≤ 1; norm_num) : Measure (X.Slice 0))) =
      (1 - w) * (bamlerErf ∘ counterexampleConeFn)
          (e (z₁, twoPointSliceZeroElem 800 (401 / 25) false)) +
        w * (bamlerErf ∘ counterexampleConeFn)
          (e (z₁, twoPointSliceZeroElem 800 (401 / 25) true)) :=
    fun z₁ => h1 (fun z₂ => (bamlerErf ∘ counterexampleConeFn) (e (z₁, z₂)))
  rw [integral_congr_ae (ae_of_all _ h2), h1]
  have he : ∀ b₁ b₂ : Bool,
      (bamlerErf ∘ counterexampleConeFn)
        (e (twoPointSliceZeroElem 800 (401 / 25) b₁, twoPointSliceZeroElem 800 (401 / 25) b₂)) =
      bamlerErf (coneTestFn (-2) (1 / 10) (b₁, b₂)) := fun _ _ => rfl
  simp only [he, coneTestFn, coneA, coneB, coneC, w]
  ring

/-- The Cartesian product of `counterexampleFlow` with itself over $I = \{0, 1\}$ violates
Property (6) (`ProdPhiLipschitz`). -/
theorem not_counterexampleFlow_prodPhiLipschitz :
    ¬ counterexampleFlow.ProdPhiLipschitz counterexampleFlow rfl := by
  intro hprod
  let X := counterexampleFlow
  let u_s : X.ProdSlice X 0 → ℝ := bamlerErf ∘ counterexampleConeFn
  have hu_meas : Measurable u_s :=
    continuous_bamlerErf.measurable.comp lipschitzWith_counterexampleConeFn.continuous.measurable
  have hu_mem : ∀ y : X.ProdSlice X 0, u_s y ∈ Icc (0 : ℝ) 1 :=
    fun y => ⟨(bamlerErf_pos _).le, (bamlerErf_lt_one _).le⟩
  have h_apply := hprod 0 1 (Or.inl rfl) (Or.inr rfl) zero_lt_one 64000000 (by norm_num)
    u_s hu_meas hu_mem (fun _ => ⟨counterexampleConeFn, lipschitzWith_counterexampleConeFn, rfl⟩)
  let x₀₀ := counterexampleProdSliceOneElem false false
  let x₁₁ := counterexampleProdSliceOneElem true true
  have hint₀₀ := integral_prodNu_counterexample false
  have hint₁₁ := integral_prodNu_counterexample true
  simp only [Bool.false_eq_true, ↓reduceIte] at hint₀₀ hint₁₁
  rcases h_apply with ⟨c, hc⟩ | ⟨f_t, hf_t_lip, hf_t_eq⟩
  · have hc₀₀ : (∫ y : X.ProdSlice X 0, u_s y
        ∂(MetricFlow.prodNu X X rfl x₀₀.1 0 (Or.inl rfl) _ : Measure _)) = c := hc x₀₀
    have hc₁₁ : (∫ y : X.ProdSlice X 0, u_s y
        ∂(MetricFlow.prodNu X X rfl x₁₁.1 0 (Or.inl rfl) _ : Measure _)) = c := hc x₁₁
    rw [hint₀₀] at hc₀₀
    rw [hint₁₁] at hc₁₁
    have hdiff : (1 / 50 : ℝ) * (bamlerErf coneB - bamlerErf coneA) = 0 := by linarith
    have hab : coneA < coneB := by
      unfold coneA coneB
      have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hlt : bamlerErf coneA < bamlerErf coneB := strictMono_bamlerErf hab
    linarith
  · have hz₀₀ : bamlerErf (f_t x₀₀) =
        (1 - 49 / 100) ^ 2 * bamlerErf coneB +
        2 * (49 / 100) * (1 - 49 / 100) * bamlerErf coneC +
        (49 / 100) ^ 2 * bamlerErf coneA := by
      rw [← hf_t_eq x₀₀, hint₀₀]
    have hz₁₁ : bamlerErf (f_t x₁₁) =
        (1 - 51 / 100) ^ 2 * bamlerErf coneB +
        2 * (51 / 100) * (1 - 51 / 100) * bamlerErf coneC +
        (51 / 100) ^ 2 * bamlerErf coneA := by
      rw [← hf_t_eq x₁₁, hint₁₁]
    have h_viol := bamlerErf_cone_violation hz₀₀ hz₁₁
    have h_lip := lipschitzWith_iff_dist_le_mul.mp hf_t_lip x₀₀ x₁₁
    have h1T_pos : (0 : ℝ) < 1 - 0 + 64000000 := by norm_num
    rw [Real.coe_toNNReal _ (by positivity), rpow_neg_half_eq_inv_sqrt h1T_pos.le,
      Real.dist_eq, MetricFlow.prodSlice_dist_eq] at h_lip
    have hd1 : dist (MetricFlow.prodSliceEquiv X X 1 x₀₀).1
        (MetricFlow.prodSliceEquiv X X 1 x₁₁).1 = 401 / 25 :=
      twoPointSliceOne_dist 800 (401 / 25)
    have hd2 : dist (MetricFlow.prodSliceEquiv X X 1 x₀₀).2
        (MetricFlow.prodSliceEquiv X X 1 x₁₁).2 = 401 / 25 :=
      twoPointSliceOne_dist 800 (401 / 25)
    rw [hd1, hd2] at h_lip
    have hdiag : Real.sqrt ((401 / 25 : ℝ) ^ 2 + (401 / 25) ^ 2) =
        (401 / 25 : ℝ) * Real.sqrt 2 := by
      have : (401 / 25 : ℝ) ^ 2 + (401 / 25) ^ 2 = (401 / 25) ^ 2 * 2 := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hdiag] at h_lip
    have hsqrt_ge : (8000 : ℝ) ≤ Real.sqrt (1 - 0 + 64000000) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8000)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv_le : (Real.sqrt (1 - 0 + 64000000))⁻¹ ≤ (8000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hsqrt_ge
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h_ub : f_t x₀₀ - f_t x₁₁ ≤ (401 / 200000 : ℝ) * Real.sqrt 2 := by
      calc f_t x₀₀ - f_t x₁₁
          ≤ |f_t x₀₀ - f_t x₁₁| := le_abs_self _
        _ ≤ (Real.sqrt (1 - 0 + 64000000))⁻¹ * ((401 / 25) * Real.sqrt 2) := h_lip
        _ ≤ (8000 : ℝ)⁻¹ * ((401 / 25) * Real.sqrt 2) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = (401 / 200000 : ℝ) * Real.sqrt 2 := by ring
    linarith

/-- Formalized refutation of unconditional `ProdPhiLipschitz` over arbitrary time subsets
$I \subseteq \mathbb{R}$: it is not the case that for all metric flows
$\mathcal{X}^1, \mathcal{X}^2$ over the same subset $I \subseteq \mathbb{R}$, their Cartesian
product satisfies Property (6) (`ProdPhiLipschitz`). -/
theorem not_forall_prodPhiLipschitz :
    ¬ ∀ (X₁ X₂ : MetricFlow.{0}) (hI : X₁.I = X₂.I), X₁.ProdPhiLipschitz X₂ hI :=
  fun h => not_counterexampleFlow_prodPhiLipschitz (h counterexampleFlow counterexampleFlow rfl)

end DifferentialGeometry.RicciFlow
