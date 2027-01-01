/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitHessianCone
import RicciFlow.Bamler.Structure.ConeLimitRadialIdentities

/-! # The cone chart layer, closed over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830), last step. On a static split limit
with the radial identities `∇²q = 2(g - Σ dyₐ²)`, `|∇q|² = 4q`, `∇q ⊥ ∇yₐ` and
compact shells, write `N = {q = 1, y = 0}` and `Φ(x, s, v)` for the composite of the
time-`s` flow of `∇q / 2` and the translation by `v` along the `∇yₐ`. The cone map
`(n, r, v) ↦ Φ(n, log r, v)` is the chart layer `HessianConeChart`.

`hessianConeChart_of_children` proves `HessianConeChartStatement` over:

1. `UnitLinkManifoldStatement`: `N` is a compact nonempty `m`-manifold, smoothly and
   injectively mapped onto `{q = 1, y = 0}`, with the pulled back metric (regular value
   theorem for `F = (q, y)`, a submersion on `{q > 0}`, and the compact shells);
2. `RadialTranslationFlowStatement`: the flow `Φ` exists on `{q > 0}` for all times and
   translations, is smooth, an action of `ℝ × ℝᵏ`, scales `q` by `e^{2s}` and shifts `y`
   by `v` (completeness from compact shells; commutation since `∇yₐ` is parallel and
   `∇²q(∇yₐ, ·) = 0`);
3. `ConeFlowIsometryStatement`: in link charts the cone map pulls `g` back to
   `dr² + r² g_N + |dy|²` (`L_{∇q/2} g = 2(g - Σ dyₐ²)`, and the `∇yₐ` are parallel).

The diffeomorphism step is proved here: the cone map is injective on `r > 0` (read off
`r` and `y` from `q` and `y`, then invert the action), its image is `{q > 0}` (flow any
point back to the link), and it is smooth in link charts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The unit link `{q = 1, y = 0}` of a static split limit as a compact nonempty
`m`-manifold: a smooth injective map onto the link, with the pulled back metric. -/
structure UnitLinkManifold (m : ℕ) {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitStaticLimit k X y t) where
  /-- The link. -/
  Link : Type u
  [linkTopology : TopologicalSpace Link]
  [linkCharts : ChartedSpace (𝔼 m) Link]
  [linkSmooth : IsManifold (𝓡 m) ∞ Link]
  [linkT2 : T2Space Link]
  [linkCompact : CompactSpace Link]
  /-- The link is nonempty. -/
  link_nonempty : Nonempty Link
  /-- The map of the link into the limit. -/
  incl : Link → L.Limit
  /-- The map is smooth. -/
  incl_smooth : ContMDiff (𝓡 m) (𝓡 4) ∞ incl
  /-- The map is injective. -/
  incl_injective : Function.Injective incl
  /-- Its image is `{q = 1, y = 0}`. -/
  range_incl : range incl = {x | L.radialPotential x = 1 ∧ ∀ a, L.coordinate a x = 0}
  /-- The link metric. -/
  linkMetric : SmoothRiemannianMetric (𝓡 m) Link
  /-- The link metric is pulled back from the limit. -/
  linkMetric_inner : ∀ (n : Link) (v w : TangentSpace (𝓡 m) n),
    linkMetric.inner n v w = L.metric.inner (incl n) (mfderiv (𝓡 m) (𝓡 4) incl n v)
      (mfderiv (𝓡 m) (𝓡 4) incl n w)

attribute [instance] UnitLinkManifold.linkTopology UnitLinkManifold.linkCharts
  UnitLinkManifold.linkSmooth UnitLinkManifold.linkT2 UnitLinkManifold.linkCompact

/-- The joint flow `Φ(x, s, v)` on `{q > 0}` of `∇q / 2` (time `s`) and of the `∇yₐ`
(translation `v`): smooth, an action of `ℝ × ℝᵏ`, with `q ∘ Φ = e^{2s} q` and
`y ∘ Φ = y + v`, and with the prescribed partial derivatives. -/
structure RadialTranslationFlow {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (L : SplitStaticLimit k X y t) where
  /-- The flow. -/
  flow : L.Limit → ℝ → 𝔼 k → L.Limit
  /-- The flow starts at the identity. -/
  flow_zero : ∀ x, 0 < L.radialPotential x → flow x 0 0 = x
  /-- The flow is an action of `ℝ × ℝᵏ`. -/
  flow_add : ∀ x, 0 < L.radialPotential x → ∀ (s s' : ℝ) (v v' : 𝔼 k),
    flow (flow x s v) s' v' = flow x (s + s') (v + v')
  /-- The flow scales `q`. -/
  potential_flow : ∀ x, 0 < L.radialPotential x → ∀ (s : ℝ) (v : 𝔼 k),
    L.radialPotential (flow x s v) = Real.exp (2 * s) * L.radialPotential x
  /-- The flow shifts `y`. -/
  coordinate_flow : ∀ x, 0 < L.radialPotential x → ∀ (s : ℝ) (v : 𝔼 k) (a : Fin k),
    L.coordinate a (flow x s v) = L.coordinate a x + v a
  /-- The flow is smooth on `{q > 0} × ℝ × ℝᵏ`. -/
  flow_smooth : ContMDiffOn ((𝓡 4).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼 k))) (𝓡 4) ∞
    (fun p : L.Limit × ℝ × 𝔼 k => flow p.1 p.2.1 p.2.2) {p | 0 < L.radialPotential p.1}
  /-- The time derivative is `∇q / 2`. -/
  deriv_time : ∀ x, 0 < L.radialPotential x → ∀ (s : ℝ) (v : 𝔼 k),
    mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s' => flow x s' v) s (1 : ℝ) =
      (1 / 2 : ℝ) • gradFun L.metric L.radialPotential (flow x s v)
  /-- The translation derivative is `Σ bₐ ∇yₐ`. -/
  deriv_shift : ∀ x, 0 < L.radialPotential x → ∀ (s : ℝ) (v b : 𝔼 k),
    mfderiv 𝓘(ℝ, 𝔼 k) (𝓡 4) (fun v' => flow x s v') v b =
      ∑ a : Fin k, b a • gradFun L.metric (L.coordinate a) (flow x s v)

section ConeMap
variable {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}

/-- The cone map `(n, r, v) ↦ Φ(n, log r, v)`. -/
def UnitLinkManifold.coneMap (D : UnitLinkManifold.{u} m L) (F : RadialTranslationFlow L)
    (p : D.Link × ℝ × 𝔼 k) : L.Limit :=
  F.flow (D.incl p.1) (Real.log p.2.1) p.2.2

end ConeMap

/-- **Child 1 (link manifold).** For `m + k = 3`, the unit link `{q = 1, y = 0}` of a
static split limit with the radial identities and compact shells is a compact nonempty
`m`-manifold with the pulled back metric. -/
def UnitLinkManifoldStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  m + k = 3 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t), L.HasRadialIdentities →
    L.HasProperShells → Nonempty (UnitLinkManifold.{u} m L)

/-- **Child 2 (flow existence and completeness).** For `m + k = 3`, a static split limit
with the radial identities and compact shells carries the complete joint flow of
`∇q / 2` and the `∇yₐ` on `{q > 0}`. -/
def RadialTranslationFlowStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  m + k = 3 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t), L.HasRadialIdentities →
    L.HasProperShells → Nonempty (RadialTranslationFlow L)

/-- **Child 3 (isometry identity).** For `m + k = 3`, on a static split limit with the
radial identities, the cone map of a link manifold and a joint flow is isometric in link
charts for `dr² + r² g_N + |dy|²`. -/
def ConeFlowIsometryStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m : ℕ) : Prop :=
  m + k = 3 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t), L.HasRadialIdentities →
  ∀ (D : UnitLinkManifold.{u} m L) (F : RadialTranslationFlow L),
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) D.Link,
  ∀ z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (𝔼 k))),
  ∀ v w : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k),
    L.metric.inner (D.coneMap F (c.symm z.1, z.2.1, z.2.2))
        (mfderiv 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4)
          (fun z => D.coneMap F (c.symm z.1, z.2.1, z.2.2)) z v)
        (mfderiv 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4)
          (fun z => D.coneMap F (c.symm z.1, z.2.1, z.2.2)) z w) =
      v.2.1 * w.2.1 + z.2.1 ^ 2 * D.linkMetric.inner (c.symm z.1)
          (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)
          (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1) +
        inner ℝ v.2.2 w.2.2

section Assembly
variable {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}

/-- The link lies in `{q = 1}`. -/
theorem UnitLinkManifold.radialPotential_incl (D : UnitLinkManifold.{u} m L) (n : D.Link) :
    L.radialPotential (D.incl n) = 1 := by
  have h : D.incl n ∈ range D.incl := mem_range_self n
  rw [D.range_incl] at h
  exact h.1

/-- The link lies in `{q > 0}`. -/
theorem UnitLinkManifold.radialPotential_incl_pos (D : UnitLinkManifold.{u} m L)
    (n : D.Link) : 0 < L.radialPotential (D.incl n) := by
  rw [D.radialPotential_incl]
  exact one_pos

/-- The link lies in `{y = 0}`. -/
theorem UnitLinkManifold.coordinate_incl (D : UnitLinkManifold.{u} m L) (n : D.Link)
    (a : Fin k) : L.coordinate a (D.incl n) = 0 := by
  have h : D.incl n ∈ range D.incl := mem_range_self n
  rw [D.range_incl] at h
  exact h.2 a

/-- `q = r²` on the cone. -/
theorem UnitLinkManifold.radialPotential_coneMap (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) (p : D.Link × ℝ × 𝔼 k) (hp : 0 < p.2.1) :
    L.radialPotential (D.coneMap F p) = p.2.1 ^ 2 := by
  unfold UnitLinkManifold.coneMap
  rw [F.potential_flow _ (D.radialPotential_incl_pos p.1), D.radialPotential_incl, mul_one,
    show 2 * Real.log p.2.1 = Real.log (p.2.1 ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity)]

/-- `y = v` on the cone. -/
theorem UnitLinkManifold.coordinate_coneMap (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) (p : D.Link × ℝ × 𝔼 k) (a : Fin k) :
    L.coordinate a (D.coneMap F p) = p.2.2 a := by
  unfold UnitLinkManifold.coneMap
  rw [F.coordinate_flow _ (D.radialPotential_incl_pos p.1), D.coordinate_incl, zero_add]

/-- The cone map is injective off the vertex: `q` and `y` recover `r` and `v`, and the
action inverts the flow. -/
theorem UnitLinkManifold.coneMap_injOn (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) : InjOn (D.coneMap F) {p | 0 < p.2.1} := by
  rintro ⟨n, r, v⟩ hp ⟨n', r', v'⟩ hp' heq
  simp only [mem_ofPred_eq] at hp hp'
  have hr : r = r' := by
    have h := congrArg L.radialPotential heq
    rw [D.radialPotential_coneMap F _ hp, D.radialPotential_coneMap F _ hp'] at h
    exact (pow_left_inj₀ hp.le hp'.le two_ne_zero).mp h
  have hv : v = v' := by
    refine PiLp.ext fun a => ?_
    have h := congrArg (L.coordinate a) heq
    rw [D.coordinate_coneMap, D.coordinate_coneMap] at h
    exact h
  subst hr hv
  have hn : D.incl n = D.incl n' := by
    have h := congrArg (fun x => F.flow x (-Real.log r) (-v)) heq
    simp only [UnitLinkManifold.coneMap] at h
    rwa [F.flow_add _ (D.radialPotential_incl_pos n), F.flow_add _ (D.radialPotential_incl_pos n'),
      add_neg_cancel, add_neg_cancel, F.flow_zero _ (D.radialPotential_incl_pos n),
      F.flow_zero _ (D.radialPotential_incl_pos n')] at h
  rw [D.incl_injective hn]

/-- The image of the cone map is `{q > 0}`: flow a point back to the link. -/
theorem UnitLinkManifold.image_coneMap (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) :
    D.coneMap F '' {p | 0 < p.2.1} = {x | 0 < L.radialPotential x} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change 0 < L.radialPotential (D.coneMap F p)
    rw [D.radialPotential_coneMap F p hp]
    exact pow_pos hp 2
  · intro hx
    change 0 < L.radialPotential x at hx
    let s : ℝ := Real.log (L.radialPotential x) / 2
    let w : 𝔼 k := WithLp.toLp 2 (fun a => L.coordinate a x)
    have hmem : F.flow x (-s) (-w) ∈ range D.incl := by
      rw [D.range_incl]
      refine ⟨?_, fun a => ?_⟩
      · rw [F.potential_flow x hx,
          show 2 * -s = -Real.log (L.radialPotential x) by simp only [s]; ring,
          Real.exp_neg, Real.exp_log hx, inv_mul_cancel₀ hx.ne']
      · rw [F.coordinate_flow x hx]
        simp [w]
    obtain ⟨n, hn⟩ := hmem
    refine ⟨(n, Real.exp s, w), Real.exp_pos s, ?_⟩
    simp only [UnitLinkManifold.coneMap, Real.log_exp]
    rw [hn, F.flow_add x hx, neg_add_cancel, neg_add_cancel, F.flow_zero x hx]

/-- The cone map is continuous off the vertex. -/
theorem UnitLinkManifold.coneMap_continuousOn (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) : ContinuousOn (D.coneMap F) {p | 0 < p.2.1} := by
  have hG : ContinuousOn (fun p : D.Link × ℝ × 𝔼 k => (D.incl p.1, Real.log p.2.1, p.2.2))
      {p | 0 < p.2.1} :=
    (D.incl_smooth.continuous.comp continuous_fst).continuousOn.prodMk
      ((Real.continuousOn_log.comp continuous_snd.fst.continuousOn
        fun p (hp : 0 < p.2.1) => hp.ne').prodMk continuous_snd.snd.continuousOn)
  exact F.flow_smooth.continuousOn.comp hG fun p _ => D.radialPotential_incl_pos p.1

/-- The limit potential on the cone is `W + (r² + |v|²) / (4τ)`. -/
theorem UnitLinkManifold.coneMap_potential (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) (p : D.Link × ℝ × 𝔼 k) (hp : 0 < p.2.1) :
    L.potential (D.coneMap F p) = L.entropy + (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * L.age) := by
  have hq := D.radialPotential_coneMap F p hp
  have hy : ∑ a : Fin k, L.coordinate a (D.coneMap F p) ^ 2 = ‖p.2.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [D.coordinate_coneMap, Real.norm_eq_abs, sq_abs]
  unfold SplitStaticLimit.radialPotential at hq
  rw [hy] at hq
  have hage := L.age_pos
  rw [← sub_eq_iff_eq_add', eq_div_iff (by positivity)]
  linear_combination hq

/-- The cone map is smooth off the vertex in every link chart. -/
theorem UnitLinkManifold.coneMap_smooth (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L) (c : OpenPartialHomeomorph D.Link (𝔼 m))
    (hc : c ∈ atlas (𝔼 m) D.Link) :
    ContMDiffOn 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4) ∞
      (fun z => D.coneMap F (c.symm z.1, z.2.1, z.2.2)) (c.target ×ˢ (Ioi 0 ×ˢ univ)) := by
  have hcs : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have h1 : ContMDiffOn 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4) ∞
      (fun z : 𝔼 m × ℝ × 𝔼 k => D.incl (c.symm z.1)) (c.target ×ˢ (Ioi 0 ×ˢ univ)) :=
    D.incl_smooth.comp_contMDiffOn
      (hcs.comp contDiff_fst.contMDiff.contMDiffOn fun z hz => hz.1)
  have h2 : ContMDiffOn 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) 𝓘(ℝ, ℝ) ∞
      (fun z : 𝔼 m × ℝ × 𝔼 k => Real.log z.2.1) (c.target ×ˢ (Ioi 0 ×ˢ univ)) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact Real.contDiffOn_log.comp contDiff_snd.fst.contDiffOn
      fun z hz => (hz.2.1 : 0 < z.2.1).ne'
  have h3 : ContMDiffOn 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) 𝓘(ℝ, 𝔼 k) ∞
      (fun z : 𝔼 m × ℝ × 𝔼 k => z.2.2) (c.target ×ˢ (Ioi 0 ×ˢ univ)) :=
    contDiff_snd.snd.contMDiff.contMDiffOn
  exact F.flow_smooth.comp (h1.prodMk (h2.prodMk h3)) fun z _ => D.radialPotential_incl_pos _

/-- The cone chart layer of a link manifold and a joint flow, given the isometry
identity. -/
def UnitLinkManifold.toHessianConeChart (D : UnitLinkManifold.{u} m L)
    (F : RadialTranslationFlow L)
    (hiso : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) D.Link,
      ∀ z ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (𝔼 k))),
      ∀ v w : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k),
        L.metric.inner (D.coneMap F (c.symm z.1, z.2.1, z.2.2))
            (mfderiv 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4)
              (fun z => D.coneMap F (c.symm z.1, z.2.1, z.2.2)) z v)
            (mfderiv 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4)
              (fun z => D.coneMap F (c.symm z.1, z.2.1, z.2.2)) z w) =
          v.2.1 * w.2.1 + z.2.1 ^ 2 * D.linkMetric.inner (c.symm z.1)
              (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 v.1)
              (mfderiv (𝓡 m) (𝓡 m) c.symm z.1 w.1) +
            inner ℝ v.2.2 w.2.2) :
    HessianConeChart.{u} k m L where
  Link := D.Link
  linkMetric := D.linkMetric
  link_nonempty := D.link_nonempty
  cone := D.coneMap F
  cone_injOn := D.coneMap_injOn F
  cone_isOpen := by
    rw [D.image_coneMap F]
    exact isOpen_lt continuous_const L.radialPotential_contMDiff.continuous
  cone_continuousOn := D.coneMap_continuousOn F
  cone_potential := D.coneMap_potential F
  cone_coordinate p _ a := D.coordinate_coneMap F p a
  cone_smooth := D.coneMap_smooth F
  cone_isometry := hiso

end Assembly

/-- **The cone chart layer, closed over its three children.** -/
theorem hessianConeChart_of_children {k m : ℕ}
    (hlink : UnitLinkManifoldStatement.{u} E k m)
    (hflow : RadialTranslationFlowStatement.{u} E k m)
    (hiso : ConeFlowIsometryStatement.{u} E k m) :
    HessianConeChartStatement.{u} E k m := by
  intro _ hmk _ X _ y _ t _ L hR hS
  obtain ⟨D⟩ := hlink hmk X y t L hR hS
  obtain ⟨F⟩ := hflow hmk X y t L hR hS
  exact ⟨D.toHessianConeChart F (hiso hmk X y t L hR D F)⟩

end RicciFlow.Bamler.Structure
