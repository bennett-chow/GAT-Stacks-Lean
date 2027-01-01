/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitHessianCone
import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficients

/-! # Orientation of the cone link, closed over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830): the link of the cone over a
static split limit of oriented rows is orientable.

`coneLinkOrientation_of_children` proves the frozen child
`ConeLinkOrientationStatement` (from `ConeLimitHessianCone.lean`) over two
general children:

1. `ImmersedThickeningOrientationStatement`: if `g : Link × F → N` is smooth
   near `Link × {v₀}` in link charts, with injective differential along
   `Link × {v₀}`, `N` is oriented and `m + dim F = dim N`, then the
   `m`-manifold `Link` is orientable (orient `T Link` by completing with a
   fixed orientation of `F` and pulling back the orientation of `N`);
2. `SplitStaticChartImmersionStatement`: on a compact set of the limit, the
   charts into the rows eventually have injective differential (the pulled
   back metrics converge uniformly to the positive definite limit metric).
   This child is proved here as `splitStaticChartImmersion`, so
   `coneLinkOrientation_of_thickening` rests on child 1 alone.

The glue takes the compact set `S = cone (Link × {1} × {0})`, one index `i`
with `S` inside the `i`-th chart domain and the `i`-th chart immersive on `S`,
and applies child 1 to `g = chart i ∘ cone` and `v₀ = (1, 0)`. The cone map is
immersive along `Link × {1} × {0}` by the cone metric identity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Child 1 (orientation from an immersed thickening).** Let `Link` be an
`m`-manifold, `N` an oriented `n`-manifold and `F` a vector space with
`m + dim F = n`. If `g : Link × F → N` is smooth, in every link chart, on an
open set containing `c.target × {v₀}`, with injective differential at every
point of `c.target × {v₀}`, then `Link` is orientable. -/
def ImmersedThickeningOrientationStatement.{uL, uF, uG, uN} : Prop :=
  ∀ (m n : ℕ) (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (G : Type uG) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (Link : Type uL) [TopologicalSpace Link] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Link]
    [IsManifold (𝓡 m) ∞ Link]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace G N] [IsManifold 𝓘(ℝ, G) ∞ N],
    m + Module.finrank ℝ F = n → ManifoldOrientation 𝓘(ℝ, G) N n →
    ∀ (g : Link × F → N) (v₀ : F),
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
      ∃ V : Set (EuclideanSpace ℝ (Fin m) × F), IsOpen V ∧ c.target ×ˢ {v₀} ⊆ V ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G) ∞
          (fun z => g (c.symm z.1, z.2)) V ∧
        ∀ z ∈ c.target, Function.Injective
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
            (fun z => g (c.symm z.1, z.2)) (z, v₀))) →
    Nonempty (ManifoldOrientation (𝓡 m) Link m)

/-- **Child 2 (charts eventually immersive).** On a compact set of a static split
limit, the charts into the rows eventually have injective differential. -/
def SplitStaticChartImmersionStatement.{v, vE} (E : Type vE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{v} E) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (L : SplitStaticLimit k X y t) (S : Set L.Limit), IsCompact S →
    ∀ᶠ i in atTop, ∀ q ∈ S, Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i) q)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near every point of a static split limit the charts into the rows eventually
have injective differential: in a chart, the pulled back row metrics converge
uniformly to the limit metric, which is bounded below on unit vectors. -/
theorem SplitStaticLimit.eventually_injective_mfderiv_chart_nhds {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimit k X y t) (q : L.Limit) :
    ∃ U ∈ 𝓝 q, ∀ᶠ i in atTop, ∀ q' ∈ U,
      Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i) q') := by
  let c := chartAt (EuclideanSpace ℝ (Fin 4)) q
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit := chart_mem_atlas _ q
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hq : q ∈ c.source := mem_chart_source _ q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c q) (c.map_source hq)
  let K := Metric.closedBall (c q) (r / 2)
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hKt hK
  have hb := L.metric.contDiffOn_pullback_inner (r := 0) (s := ∞) zero_le
    (by rw [zero_add]; exact ENat.LEInfty.out) c.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc))
  let lam : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun p => limitMetricCoord L.metric c (0, p.1, p.2, p.2)
  have hlam : ContinuousOn lam (K ×ˢ Metric.sphere 0 1) := by
    have h1 := (hb.continuousOn.mono hKt).comp
      (continuousOn_fst (s := K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (fun p hp => (mem_prod.mp hp).1)
    exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  have hpos : ∀ p ∈ K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, 0 < lam p := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    have hv0 : v ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv
      exact zero_ne_one hv
    have hD : mfderiv (𝓡 4) (𝓡 4) c.symm z v ≠ 0 := fun h0 =>
      hv0 (hmd.symm.mfderiv_injective (hKt hz) (h0.trans (map_zero _).symm))
    exact L.metric.pos _ _ hD
  have hne : (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nonempty :=
    ⟨(c q, EuclideanSpace.single 0 1), Metric.mem_closedBall_self (by linarith),
      by simp⟩
  obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn hne hlam
  have hl₀ := hpos p₀ hp₀
  obtain ⟨k₀, hk₀⟩ := hconv 0 (lam p₀ / 2) (by linarith)
  have hKimg : IsCompact (c.symm '' K) := hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c q) (r / 2),
    inter_mem (c.open_source.mem_nhds hq)
      ((c.continuousAt hq).preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith))), ?_⟩
  filter_upwards [eventually_ge_atTop k₀, L.exhausts _ hKimg] with i hi hdomi
  rintro q' ⟨hq's, hq'b⟩
  have hzK : c q' ∈ K := Metric.ball_subset_closedBall hq'b
  have hzt : c q' ∈ c.target := c.map_source hq's
  have hsq : c.symm (c q') = q' := c.left_inv hq's
  have hdi : c.symm (c q') ∈ L.domain i := hdomi ⟨c q', hzK, rfl⟩
  have hcd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (L.chart i) (c.symm (c q')) :=
    ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds hdi)).mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp (c q') hcd (hmd.mdifferentiableAt_symm hzt)
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hw0
  let v : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) c q' w
  have hDv : mfderiv (𝓡 4) (𝓡 4) c.symm (c q') v = w := by
    have h := congrArg (fun A => A w) (hmd.symm_comp_deriv hq's)
    exact h
  have hv0 : v ≠ 0 := fun h0 => hw0 (by rw [← hDv, h0]; exact map_zero _)
  have hzero : mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q') v = 0 := by
    rw [hcomp, ContinuousLinearMap.comp_apply, hDv, hsq]
    exact hw
  let v' : EuclideanSpace ℝ (Fin 4) := ‖v‖⁻¹ • v
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hv'1 : ‖v'‖ = 1 := by
    simp only [v', norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnv
  have hzero' : mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q') v' = 0 := by
    have h := (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c q')).map_smul ‖v‖⁻¹
      (v : TangentSpace (𝓡 4) (c q'))
    rw [hzero, smul_zero] at h
    exact h
  have hmem : ((0 : ℝ), c q', v', v') ∈
      Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
    ⟨⟨by linarith, hη.le⟩, hzK, by simp [hv'1], by simp [hv'1]⟩
  have hest := hk₀ i hi 0 le_rfl _ hmem
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hest
  beta_reduce at hest
  have hrow : rowMetricCoord (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
      (L.chart i) c (0, c q', v', v') = 0 := by
    simp [rowMetricCoord, hzero']
  have hlv : lam p₀ ≤ lam (c q', v') := hmin ⟨hzK, by simp [hv'1]⟩
  rw [hrow, zero_sub, norm_neg, Real.norm_eq_abs] at hest
  have hlam' : lam (c q', v') = limitMetricCoord L.metric c (0, c q', v', v') := rfl
  have habs := le_abs_self (limitMetricCoord L.metric c (0, c q', v', v'))
  linarith

/-- **Child 2, proved.** On a compact set of a static split limit, the charts into
the rows eventually have injective differential. -/
theorem splitStaticChartImmersion {k : ℕ} : SplitStaticChartImmersionStatement.{u, uE} E k := by
  intro X y t L S hS
  refine hS.induction_on (p := fun s => ∀ᶠ i in atTop, ∀ q ∈ s,
    Function.Injective (mfderiv (𝓡 4) 𝓘(ℝ, E) (L.chart i) q)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i q hq => absurd hq (notMem_empty q)
  · intro s s' hss' h
    exact h.mono fun i hi q hq => hi q (hss' hq)
  · intro s s' h h'
    filter_upwards [h, h'] with i hi hi' q hq
    exact hq.elim (hi q) (hi' q)
  · intro q _
    obtain ⟨U, hU, hev⟩ := L.eventually_injective_mfderiv_chart_nhds q
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hev⟩

/-- **Child 4 of `ConeLimitHessianCone`, over two children.** Orientations of
the rows orient the link of a cone chart layer. -/
theorem coneLinkOrientation_of_children {k m : ℕ}
    (hB : ImmersedThickeningOrientationStatement.{u, 0, uE, u})
    (hC : SplitStaticChartImmersionStatement.{u, uE} E k) :
    ConeLinkOrientationStatement.{u} E k m := by
  intro hmk X y t L P hor
  have hcont : Continuous fun x : P.Link => P.cone (x, 1, 0) :=
    P.cone_continuousOn.comp_continuous (by fun_prop) fun x => by simp
  have hS : IsCompact (range fun x : P.Link => P.cone (x, 1, 0)) := isCompact_range hcont
  obtain ⟨i, hdom, hinj⟩ := ((L.exhausts _ hS).and (hC X y t L _ hS)).exists
  have hdim : m + Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin k)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  refine hB m 4 (ℝ × EuclideanSpace ℝ (Fin k)) E P.Link (X (L.subsequence i)).data.M hdim
    (hor _) (fun p => L.chart i (P.cone p)) (1, 0) fun c hc => ?_
  let φ : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k) → L.Limit :=
    fun z => P.cone (c.symm z.1, z.2.1, z.2.2)
  have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k))
      (𝓡 4) ∞ φ (c.target ×ˢ (Ioi 0 ×ˢ univ)) := P.cone_smooth c hc
  have hO : IsOpen (c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k))))) :=
    c.open_target.prod (isOpen_Ioi.prod isOpen_univ)
  have hmem : ∀ z ∈ c.target, ((z, (1, 0)) : EuclideanSpace ℝ (Fin m) × ℝ ×
      EuclideanSpace ℝ (Fin k)) ∈ c.target ×ˢ (Ioi (0 : ℝ) ×ˢ univ) := fun z hz =>
    ⟨hz, show (0 : ℝ) < 1 from one_pos, trivial⟩
  have hdomz : ∀ z, φ (z, (1, 0)) ∈ L.domain i := fun z => hdom ⟨c.symm z, rfl⟩
  refine ⟨(c.target ×ˢ (Ioi 0 ×ˢ univ)) ∩ φ ⁻¹' L.domain i,
    hφs.continuousOn.isOpen_inter_preimage hO (L.domain_open i), ?_, ?_, ?_⟩
  · rintro ⟨z, v⟩ ⟨hz, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨hmem z hz, hdomz z⟩
  · exact (L.chart_smooth i).comp (hφs.mono inter_subset_left) fun z hz => hz.2
  · intro z hz
    have hφd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k))
        (𝓡 4) φ (z, (1, 0)) :=
      (hφs.contMDiffAt (hO.mem_nhds (hmem z hz))).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) (L.chart i) (φ (z, (1, 0))) :=
      ((L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds (hdomz z))).mdifferentiableAt
        (by simp)
    have hsymm : Function.Injective (mfderiv (𝓡 m) (𝓡 m) c.symm z) := by
      have he1 := IsManifold.maximalAtlas_subset_of_le (ENat.LEInfty.out : (1 : ℕ∞ω) ≤ ∞)
        (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) hc)
      have hmd : c.MDifferentiable (𝓡 m) (𝓡 m) :=
        ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt,
          fun w hw => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hw).mdifferentiableWithinAt⟩
      exact hmd.symm.mfderiv_injective hz
    have hφinj : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4) φ
          (z, (1, 0))) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hiso := P.cone_isometry c hc (z, (1, 0)) (hmem z hz) v v
      change L.metric.inner _
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4) φ
            (z, (1, 0)) v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 4) φ
            (z, (1, 0)) v) = _ at hiso
      rw [hv] at hiso
      simp only [map_zero, one_pow, one_mul] at hiso
      have h1 := metric_inner_self_nonneg P.linkMetric (c.symm z)
        (mfderiv (𝓡 m) (𝓡 m) c.symm z v.1)
      have h2 : 0 ≤ inner ℝ v.2.2 v.2.2 := real_inner_self_nonneg
      have ha : v.2.1 = 0 := by nlinarith [mul_self_nonneg v.2.1]
      have hb : inner ℝ v.2.2 v.2.2 = 0 := by nlinarith [mul_self_nonneg v.2.1]
      have hc' : P.linkMetric.inner (c.symm z) (mfderiv (𝓡 m) (𝓡 m) c.symm z v.1)
          (mfderiv (𝓡 m) (𝓡 m) c.symm z v.1) = 0 := by nlinarith [mul_self_nonneg v.2.1]
      have hD : mfderiv (𝓡 m) (𝓡 m) c.symm z v.1 = 0 := by
        by_contra hne
        exact (P.linkMetric.pos _ _ hne).ne' hc'
      have hv1 : v.1 = 0 := hsymm (hD.trans (map_zero _).symm)
      exact Prod.ext hv1 (Prod.ext ha (inner_self_eq_zero.mp hb))
    change Function.Injective (mfderiv _ _ (L.chart i ∘ φ) (z, (1, 0)))
    rw [mfderiv_comp (z, (1, 0)) hcd hφd]
    exact (hinj _ ⟨c.symm z, rfl⟩).comp hφinj

/-- **Child 4 of `ConeLimitHessianCone`, over child 1 only.** Child 2 is
`splitStaticChartImmersion`. -/
theorem coneLinkOrientation_of_thickening {k m : ℕ}
    (hB : ImmersedThickeningOrientationStatement.{u, 0, uE, u}) :
    ConeLinkOrientationStatement.{u} E k m :=
  coneLinkOrientation_of_children hB splitStaticChartImmersion

end RicciFlow.Bamler.Structure
