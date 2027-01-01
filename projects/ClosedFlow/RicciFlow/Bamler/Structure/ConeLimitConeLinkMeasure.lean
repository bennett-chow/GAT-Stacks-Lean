/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitHessianCone
import RicciFlow.Bamler.Structure.Prop17ConeVolume
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Vertical
import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Mixed
import DifferentialGeometry.Geometry.Collapse.Inhabitants.EuclideanProductCoordinates
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

/-! # The Einstein link and the cone measure of a cone chart layer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`. A cone chart layer `P` over a static split limit `L`
identifies `(0, ∞) × ℝ^k × N` with the warped product `dr² + |dy|² + r² g_N`, and the cone
map is an injective local isometry of this warped product onto an open subset of `L`.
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

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

section WarpedRicci

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

/-- Base block of the curvature of a warped product over a point where the warping
function has vanishing Hessian. -/
theorem warpedProduct_riemannOp_base_fst (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hpos : ∀ x, 0 < f x) (p : M × N)
    (hhess : ∀ u z : TangentSpace I p.1, hessFun g f p.1 u z = 0)
    (v w : TangentSpace J p.2) (z : TangentSpace I p.1) :
    (riemannOp (LeviCivita (g.warpedProduct h f hf hpos)) p
      ((z, 0) : TangentSpace (I.prod J) p) (0, v) (0, w)).1 = 0 := by
  set Y := riemannOp (LeviCivita (g.warpedProduct h f hf hpos)) p
      ((z, 0) : TangentSpace (I.prod J) p) (0, v) (0, w) with hY
  have hz' : ∀ z' : TangentSpace I p.1, g.inner p.1 z' Y.1 = 0 := by
    intro z'
    have h1 := metricRm04StandardAt_eq_inner_riemannOp (g.warpedProduct h f hf hpos) p
      ((z, 0) : TangentSpace (I.prod J) p) (0, v) (0, w) (z', 0)
    have h2 := metricRm04StandardAt_warpedProduct_mixed g h f hf hpos p z z' v w
    have h3 := hessFun_eq_cov_grad g hf p.1 z z'
    rw [hhess] at h3
    have h4 := SmoothRiemannianMetric.warpedProduct_inner g h f hf hpos p
      ((z', 0) : TangentSpace (I.prod J) p) Y
    have h0 : h.inner p.2 (0 : TangentSpace J p.2) Y.2 = 0 := by
      rw [(h.inner p.2).map_zero]
      rfl
    change _ = g.inner p.1 z' Y.1 + f p.1 ^ 2 * h.inner p.2 0 Y.2 at h4
    rw [h0, mul_zero, add_zero] at h4
    rw [← h4, ← h1, h2, g.symm p.1 z']
    change -(f p.1 * h.inner p.2 v w) * g.inner p.1
      ((LeviCivita g).toFun (fun b => gradFun g f b) p.1 z) z' = 0
    rw [← h3, mul_zero]
  by_contra hne
  have hp := g.pos p.1 Y.1 hne
  rw [hz' Y.1] at hp
  exact lt_irrefl _ hp

/-- Fiber block of the curvature of a warped product at a point where `|∇f| = 1`. -/
theorem warpedProduct_riemannOp_vertical_snd (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hpos : ∀ x, 0 < f x) (p : M × N)
    (hgrad : g.inner p.1 (gradFun g f p.1) (gradFun g f p.1) = 1)
    (u v w : TangentSpace J p.2) :
    (riemannOp (LeviCivita (g.warpedProduct h f hf hpos)) p
      ((0, u) : TangentSpace (I.prod J) p) (0, v) (0, w)).2 =
      riemannOp (LeviCivita h) p.2 u v w - h.inner p.2 v w • u + h.inner p.2 u w • v := by
  set Y := riemannOp (LeviCivita (g.warpedProduct h f hf hpos)) p
      ((0, u) : TangentSpace (I.prod J) p) (0, v) (0, w) with hY
  set Y2 : TangentSpace J p.2 := Y.2 with hY2
  set R : TangentSpace J p.2 :=
    riemannOp (LeviCivita h) p.2 u v w - h.inner p.2 v w • u + h.inner p.2 u w • v with hR
  change Y2 = R
  have ht : ∀ t : TangentSpace J p.2, h.inner p.2 t Y2 = h.inner p.2 t R := by
    intro t
    have h1 := metricRm04StandardAt_eq_inner_riemannOp (g.warpedProduct h f hf hpos) p
      ((0, u) : TangentSpace (I.prod J) p) (0, v) (0, w) (0, t)
    have h2 := metricRm04StandardAt_warpedProduct_vertical g h f hf hpos p u v w t 0
    have h4 := SmoothRiemannianMetric.warpedProduct_inner g h f hf hpos p
      ((0, t) : TangentSpace (I.prod J) p) Y
    have h5 := metricRm04StandardAt_eq_inner_riemannOp h p.2 u v w t
    have h0 : g.inner p.1 (0 : TangentSpace I p.1) Y.1 = 0 := by
      rw [(g.inner p.1).map_zero]
      rfl
    change _ = g.inner p.1 0 Y.1 + f p.1 ^ 2 * h.inner p.2 t Y2 at h4
    rw [h0, zero_add] at h4
    rw [hgrad, h5] at h2
    have hf2 : f p.1 ^ 2 ≠ 0 := pow_ne_zero 2 (hpos p.1).ne'
    have hlin : h.inner p.2 t R = h.inner p.2 t (riemannOp (LeviCivita h) p.2 u v w) -
        h.inner p.2 v w * h.inner p.2 t u + h.inner p.2 u w * h.inner p.2 t v := by
      rw [hR]
      simp only [map_add, map_sub, map_smul, smul_eq_mul]
    have key : f p.1 ^ 2 * h.inner p.2 t Y2 = f p.1 ^ 2 * h.inner p.2 t R := by
      calc f p.1 ^ 2 * h.inner p.2 t Y2
          = (g.warpedProduct h f hf hpos).inner p ((0, t) : TangentSpace (I.prod J) p) Y :=
            h4.symm
        _ = metricRm04StandardAt (g.warpedProduct h f hf hpos) p
            ((0, u) : TangentSpace (I.prod J) p) (0, v) (0, w) (0, t) := h1.symm
        _ = _ := h2
        _ = f p.1 ^ 2 * h.inner p.2 t R := by rw [hlin]; ring
    exact mul_left_cancel₀ hf2 key
  have hD : h.inner p.2 (Y2 - R) (Y2 - R) = 0 := by
    rw [map_sub, ht (Y2 - R), sub_self]
  by_contra hne
  have hp := h.pos p.2 (Y2 - R) (sub_ne_zero.mpr hne)
  rw [hD] at hp
  exact lt_irrefl _ hp

/-- **Vertical Ricci curvature of a warped product** `g + f² h` at a point where the
warping function has vanishing Hessian and unit gradient:
`Ric((0, v), (0, w)) = Ric_h(v, w) - (dim F - 1) h(v, w)`. -/
theorem ricciTensor_warpedProduct_vertical (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hpos : ∀ x, 0 < f x) (p : M × N)
    (hhess : ∀ u z : TangentSpace I p.1, hessFun g f p.1 u z = 0)
    (hgrad : g.inner p.1 (gradFun g f p.1) (gradFun g f p.1) = 1)
    (v w : TangentSpace J p.2) :
    ricciTensor (g.warpedProduct h f hf hpos) p ((0, v) : TangentSpace (I.prod J) p) (0, w) =
      ricciTensor h p.2 v w - ((Module.finrank ℝ F : ℝ) - 1) * h.inner p.2 v w := by
  refine (ricciTensor_apply (g.warpedProduct h f hf hpos) p
    ((0, v) : TangentSpace (I.prod J) p) (0, w)).trans ?_
  rw [ricciTensor_apply]
  set A : E × F →ₗ[ℝ] E × F := ricciEndo (g.warpedProduct h f hf hpos) p
    ((0, v) : TangentSpace (I.prod J) p) (0, w) with hA
  have hid : (LinearMap.id : E × F →ₗ[ℝ] E × F) =
      LinearMap.inl ℝ E F ∘ₗ LinearMap.fst ℝ E F + LinearMap.inr ℝ E F ∘ₗ LinearMap.snd ℝ E F := by
    ext x <;> simp
  have hsplit : LinearMap.trace ℝ (E × F) A =
      LinearMap.trace ℝ E (LinearMap.fst ℝ E F ∘ₗ A ∘ₗ LinearMap.inl ℝ E F) +
        LinearMap.trace ℝ F (LinearMap.snd ℝ E F ∘ₗ A ∘ₗ LinearMap.inr ℝ E F) := by
    conv_lhs => rw [← LinearMap.comp_id A, hid, LinearMap.comp_add, map_add,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      LinearMap.trace_comp_comm' (LinearMap.snd ℝ E F)]
  have hbase : LinearMap.fst ℝ E F ∘ₗ A ∘ₗ LinearMap.inl ℝ E F = 0 := by
    ext z
    exact warpedProduct_riemannOp_base_fst g h f hf hpos p hhess v w z
  set ℓ : F →ₗ[ℝ] ℝ := (((h.inner p.2).flip w : TangentSpace J p.2 →L[ℝ] ℝ) :
    TangentSpace J p.2 →ₗ[ℝ] ℝ) with hℓ
  set B : F →ₗ[ℝ] F := ricciEndo h p.2 v w with hB
  set v' : F := v with hv'
  have hvert : LinearMap.snd ℝ E F ∘ₗ A ∘ₗ LinearMap.inr ℝ E F =
      B - h.inner p.2 v w • (LinearMap.id : F →ₗ[ℝ] F) + ℓ.smulRight v' := by
    ext u
    have hu := warpedProduct_riemannOp_vertical_snd g h f hf hpos p hgrad u v w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      LinearMap.inr_apply, LinearMap.snd_apply]
    exact hu
  change LinearMap.trace ℝ (E × F) A =
    LinearMap.trace ℝ F B - ((Module.finrank ℝ F : ℝ) - 1) * h.inner p.2 v w
  rw [hsplit, hbase, hvert, map_zero, zero_add, map_add, map_sub, map_smul,
    LinearMap.trace_id, LinearMap.trace_smulRight, hℓ]
  change _ - h.inner p.2 v w * _ + h.inner p.2 v w = _
  ring

end WarpedRicci

section Base

/-- The open half space `{r > 0}` of `ℝ × ℝ^k`. -/
def coneHalfSpace (k : ℕ) : TopologicalSpace.Opens (ℝ × 𝔼 k) :=
  ⟨{p | 0 < p.1}, isOpen_lt continuous_const continuous_fst⟩

/-- The model of the cone base `ℝ × ℝ^k`. -/
abbrev coneBaseModel (k : ℕ) :=
  (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, 𝔼 k))

/-- The flat metric `dr² + |dy|²` on the half space. -/
def coneBaseMetric (k : ℕ) : SmoothRiemannianMetric (coneBaseModel k) (coneHalfSpace k) :=
  ((euclideanMetric (E := ℝ)).prod
    (euclideanMetric (E := 𝔼 k))).restrictOpen (coneHalfSpace k)

/-- The radius on the half space. -/
def coneRadius (k : ℕ) (q : coneHalfSpace k) : ℝ := (q : ℝ × 𝔼 k).1

theorem coneRadius_pos (k : ℕ) (q : coneHalfSpace k) : 0 < coneRadius k q := q.2

theorem coneRadius_smooth (k : ℕ) : ContMDiff (coneBaseModel k) 𝓘(ℝ, ℝ) ∞ (coneRadius k) :=
  contMDiff_fst.comp contMDiff_subtype_val

theorem coneBaseMetric_inner (k : ℕ) (q : coneHalfSpace k)
    (v w : TangentSpace (coneBaseModel k) q) :
    (coneBaseMetric k).inner q v w = v.1 * w.1 + inner ℝ v.2 w.2 := by
  have h := SmoothRiemannianMetric.prod_inner (euclideanMetric (E := ℝ))
    (euclideanMetric (E := 𝔼 k)) (q : ℝ × 𝔼 k) v w
  refine h.trans ?_
  change inner ℝ v.1 w.1 + inner ℝ v.2 w.2 = _
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem hasMFDerivAt_coneRadius (k : ℕ) (q : coneHalfSpace k) :
    HasMFDerivAt (coneBaseModel k) 𝓘(ℝ, ℝ) (coneRadius k) q
      (ContinuousLinearMap.fst ℝ ℝ (𝔼 k)) :=
  (hasMFDerivAt_fst (q : ℝ × 𝔼 k)).comp q
    (hasMFDerivAt_subtype_val (I := coneBaseModel k) (coneHalfSpace k) q)

instance coneHalfSpace_sigmaCompact (k : ℕ) : SigmaCompactSpace (coneHalfSpace k) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (coneBaseModel k)
      (coneHalfSpace k).isOpen)

/-- The radius has unit gradient. -/
theorem coneRadius_gradFun (k : ℕ) (q : coneHalfSpace k) :
    (coneBaseMetric k).inner q (gradFun (coneBaseMetric k) (coneRadius k) q)
      (gradFun (coneBaseMetric k) (coneRadius k) q) = 1 := by
  let e : TangentSpace (coneBaseModel k) q := ((1 : ℝ), (0 : 𝔼 k))
  have hg : e = gradFun (coneBaseMetric k) (coneRadius k) q := by
    apply gradFun_unique
    intro v
    rw [(hasMFDerivAt_coneRadius k q).mfderiv, coneBaseMetric_inner k q e v]
    change 1 * v.1 + inner ℝ (0 : 𝔼 k) v.2 = v.1
    simp
  rw [← hg, coneBaseMetric_inner k q e e]
  change 1 * 1 + inner ℝ (0 : 𝔼 k) 0 = 1
  simp

/-- The radius has vanishing Hessian. -/
theorem coneRadius_hessFun (k : ℕ) (q : coneHalfSpace k)
    (u z : TangentSpace (coneBaseModel k) q) :
    hessFun (coneBaseMetric k) (coneRadius k) q u z = 0 := by
  have h1 := hessFun_restrictOpen_of_contMDiff ((euclideanMetric (E := ℝ)).prod
      (euclideanMetric (E := 𝔼 k))) (coneHalfSpace k) (fun p : ℝ × 𝔼 k => p.1)
      contMDiff_fst q u z
  have h2 := Geometry.Collapse.hessFun_euclideanProduct_coordinate (E := ℝ)
    (euclideanMetric (E := 𝔼 k))
    (ContinuousLinearMap.id ℝ ℝ) (q : ℝ × 𝔼 k)
  change hessFun (((euclideanMetric (E := ℝ)).prod
      (euclideanMetric (E := 𝔼 k))).restrictOpen (coneHalfSpace k))
      (fun y : coneHalfSpace k => (fun p : ℝ × 𝔼 k => p.1) (y : ℝ × 𝔼 k)) q u z = 0
  rw [h1]
  change hessFun ((euclideanMetric (E := ℝ)).prod (euclideanMetric (E := 𝔼 k)))
    (fun p : ℝ × 𝔼 k => ContinuousLinearMap.id ℝ ℝ p.1) (q : ℝ × 𝔼 k) _ _ = 0
  rw [h2]
  rfl

end Base

section Cone

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}

/-- The model of the cone `(0, ∞) × ℝ^k × N`. -/
abbrev coneModel (k m : ℕ) := (coneBaseModel k).prod (𝓡 m)

/-- The cone metric `dr² + |dy|² + r² g_N` on `(0, ∞) × ℝ^k × N`. -/
def HessianConeChart.coneMetric (P : HessianConeChart.{u} k m L) :
    SmoothRiemannianMetric (coneModel k m) (coneHalfSpace k × P.Link) :=
  (coneBaseMetric k).warpedProduct P.linkMetric (coneRadius k) (coneRadius_smooth k)
    (coneRadius_pos k)

/-- The cone map on `(0, ∞) × ℝ^k × N`. -/
def HessianConeChart.coneMap (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) : L.Limit :=
  P.cone (q.2, (q.1 : ℝ × 𝔼 k))

/-- The cone map read in a link chart. -/
def HessianConeChart.chartCone (P : HessianConeChart.{u} k m L)
    (c : OpenPartialHomeomorph P.Link (𝔼 m))
    (z : 𝔼 m × ℝ × 𝔼 k) : L.Limit :=
  P.cone (c.symm z.1, z.2.1, z.2.2)

/-- The link-chart coordinates of the cone. -/
def coneCoord {N : Type*} (k : ℕ) (c : N → 𝔼 m)
    (q : coneHalfSpace k × N) : 𝔼 m × ℝ × 𝔼 k :=
  (c q.2, (q.1 : ℝ × 𝔼 k))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inner_congr_point {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {x x' : M} (h : x = x') (a b : F) :
    g.inner x a b = g.inner x' a b := by
  subst h
  rfl

/-- The derivative of the link-chart coordinates of the cone. -/
def coneCoordDeriv (k m : ℕ) (d : 𝔼 m →L[ℝ] 𝔼 m) :
    (ℝ × 𝔼 k) × 𝔼 m →L[ℝ]
      𝔼 m × ℝ × 𝔼 k :=
  (d.comp (ContinuousLinearMap.snd ℝ (ℝ × 𝔼 k) (𝔼 m))).prod
    (((ContinuousLinearMap.fst ℝ ℝ (𝔼 k)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))).prod
      ((ContinuousLinearMap.snd ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem coneCoordDeriv_apply (d : 𝔼 m →L[ℝ] 𝔼 m)
    (V : (ℝ × 𝔼 k) × 𝔼 m) :
    coneCoordDeriv k m d V = (d V.2, V.1) := rfl

theorem HessianConeChart.hasMFDerivAt_coneCoord (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) :
    HasMFDerivAt (coneModel k m) 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k)
      (coneCoord k (chartAt (𝔼 m) q.2)) q
      (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) q.2) q.2)) := by
  have h1 : HasMFDerivAt (coneModel k m) (𝓡 m)
      (fun q' : coneHalfSpace k × P.Link => chartAt (𝔼 m) q.2 q'.2) q
      ((mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) q.2) q.2).comp
        (ContinuousLinearMap.snd ℝ (ℝ × 𝔼 k) (𝔼 m))) :=
    (mdifferentiableAt_atlas (chart_mem_atlas _ q.2)
      (mem_chart_source _ q.2)).hasMFDerivAt.comp q (hasMFDerivAt_snd q)
  have h2 : HasMFDerivAt (coneModel k m) 𝓘(ℝ, ℝ)
      (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).1) q
      ((ContinuousLinearMap.fst ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))) :=
    (hasMFDerivAt_coneRadius k q.1).comp q (hasMFDerivAt_fst q)
  have h3 : HasMFDerivAt (coneModel k m) 𝓘(ℝ, 𝔼 k)
      (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).2) q
      ((ContinuousLinearMap.snd ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))) :=
    ((hasMFDerivAt_snd (q.1 : ℝ × 𝔼 k)).comp q.1
      (hasMFDerivAt_subtype_val (I := coneBaseModel k) (coneHalfSpace k) q.1)).comp q
      (hasMFDerivAt_fst q)
  have h23 : HasMFDerivAt (coneModel k m) 𝓘(ℝ, ℝ × 𝔼 k)
      (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k)) q
      (((ContinuousLinearMap.fst ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (𝔼 k)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m)))) :=
    ⟨h2.1.prodMk h3.1, h2.2.prodMk h3.2⟩
  exact ⟨h1.1.prodMk h23.1, h1.2.prodMk h23.2⟩

theorem HessianConeChart.coneMap_eventuallyEq (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) :
    P.coneMap =ᶠ[𝓝 q]
      P.chartCone (chartAt (𝔼 m) q.2) ∘ coneCoord k (chartAt (𝔼 m) q.2) := by
  have hn : {q' : coneHalfSpace k × P.Link | q'.2 ∈ (chartAt (𝔼 m) q.2).source} ∈ 𝓝 q :=
    continuous_snd.continuousAt.preimage_mem_nhds
      ((chartAt (𝔼 m) q.2).open_source.mem_nhds (mem_chart_source _ q.2))
  filter_upwards [hn] with q' hq'
  simp only [Function.comp_apply, HessianConeChart.chartCone, coneCoord,
    HessianConeChart.coneMap]
  rw [(chartAt (𝔼 m) q.2).left_inv hq']

theorem HessianConeChart.coneCoord_mem (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) :
    coneCoord k (chartAt (𝔼 m) q.2) q ∈
      (chartAt (𝔼 m) q.2).target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (𝔼 k))) :=
  ⟨(chartAt (𝔼 m) q.2).map_source (mem_chart_source _ q.2), q.1.2, trivial⟩

theorem HessianConeChart.chartCone_contMDiffAt (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) :
    ContMDiffAt 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4) ∞ (P.chartCone (chartAt (𝔼 m) q.2))
      (coneCoord k (chartAt (𝔼 m) q.2) q) := by
  have hopen : IsOpen ((chartAt (𝔼 m) q.2).target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (𝔼 k)))) :=
    (chartAt (𝔼 m) q.2).open_target.prod (isOpen_Ioi.prod isOpen_univ)
  exact (P.cone_smooth _ (chart_mem_atlas _ q.2)).contMDiffAt
    (hopen.mem_nhds (P.coneCoord_mem q))

theorem HessianConeChart.hasMFDerivAt_coneMap (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) :
    HasMFDerivAt (coneModel k m) (𝓡 4) P.coneMap q
      ((mfderiv 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 4) (P.chartCone (chartAt (𝔼 m) q.2))
        (coneCoord k (chartAt (𝔼 m) q.2) q)).comp
        (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) q.2) q.2))) := by
  have hΦ := ((P.chartCone_contMDiffAt q).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hΦ.comp q (P.hasMFDerivAt_coneCoord q)).congr_of_eventuallyEq_abuse
    (P.coneMap_eventuallyEq q)

theorem HessianConeChart.contMDiff_coneMap (P : HessianConeChart.{u} k m L) :
    ContMDiff (coneModel k m) (𝓡 4) ∞ P.coneMap := by
  intro q
  have hκ : ContMDiffAt (coneModel k m) 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) ∞
      (coneCoord k (chartAt (𝔼 m) q.2)) q := by
    have h1 : ContMDiffAt (coneModel k m) (𝓡 m) ∞
        (fun q' : coneHalfSpace k × P.Link => chartAt (𝔼 m) q.2 q'.2) q :=
      (contMDiffOn_chart.contMDiffAt ((chartAt (𝔼 m) q.2).open_source.mem_nhds
        (mem_chart_source _ q.2))).comp q contMDiffAt_snd
    have h2 : ContMDiffAt (coneModel k m) 𝓘(ℝ, ℝ) ∞
        (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).1) q :=
      ((coneRadius_smooth k) q.1).comp q contMDiffAt_fst
    have h3 : ContMDiffAt (coneModel k m) 𝓘(ℝ, 𝔼 k) ∞
        (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).2) q :=
      (contMDiff_snd.comp contMDiff_subtype_val).contMDiffAt.comp q contMDiffAt_fst
    exact h1.prodMk_space (h2.prodMk_space h3)
  exact ((P.chartCone_contMDiffAt q).comp q hκ).congr_of_eventuallyEq
    (P.coneMap_eventuallyEq q)

/-- The inverse chart undoes the chart on tangent vectors. -/
theorem mfderiv_chart_symm_chart {N : Type*} [TopologicalSpace N] [ChartedSpace (𝔼 m) N]
    [IsManifold (𝓡 m) ∞ N] (x : N) (ξ : 𝔼 m) :
    mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) x).symm (chartAt (𝔼 m) x x)
      (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) x) x ξ) = ξ := by
  have hc := (mdifferentiableAt_atlas (I := 𝓡 m) (chart_mem_atlas (𝔼 m) x)
    (mem_chart_source _ x)).hasMFDerivAt
  have hs := (mdifferentiableAt_atlas_symm (I := 𝓡 m) (chart_mem_atlas (𝔼 m) x)
    ((chartAt (𝔼 m) x).map_source (mem_chart_source _ x))).hasMFDerivAt
  have hcomp := hs.comp x hc
  have heq : (chartAt (𝔼 m) x).symm ∘ chartAt (𝔼 m) x =ᶠ[𝓝 x] id := by
    filter_upwards [(chartAt (𝔼 m) x).open_source.mem_nhds (mem_chart_source _ x)] with z hz
    exact (chartAt (𝔼 m) x).left_inv hz
  have hid := (hasMFDerivAt_id (I := 𝓡 m) (M := N) x).congr_of_eventuallyEq_abuse heq
  have huniq := hasMFDerivAt_unique (I := 𝓡 m) (I' := 𝓡 m) hcomp hid
  exact congrArg (fun T : 𝔼 m →L[ℝ] 𝔼 m => T ξ) huniq

theorem link_inner_chart {N : Type*} [TopologicalSpace N] [ChartedSpace (𝔼 m) N]
    [IsManifold (𝓡 m) ∞ N] (h : SmoothRiemannianMetric (𝓡 m) N) (x : N) (ξ ζ : 𝔼 m) :
    h.inner ((chartAt (𝔼 m) x).symm (chartAt (𝔼 m) x x))
      (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) x).symm (chartAt (𝔼 m) x x)
        (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) x) x ξ))
      (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) x).symm (chartAt (𝔼 m) x x)
        (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) x) x ζ)) = h.inner x ξ ζ := by
  rw [mfderiv_chart_symm_chart, mfderiv_chart_symm_chart]
  exact inner_congr_point h ((chartAt (𝔼 m) x).left_inv (mem_chart_source _ x)) ξ ζ

/-- **The cone map is isometric** for the warped metric `dr² + |dy|² + r² g_N`. -/
theorem HessianConeChart.coneMetric_inner (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) (V W : TangentSpace (coneModel k m) q) :
    P.coneMetric.inner q V W = L.metric.inner (P.coneMap q)
      (mfderiv (coneModel k m) (𝓡 4) P.coneMap q V)
      (mfderiv (coneModel k m) (𝓡 4) P.coneMap q W) := by
  rw [(P.hasMFDerivAt_coneMap q).mfderiv]
  set c := chartAt (𝔼 m) q.2 with hc
  have hpt : P.chartCone c (coneCoord k c q) = P.coneMap q :=
    ((P.coneMap_eventuallyEq q).eq_of_nhds).symm
  have hiso := P.cone_isometry c (chart_mem_atlas _ q.2) (coneCoord k c q) (P.coneCoord_mem q)
    (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) c q.2) V)
    (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) c q.2) W)
  refine Eq.trans ?_ (hiso.symm.trans (inner_congr_point L.metric hpt _ _))
  have hl := link_inner_chart P.linkMetric q.2 V.2 W.2
  change _ = V.1.1 * W.1.1 + (q.1 : ℝ × 𝔼 k).1 ^ 2 * P.linkMetric.inner (c.symm (c q.2))
      (mfderiv (𝓡 m) (𝓡 m) c.symm (c q.2) (mfderiv (𝓡 m) (𝓡 m) c q.2 V.2))
      (mfderiv (𝓡 m) (𝓡 m) c.symm (c q.2) (mfderiv (𝓡 m) (𝓡 m) c q.2 W.2)) +
    inner ℝ V.1.2 W.1.2
  rw [hl]
  simp only [HessianConeChart.coneMetric, SmoothRiemannianMetric.warpedProduct_inner,
    coneRadius]
  rw [coneBaseMetric_inner k q.1 V.1 W.1]
  ring

theorem HessianConeChart.mfderiv_coneMap_injective (P : HessianConeChart.{u} k m L)
    (q : coneHalfSpace k × P.Link) :
    Function.Injective (mfderiv (coneModel k m) (𝓡 4) P.coneMap q) := by
  intro V W hVW
  by_contra hne
  have hp := P.coneMetric.pos q (V - W) (sub_ne_zero.mpr hne)
  rw [P.coneMetric_inner q] at hp
  have h0 : mfderiv (coneModel k m) (𝓡 4) P.coneMap q (V - W) = 0 := by
    rw [map_sub, hVW, sub_self]
  have hz : L.metric.inner (P.coneMap q) (0 : TangentSpace (𝓡 4) (P.coneMap q)) 0 = 0 := by
    rw [(L.metric.inner (P.coneMap q)).map_zero]
    rfl
  rw [h0, hz] at hp
  exact lt_irrefl _ hp

theorem HessianConeChart.isLocalDiffeomorph_coneMap (P : HessianConeChart.{u} k m L)
    (hmk : m + k = 3) : IsLocalDiffeomorph (coneModel k m) (𝓡 4) ∞ P.coneMap :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv P.coneMap
    P.contMDiff_coneMap (fun q => P.mfderiv_coneMap_injective q)
    (by simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; omega)

theorem HessianConeChart.coneMap_injective (P : HessianConeChart.{u} k m L) :
    Function.Injective P.coneMap := by
  intro q q' h
  have := P.cone_injOn (show 0 < (q.1 : ℝ × 𝔼 k).1 from q.1.2)
    (show 0 < (q'.1 : ℝ × 𝔼 k).1 from q'.1.2) h
  exact Prod.ext (Subtype.ext (congrArg Prod.snd this)) (congrArg Prod.fst this)

theorem HessianConeChart.range_coneMap (P : HessianConeChart.{u} k m L) :
    range P.coneMap = P.cone '' {p | 0 < p.2.1} := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(q.2, (q.1 : ℝ × 𝔼 k)), q.1.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(⟨p.2, hp⟩, p.1), rfl⟩

/-- The cone metric is Ricci flat. -/
theorem HessianConeChart.ricciTensor_coneMetric (P : HessianConeChart.{u} k m L)
    (hmk : m + k = 3) (q : coneHalfSpace k × P.Link) (V W : TangentSpace (coneModel k m) q) :
    ricciTensor P.coneMetric q V W = 0 := by
  have hΨ := P.isLocalDiffeomorph_coneMap hmk
  have hG : P.coneMetric = localPullMetric L.metric P.coneMap hΨ :=
    SmoothRiemannianMetric.ext_inner fun q V W => by
      rw [localPullMetric_inner]
      exact P.coneMetric_inner q V W
  rw [hG, ricciTensor_localPullMetric, ← metricRicciAt_apply_eq_ricciTensor, L.ricci_flat]
  rfl

end Cone

section Einstein

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 2 (Einstein link), proved.** -/
theorem coneLinkEinstein (k m : ℕ) : ConeLinkEinsteinStatement.{u} E k m := by
  intro hmk _hm X y t L P x
  have hric : ∀ v w : TangentSpace (𝓡 m) x,
      ricciTensor P.linkMetric x v w = ((m : ℝ) - 1) * P.linkMetric.inner x v w := by
    intro v w
    let q : coneHalfSpace k × P.Link := (⟨((1 : ℝ), (0 : 𝔼 k)), show (0 : ℝ) < 1 from one_pos⟩, x)
    have h0 := P.ricciTensor_coneMetric hmk q (0, v) (0, w)
    have hw := ricciTensor_warpedProduct_vertical (coneBaseMetric k) P.linkMetric
      (coneRadius k) (coneRadius_smooth k) (coneRadius_pos k) q
      (coneRadius_hessFun k q.1) (coneRadius_gradFun k q.1) v w
    rw [finrank_euclideanSpace_fin] at hw
    have h1 : ricciTensor P.linkMetric x v w - ((m : ℝ) - 1) * P.linkMetric.inner x v w = 0 :=
      hw.symm.trans h0
    linarith
  apply ContinuousMultilinearMap.ext
  intro v
  change _ = ((m : ℝ) - 1) * metricTensor0S P.linkMetric x v
  rw [metricTensor0S_apply]
  have hv : v = vec2 (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact (metricRicciAt_apply_eq_ricciTensor P.linkMetric x (v 0) (v 1)).trans (hric _ _)

end Einstein

section MeasureHelpers

/-- Pushing a density forward along an a.e.-measurable map. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {f : α → β} (hf : AEMeasurable f μ) {g : β → ℝ≥0∞}
    (hg : Measurable g) :
    Measure.map f (μ.withDensity (g ∘ f)) = (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hf.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply' _ _, withDensity_apply _ hs, Measure.restrict_map_of_aemeasurable hf hs,
    lintegral_map' hg.aemeasurable hf.restrict]
  rfl

theorem cast_measure_apply' {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (μ : @Measure α m₁) (s : Set α) :
    (cast (congrArg (fun m : MeasurableSpace α => @Measure α m) h) μ) s = μ s := by
  subst h
  rfl

theorem map_cast_measure' {α β : Type*} [MeasurableSpace β] {m₁ m₂ : MeasurableSpace α}
    (h : m₁ = m₂) (μ : @Measure α m₁) (f : α → β) :
    @Measure.map α β m₂ _ f (cast (congrArg (fun m : MeasurableSpace α => @Measure α m) h) μ) =
      @Measure.map α β m₁ _ f μ := by
  subst h
  rfl

theorem prod_apply_congr' {α β : Type*} {mα mα' : MeasurableSpace α}
    {mβ mβ' : MeasurableSpace β} (hα : mα = mα') (hβ : mβ = mβ') (μ : @Measure α mα)
    (ν : @Measure β mβ) (μ' : @Measure α mα') (ν' : @Measure β mβ')
    (hμ : ∀ s, μ s = μ' s) (hν : ∀ s, ν s = ν' s) (s : Set (α × β)) :
    @Measure.prod α β mα mβ μ ν s = @Measure.prod α β mα' mβ' μ' ν' s := by
  subst hα
  subst hβ
  have h1 : μ = μ' := Measure.ext fun s _ => hμ s
  have h2 : ν = ν' := Measure.ext fun s _ => hν s
  subst h1
  subst h2
  rfl

theorem volume_innerProduct_congr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m m' : MeasurableSpace V} (hb : @BorelSpace V _ m)
    (hb' : @BorelSpace V _ m') (s : Set V) :
    @volume V (@measureSpaceOfInnerProductSpace V _ _ _ m hb) s =
      @volume V (@measureSpaceOfInnerProductSpace V _ _ _ m' hb') s := by
  have h : m = m' := hb.measurable_eq.trans hb'.measurable_eq.symm
  subst h
  rfl

end MeasureHelpers

section BaseVolume

/-- The Riemannian volume of the flat half space is Lebesgue measure. -/
theorem map_val_coneBaseVolume (k : ℕ) :
    letI : MeasurableSpace (coneHalfSpace k) := borel (coneHalfSpace k)
    Measure.map (Subtype.val : coneHalfSpace k → ℝ × 𝔼 k)
      (riemannianVolumeMeasure (coneBaseModel k) (coneHalfSpace k) (coneBaseMetric k)) =
    ((volume : Measure ℝ).prod (volume : Measure (𝔼 k))).restrict (coneHalfSpace k) := by
  let _ : MeasurableSpace (coneHalfSpace k) := borel (coneHalfSpace k)
  have : BorelSpace (coneHalfSpace k) := ⟨rfl⟩
  have hval : Measurable (Subtype.val : coneHalfSpace k → ℝ × 𝔼 k) :=
    continuous_subtype_val.measurable
  have hvalb : @Measurable _ _ (borel (coneHalfSpace k)) (borel (ℝ × 𝔼 k))
      (Subtype.val : coneHalfSpace k → ℝ × 𝔼 k) := by
    let _ : MeasurableSpace (ℝ × 𝔼 k) := borel _
    have _ : BorelSpace (ℝ × 𝔼 k) := ⟨rfl⟩
    exact continuous_subtype_val.measurable
  ext A hA
  have hA' : MeasurableSet[borel (ℝ × 𝔼 k)] A := by
    rw [← BorelSpace.measurable_eq (α := ℝ × 𝔼 k)]
    exact hA
  rw [Measure.map_apply hval hA, Measure.restrict_apply hA]
  have hD := map_riemannianVolumeMeasure_restrictOpen (I := coneBaseModel k)
    ((euclideanMetric (E := ℝ)).prod (euclideanMetric (E := 𝔼 k))) (coneHalfSpace k)
  have h1 := congrArg (fun μ => μ A) hD
  rw [@Measure.map_apply _ _ (borel _) (borel _) _ _ hvalb _ hA',
    @Measure.restrict_apply _ (borel _) _ _ _ hA'] at h1
  refine h1.trans ?_
  rw [riemannianVolumeMeasure_prod,
    cast_measure_apply' (prod_borel_eq_borel_of_model (M := ℝ) (N := 𝔼 k) 𝓘(ℝ, 𝔼 k))]
  refine prod_apply_congr' (BorelSpace.measurable_eq (α := ℝ)).symm
    (BorelSpace.measurable_eq (α := 𝔼 k)).symm _ _ _ _ (fun s => ?_) (fun s => ?_) _
  · rw [riemannianVolumeMeasure_euclideanMetric]
  · rw [riemannianVolumeMeasure_euclideanMetric]
    exact volume_innerProduct_congr _ _ s

end BaseVolume

section ConeVolume

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}

/-- The reordering `(b, x) ↦ (x, b)` of the cone. -/
def coneSwap (k : ℕ) {N : Type*} (q : coneHalfSpace k × N) : N × ℝ × 𝔼 k :=
  (q.2, (q.1 : ℝ × 𝔼 k))

/-- **The cone volume formula** `dvol = r^m dvol_N dr dy` on `(0, ∞) × ℝ^k × N`. -/
theorem HessianConeChart.map_coneSwap_volume (P : HessianConeChart.{u} k m L) :
    letI : MeasurableSpace P.Link := borel P.Link
    letI : MeasurableSpace (coneHalfSpace k × P.Link) := borel _
    Measure.map (coneSwap k) (riemannianVolumeMeasure (coneModel k m) _ P.coneMetric) =
      (((riemannianVolumeMeasure (𝓡 m) P.Link P.linkMetric).prod
        ((volume : Measure ℝ).prod (volume : Measure (𝔼 k)))).withDensity
          fun p => ENNReal.ofReal (max p.2.1 0 ^ m)).restrict {p | 0 < p.2.1} := by
  let _ : MeasurableSpace P.Link := borel P.Link
  have _ : BorelSpace P.Link := ⟨rfl⟩
  let _ : MeasurableSpace (coneHalfSpace k) := borel _
  have _ : BorelSpace (coneHalfSpace k) := ⟨rfl⟩
  have hσN := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 m) P.linkMetric
  have hσB := riemannianVolumeMeasure_sigmaFinite (I := coneBaseModel k) (coneBaseMetric k)
  have hW := riemannianVolumeMeasure_warpedProduct (coneBaseMetric k) P.linkMetric
    (coneRadius k) (coneRadius_smooth k) (coneRadius_pos k)
  rw [finrank_euclideanSpace_fin] at hW
  have hval : Measurable (Subtype.val : coneHalfSpace k → ℝ × 𝔼 k) :=
    continuous_subtype_val.measurable
  have hg : Measurable fun p : ℝ × 𝔼 k => ENNReal.ofReal (max p.1 0 ^ m) :=
    ((measurable_fst.max measurable_const).pow_const m).ennreal_ofReal
  change @Measure.map _ _ (borel _) _ (coneSwap k) (riemannianVolumeMeasure (coneModel k m) _
    ((coneBaseMetric k).warpedProduct P.linkMetric (coneRadius k) (coneRadius_smooth k)
      (coneRadius_pos k))) = _
  rw [hW, map_cast_measure' (prod_borel_eq_borel_of_model (M := coneHalfSpace k)
    (N := P.Link) (𝓡 m))]
  have hcomp : coneSwap k = (Prod.swap : (ℝ × 𝔼 k) × P.Link → P.Link × ℝ × 𝔼 k) ∘
      Prod.map (Subtype.val : coneHalfSpace k → ℝ × 𝔼 k) id := rfl
  have hw : (fun b : coneHalfSpace k => ENNReal.ofReal (coneRadius k b ^ m)) =
      (fun p : ℝ × 𝔼 k => ENNReal.ofReal (max p.1 0 ^ m)) ∘ Subtype.val := by
    funext b
    simp only [Function.comp_apply, coneRadius,
      max_eq_left (show (0 : ℝ) < (b : ℝ × 𝔼 k).1 from b.2).le]
  rw [hcomp, ← Measure.map_map measurable_swap (hval.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hval measurable_id, Measure.map_id, Measure.prod_swap, hw,
    map_withDensity_comp hval.aemeasurable hg, map_val_coneBaseVolume,
    ← restrict_withDensity (coneHalfSpace k).isOpen.measurableSet]
  conv_lhs => rw [← Measure.restrict_univ (μ := riemannianVolumeMeasure (𝓡 m) P.Link
    P.linkMetric), Measure.prod_restrict, prod_withDensity_right hg]
  have hset : (univ ×ˢ (coneHalfSpace k : Set (ℝ × 𝔼 k))) =
      {p : P.Link × ℝ × 𝔼 k | 0 < p.2.1} := by
    ext p
    simp [coneHalfSpace]
  rw [hset]

end ConeVolume

section ConeMeasure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 3 (cone measure), proved.** -/
theorem coneMeasure (k m : ℕ) : ConeMeasureStatement.{u} E k m := by
  intro hmk X y t L P
  let _ : MeasurableSpace P.Link := borel P.Link
  have _ : BorelSpace P.Link := ⟨rfl⟩
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have hσN := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 m) P.linkMetric
  have hS : MeasurableSet {p : P.Link × ℝ × 𝔼 k | 0 < p.2.1} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet
  set φ : L.Limit → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((4 * Real.pi * L.age)⁻¹ ^ 2 * Real.exp (-L.potential x)) with hφ
  have hφm : Measurable φ :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp L.potential_smooth.continuous.neg))).measurable
  set ν := (riemannianVolumeMeasure (𝓡 m) P.Link P.linkMetric).prod
    ((volume : Measure ℝ).prod (volume : Measure (𝔼 k))) with hν
  set ρ0 : P.Link × ℝ × 𝔼 k → ℝ≥0∞ := fun p => ENNReal.ofReal (max p.2.1 0 ^ m) with hρ0def
  have hρ0 : Measurable ρ0 :=
    (((measurable_fst.comp measurable_snd).max measurable_const).pow_const m).ennreal_ofReal
  have hcone : AEMeasurable P.cone (ν.restrict {p | 0 < p.2.1}) :=
    P.cone_continuousOn.aemeasurable hS
  have hcone' : AEMeasurable P.cone ((ν.withDensity ρ0).restrict {p | 0 < p.2.1}) :=
    P.cone_continuousOn.aemeasurable hS
  have hdens : (ν.withDensity fun p =>
      ENNReal.ofReal (splitConeDensity m k L.entropy L.age p.2.1 p.2.2)).restrict
        {p | 0 < p.2.1} =
      ((ν.withDensity ρ0).restrict {p | 0 < p.2.1}).withDensity (φ ∘ P.cone) := by
    rw [restrict_withDensity hS, restrict_withDensity hS,
      ← withDensity_mul₀ hρ0.aemeasurable (hφm.comp_aemeasurable hcone)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hS] with p hp
    simp only [Pi.mul_apply, Function.comp_apply, hφ, hρ0def, splitConeDensity]
    rw [P.cone_potential p hp, ← ENNReal.ofReal_mul (pow_nonneg (le_max_right _ _) _), neg_add']
    congr 1
    ring
  rw [hdens, map_withDensity_comp hcone' hφm]
  have hmap := P.map_coneSwap_volume
  have hswap : @AEMeasurable _ _ _ (borel _) (coneSwap k : coneHalfSpace k × P.Link → _)
      (riemannianVolumeMeasure (coneModel k m) _ P.coneMetric) := by
    let _ : MeasurableSpace (coneHalfSpace k × P.Link) := borel _
    have _ : BorelSpace (coneHalfSpace k × P.Link) := ⟨rfl⟩
    exact (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst)).measurable.aemeasurable
  rw [← hmap] at hcone' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hcone' hswap]
  have hc : P.cone ∘ coneSwap k = P.coneMap := rfl
  rw [hc, Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry P.coneMetric
    L.metric P.coneMap (P.isLocalDiffeomorph_coneMap hmk) P.coneMap_injective P.coneMetric_inner,
    P.range_coneMap, restrict_withDensity P.cone_isOpen.measurableSet]

end ConeMeasure

end RicciFlow.Bamler.Structure
