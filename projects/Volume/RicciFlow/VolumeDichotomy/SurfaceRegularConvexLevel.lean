/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceConvexBarrier
import RicciFlow.VolumeDichotomy.SurfaceExhaustionSupport
import RicciFlow.VolumeDichotomy.SurfaceStrictSupport
import RicciFlow.VolumeDichotomy.SurfaceConvexPullback
import DifferentialGeometry.Topology.Morse.RegularSublevelBoundary
import DifferentialGeometry.Topology.Manifold.Sard
import Mathlib.Analysis.Convex.Jensen

/-! # Enclosing compact sets by regular totally convex domains

Only the part of the smooth sublevel inside the original compact convex set
is used. The positive barrier on its boundary keeps the new domain in the
interior. Sard's theorem selects a regular level in this gap.
-/
noncomputable section
open Filter Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology DifferentialGeometry.Topology.Morse
open scoped Manifold Topology ENNReal NNReal ContDiff
namespace RicciFlow.VolumeDichotomy

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem le_max_of_hessian_nonneg_on_convex
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hm : IsMetricNorm g) {C : Set M}
    (hC : IsTotallyConvex g C) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ∀ x ∈ C, ∀ v : TangentSpace I x, 0 ≤ hessFun g f x v v)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hg : Geodesic.IsGeodesicOn g γ (Icc a b))
    (hc : ContinuousOn γ (Icc a b)) (ha : γ a ∈ C) (hb : γ b ∈ C) {t : ℝ} (ht : t ∈ Icc a b) :
    f (γ t) ≤ max (f (γ a)) (f (γ b)) := by
  rcases hab.eq_or_lt with rfl | hab
  · obtain rfl := le_antisymm ht.2 ht.1
    exact le_max_left _ _
  obtain ⟨η,hη,hgeo,heq⟩ := exists_global_smooth_geodesic_extension_Icc g hm hab hg hc
  have H := hC hab.le hg hc ha hb
  have hs : ContDiff ℝ ∞ (f ∘ η) := (hf.comp hη).contDiff
  have hc' : ConvexOn ℝ (Icc a b) (f ∘ η) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hs.continuous.continuousOn
      (hs.differentiable (by simp)).differentiableOn
      ((ContDiff.iterate_deriv 1 hs).differentiable (by simp)).differentiableOn
    intro s hs'
    have hsi := interior_subset hs'
    have hmem : η s ∈ C := heq hsi ▸ H hsi
    rw [deriv2_comp_geo_on g isOpen_univ hf.contMDiffOn hη hgeo (mem_univ _)]
    exact hh _ hmem _
  rw [heq ht, heq (left_mem_Icc.mpr hab.le), heq (right_mem_Icc.mpr hab.le)]
  exact hc'.le_max_of_mem_Icc (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) ht

/-- Work with the intrinsic distance on an abstract carrier so that all
geodesic and Busemann estimates use the distance induced by the given metric. -/
private theorem regular_convex_domain_of_level_barriers
    {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ, ℂ) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [NoncompactSpace N]
    (o : N) (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) N) (hcomplete : RiemannianMetricComplete g)
    (hpos : ∀ x, 0 < metricScalarAt g x) {K : Set N} (hK : IsCompact K)
    (barrier : ∀ (F : N → ℝ) {b c : ℝ}, b < c → IsCompact {p | F p = c} →
      (∀ p : N, F p = c → ∃ f : N → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f ∧ f p = F p ∧
        (∀ᶠ x in 𝓝 p, f x ≤ F x) ∧
        ∀ v : TangentSpace 𝓘(ℝ, ℂ) p, v ≠ 0 → 0 < hessFun g f p v v) →
      ∃ H : N → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧ HasCompactSupport H ∧ (∀ x, 0 ≤ H x) ∧
        (∀ x, F x ≤ b → H x = 0) ∧ (∀ x, F x = c → 0 < H x) ∧
        ∀ x, F x ≤ c → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x, 0 ≤ hessFun g H x v v) :
    ∃ O U : Set N, ∃ H : N → ℝ, ∃ r : ℝ,
      IsOpen O ∧ IsConnected O ∧ IsCompact (closure O) ∧ K ⊆ O ∧
      SurfaceTotallyConvex g (closure O) ∧ IsOpen U ∧ closure O ⊆ U ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧ frontier O = {x | x ∈ U ∧ H x = r} ∧
      (∀ x ∈ U, x ∈ O ↔ H x < r) ∧ (∀ x, H x = r → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) H x ≠ 0) := by
  classical
  let I := 𝓘(ℝ, ℂ)
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; decide⟩
  let : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let : T3Space N := inferInstance
  let : T2Space (TangentBundle I N) := inferInstance
  let : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun x : N => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let : PseudoEMetricSpace N := (EMetricSpace.ofRiemannianMetric I N).toPseudoEMetricSpace
  let : MetricSpace N := EMetricSpace.toMetricSpace (fun x y => riemannianEDistOf_ne_top g x y)
  let : PseudoEMetricSpace N := (inferInstance : MetricSpace N).toEMetricSpace.toPseudoEMetricSpace
  let : IsRiemannianManifold I N := ⟨fun _ _ => rfl⟩
  let : CompleteSpace N := hcomplete.complete
  have hm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have hspos : HasPositiveSectionalCurvature g := by
    intro x v w hvw
    rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two g Complex.finrank_real_complex,
      g.symm x w v, ← pow_two]
    exact mul_pos (div_pos (hpos _) (by norm_num)) (gram_determinant_pos g x v w hvw)
  let F := rayExhaustion o
  have hF : Continuous F := (lipschitzWith_rayExhaustion o).continuous
  obtain ⟨d,hd⟩ := hK.bddAbove_image hF.continuousOn
  let b := max 0 d
  let c := b+1
  have hb : 0 ≤ b := le_max_left ..
  have hbc : b < c := lt_add_one _
  have hc : 0 < c := hb.trans_lt hbc
  let C := {x | F x ≤ c}
  let U := {x | F x < c}
  have hU : IsOpen U := isOpen_lt hF continuous_const
  have hcset : C = rayBusemannSublevel o c := Set.ext (fun _ => rayExhaustion_le_iff hc.le)
  have hcompact : IsCompact C := hcset ▸ isCompact_rayBusemannSublevel g hm hspos.toNonnegative o c
  have hconv : IsTotallyConvex g C :=
    hcset ▸ isTotallyConvex_rayBusemannSublevel g hm hspos.toNonnegative o c
  have hlevel : IsCompact {p | Real.exp (F p) = Real.exp c} := by
    have heq : {p | Real.exp (F p) = Real.exp c} = C ∩ {p | F p = c} := by
      ext x
      simp only [C, mem_ofPred_eq, mem_inter_iff, Real.exp_eq_exp]
      exact ⟨fun h => ⟨h.le,h⟩,And.right⟩
    rw [heq]
    exact hcompact.inter_right (isClosed_eq hF continuous_const)
  obtain ⟨H,hH,hcpt,hHn,hHz,hHl,hHH⟩ := barrier
    (fun y => Real.exp (F y)) (Real.exp_lt_exp.mpr hbc) hlevel (by
      intro p hp
      have he : F p = c := Real.exp_injective hp
      obtain ⟨φ,V,hV,hpV,hφ,hle,hface,heik,hlap⟩ :=
        exists_rayExhaustion_eikonal_support_laplacian_pos g hm Complex.finrank_real_complex
          (fun x => (hpos x).le) o p (show 0 < F p by rw [he]; exact hc) (hpos p)
      obtain ⟨f,hf,hfg,hfh⟩ :=
        exists_smooth_exp_germ_hessian_pos_of_surface_eikonal_laplacian_pos g
          Complex.finrank_real_complex hV hpV hφ heik hlap
      refine ⟨f,hf, hfg.self_of_nhds.trans (congrArg Real.exp hface), ?_,hfh⟩
      filter_upwards [hfg] with y hy
      rw [hy]
      exact Real.exp_le_exp.mpr (hle y))
  have hsep : ∃ m : ℝ, 0 < m ∧ ∀ x, F x = c → m ≤ H x := by
    by_cases hne : {p | Real.exp (F p) = Real.exp c}.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hlevel.exists_isMinOn hne hH.continuous.continuousOn
      exact ⟨H p,hHl p hp,fun x hx => hmin (congrArg Real.exp hx)⟩
    · exact ⟨1,one_pos,fun x hx => (hne ⟨x,congrArg Real.exp hx⟩).elim⟩
  obtain ⟨m,hmpos,hmsep⟩ := hsep
  obtain ⟨r,hr,hreg⟩ := hH.exists_regular_value_of_hasCompactSupport hcpt hmpos
  let O := U ∩ {x | H x < r}
  let D := C ∩ {x | H x ≤ r}
  have hD : IsCompact D := hcompact.inter_right (isClosed_le hH.continuous continuous_const)
  have hOU : IsOpen O := hU.inter (isOpen_lt hH.continuous continuous_const)
  have hDU : D ⊆ U := by
    intro x hx
    exact lt_of_le_of_ne hx.1 (fun he => (not_lt_of_ge (hmsep x he)) (hx.2.trans_lt hr.2))
  have hOsub : O ⊆ D := by
    intro x hx
    exact ⟨le_of_lt (show F x < c from hx.1),le_of_lt (show H x < r from hx.2)⟩
  have hcl : closure O = D := by
    apply Subset.antisymm (closure_minimal hOsub hD.isClosed)
    intro x hx
    apply hU.inter_closure
    exact ⟨hDU hx, by rw [closure_lt_sublevel_eq_sublevel H r hH hreg]; exact hx.2⟩
  have hmax {γ : ℝ → N} {a b : ℝ} (hab : a ≤ b)
      (hgeo : Geodesic.IsGeodesicOn g γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b))
      (ha : γ a ∈ C) (hb : γ b ∈ C) {t : ℝ} (ht : t ∈ Icc a b) :=
    le_max_of_hessian_nonneg_on_convex g hm hconv hH
      (fun y hy v => hHH y (Real.exp_le_exp.mpr hy) v) hab hgeo hcont ha hb ht
  have hcd : IsTotallyConvex g D := by
    intro γ a b hab hgeo hcont ha hb t ht
    exact ⟨hconv hab hgeo hcont ha.1 hb.1 ht,
      (hmax hab hgeo hcont ha.1 hb.1 ht).trans (max_le ha.2 hb.2)⟩
  have hco : IsTotallyConvex g O := by
    intro γ a b hab hgeo hcont ha hb t ht
    have hdt := hcd hab hgeo hcont (hOsub ha) (hOsub hb) ht
    exact ⟨hDU hdt, (hmax hab hgeo hcont (hOsub ha).1 (hOsub hb).1 ht).trans_lt (max_lt ha.2 hb.2)⟩
  have hinside {x : N} (hx : F x ≤ b) : x ∈ O :=
    ⟨hx.trans_lt hbc, (hHz x (Real.exp_le_exp.mpr hx)).trans_lt hr.1⟩
  have h0 : o ∈ O := hinside (by simpa [F] using hb)
  refine ⟨O,U,H,r,hOU,(hco.isPathConnected g hm ⟨o,h0⟩).isConnected,
    hcl ▸ hD,fun x hx => hinside ((hd (mem_image_of_mem F hx)).trans (le_max_right ..)),
    hcl ▸ hcd,hU,hcl ▸ hDU,hH,?_,fun x hx => ⟨And.right,fun h => ⟨hx,h⟩⟩,?_⟩
  · rw [hOU.frontier_eq,hcl]
    ext x
    exact ⟨fun h => ⟨hDU h.1,le_antisymm h.1.2 (not_lt.mp (fun hlt => h.2 ⟨hDU h.1,hlt⟩))⟩,
      fun h => ⟨⟨le_of_lt (show F x < c from h.1),le_of_eq (show H x = r from h.2)⟩,
        fun hO => (show H x = r from h.2).not_lt hO.2⟩⟩
  · exact hreg

/-- A compact set on the complete positive plane lies in a relatively compact
connected open domain with totally convex closure. Its boundary is a compact
regular level of a smooth function in an open neighborhood. -/
theorem exists_totallyConvex_regular_domain_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (hcomplete : RiemannianMetricComplete g)
    (hpos : ∀ x, 0 < metricScalarAt g x) {K : Set ℂ} (hK : IsCompact K) :
    ∃ O U : Set ℂ, ∃ H : ℂ → ℝ, ∃ r : ℝ,
      IsOpen O ∧ IsConnected O ∧ IsCompact (closure O) ∧ K ⊆ O ∧
      SurfaceTotallyConvex g (closure O) ∧ IsOpen U ∧ closure O ⊆ U ∧
      ContDiff ℝ ∞ H ∧ frontier O = {x | x ∈ U ∧ H x = r} ∧
      (∀ x ∈ U, x ∈ O ↔ H x < r) ∧ (∀ x, H x = r → fderiv ℝ H x ≠ 0) := by
  obtain ⟨O,U,H,r,hO,hconn,hcomp,hKO,hconv,hU,hsub,hH,hfront,hinside,hreg⟩ :=
    regular_convex_domain_of_level_barriers (0 : ℂ) g hcomplete hpos hK (by
      intro F b c hbc hlevel hsupport
      obtain ⟨H,hH,hcomp,hn,hz,hp,hess⟩ :=
        exists_convex_barrier_of_compact_supported_level g F hbc hlevel (by
          intro p hp
          obtain ⟨f,hf,he,hl,hh⟩ := hsupport p hp
          exact ⟨f,hf.contDiff,he,hl,hh⟩)
      exact ⟨H,hH.contMDiff,hcomp,hn,hz,hp,fun x hx v => (hess x hx v).1⟩)
  refine ⟨O,U,H,r,hO,hconn,hcomp,hKO,hconv,hU,hsub,hH.contDiff,hfront,hinside,?_⟩
  intro x hx hzero
  apply hreg x hx
  simp [mfderiv_eq_fderiv, hzero]

end RicciFlow.VolumeDichotomy
