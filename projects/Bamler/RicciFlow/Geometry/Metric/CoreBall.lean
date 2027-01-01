/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreDistance
import RicciFlow.Topology.CoreSheet

/-! # Exact ambient balls on an unchanged embedded metric core -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [T2Space N] in
/-- Every target ball over a contained original ball remains on the retained
sheet. The actual injective product map rules out paths escaping through an
added region; no completeness or minimizing geodesic is assumed. -/
theorem riemannianBallOf_subset_core_of_product_sheet
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : U ≃ₘ⟮I, J⟯ V)
    {j : N → M × ℝ} (hj : Continuous j) (hinj : Function.Injective j)
    (c : ℝ) (hsection : ∀ x : U, j (Φ x).val = (x.val, c))
    (hcontract : ∀ x y, riemannianEDistOf g (j x).1 (j y).1 ≤
      riemannianEDistOf h x y)
    (p : U) {r : ℝ} (hball : riemannianBallOf g p.val r ⊆ U) :
    riemannianBallOf h (Φ p).val r ⊆ V := by
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨h.toRiemannianMetric⟩
  intro q hq
  change riemannianEDist J (Φ p).val q < ENNReal.ofReal r at hq
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hq
  have hprojball : riemannianBallOf h (Φ p).val r ⊆
      {z | (j z).1 ∈ U} := by
    intro z hz
    apply hball
    have hc := (hcontract (Φ p).val z).trans_lt hz
    change riemannianEDistOf g p.val (j z).1 < ENNReal.ofReal r
    simpa only [hsection, Prod.fst] using hc
  have hmaps : MapsTo γ (Icc 0 1) {z | (j z).1 ∈ U} :=
    mapsTo_of_riemannianEDistOf_add_pathELength_lt h (Φ p).val _
      (ENNReal.ofReal r) hprojball γ hγ (by
        rw [hγ0, riemannianEDistOf_self, zero_add]
        exact hlen)
  have hstay := RicciFlow.Topology.mapsTo_open_sheet_of_connected
    V.isOpen hj hinj c (fun x : U => (Φ x).val)
    (fun x => (Φ x).property) hsection
    (fun z hz => by
      have he := hsection (Φ.symm ⟨z, hz⟩)
      simpa only [Φ.apply_symm_apply] using congrArg Prod.snd he)
    (f := fun t : unitInterval => γ t) hγ.continuousOn.domRestrict
    (fun t => hmaps t.property)
    ⟨0, by change γ 0 ∈ V; rw [hγ0]; exact (Φ p).property⟩
  have hh := hstay 1
  change γ 1 ∈ V at hh
  rwa [hγ1] at hh

/-- The full ambient target ball is exactly the image of the original ball,
with its actual radius, once that original ball lies in the retained core. -/
theorem riemannianBallOf_eq_core_image_of_product_sheet
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : U ≃ₘ⟮I, J⟯ V)
    (hcore : Diffeomorph.pullbackMetricCross (h.restrictOpen V) Φ = g.restrictOpen U)
    {j : N → M × ℝ} (hj : Continuous j) (hinj : Function.Injective j)
    (c : ℝ) (hsection : ∀ x : U, j (Φ x).val = (x.val, c))
    (hcontract : ∀ x y, riemannianEDistOf g (j x).1 (j y).1 ≤
      riemannianEDistOf h x y)
    (p : U) {r : ℝ} (hball : riemannianBallOf g p.val r ⊆ U) :
    riemannianBallOf h (Φ p).val r =
      (fun x : U => (Φ x).val) '' {x : U | x.val ∈ riemannianBallOf g p.val r} := by
  ext q
  constructor
  · intro hq
    have hqV := riemannianBallOf_subset_core_of_product_sheet g h U V Φ hj hinj
      c hsection hcontract p hball hq
    let x : U := Φ.symm ⟨q, hqV⟩
    have hx : (Φ x).val = q := congrArg Subtype.val (Φ.apply_symm_apply ⟨q, hqV⟩)
    refine ⟨x, ?_, hx⟩
    have hc := hcontract (Φ p).val (Φ x).val
    rw [hsection, hsection] at hc
    exact hc.trans_lt (by rw [hx]; exact hq)
  · rintro ⟨x, hx, rfl⟩
    exact riemannianEDistOf_map_lt_of_pullback_eq_of_ball_subset g h U V Φ hcore
      p x hball hx

end RicciFlow.Geometry.Metric
