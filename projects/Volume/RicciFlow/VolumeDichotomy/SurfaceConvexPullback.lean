/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositiveSurfacePlane
import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Metric.CompletenessPullback

/-! # Intrinsic total convexity under an ambient diffeomorphism

The closed-interval extension argument below adapts the midpoint-and-closure
proof of the private `geodesicSegment_eqOn_intrinsic` in the pinned
`Geometry/Comparison/Soul/SoulConvexCore.lean`, lines 261–300. It exposes a
global smooth geodesic extension, so the endpoint regularity of an arbitrary
input curve is not assumed when transporting a closed geodesic segment.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

section CompatibleCompleteMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Every continuous closed geodesic segment in a compatible complete
Riemannian metric agrees on that interval with a global smooth geodesic. -/
theorem exists_global_smooth_geodesic_extension_Icc
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hgeo : IsGeodesicOn g γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b)) :
    ∃ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ δ ∧ IsGeodesic g δ ∧
      EqOn γ δ (Icc a b) := by
  let r : ℝ := (a + b) / 2
  let γ₀ : ℝ → M := fun t => γ (t + r)
  let q : M := γ₀ 0
  let v : TangentSpace I q := mfderiv 𝓘(ℝ, ℝ) I γ₀ 0 1
  let η := intrinsicGeodesic g hmetric q v
  have hrleft : a < r := by dsimp [r]; linarith
  have hrright : r < b := by dsimp [r]; linarith
  have hmap : MapsTo (fun t : ℝ => t + r) (Icc (a - r) (b - r)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hγ₀cont : ContinuousOn γ₀ (Icc (a - r) (b - r)) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn hmap
  have hγ₀geo : IsGeodesicOn g γ₀ (Ioo (a - r) (b - r)) := by
    have h := Geodesic.isGeodesicOn_comp_affine (I := I) (c := 1) (d := r) hgeo
    intro t ht
    simpa only [one_mul] using h t (by
      change 1 * t + r ∈ Icc a b
      simpa only [one_mul] using hmap (Ioo_subset_Icc_self ht))
  have heq : EqOn γ₀ η (Ioo (a - r) (b - r)) := by
    apply geo_eqOn_of_initial g isOpen_Ioo isPreconnected_Ioo
      (show (0 : ℝ) ∈ Ioo (a - r) (b - r) by constructor <;> linarith)
      hγ₀geo ((intrinsicGeodesic_isGeodesic g hmetric q v).isGeodesicOn _)
      (hγ₀cont.mono Ioo_subset_Icc_self) (intrinsicGeodesic_continuous g hmetric q v).continuousOn
    · exact (intrinsicGeodesic_zero g hmetric q v).symm
    · exact (intrinsicGeodesic_mfderiv_zero g hmetric q v).symm
  have heqClosed : EqOn γ₀ η (Icc (a - r) (b - r)) := by
    apply heq.of_subset_closure hγ₀cont (intrinsicGeodesic_continuous g hmetric q v).continuousOn
      Ioo_subset_Icc_self
    rw [closure_Ioo (by linarith : a - r ≠ b - r)]
  let δ : ℝ → M := fun t => η (t - r)
  have hδ : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ :=
    (intrinsicGeodesic_contMDiff g hmetric q v).comp
      (contDiff_id.sub contDiff_const).contMDiff
  have hδgeo : IsGeodesic g δ := by
    have h := Geodesic.isGeodesicOn_comp_affine (I := I) (c := 1) (d := -r)
      ((intrinsicGeodesic_isGeodesic g hmetric q v).isGeodesicOn univ)
    intro t
    simpa only [one_mul, ← sub_eq_add_neg] using h t (mem_univ _)
  refine ⟨δ, hδ, hδgeo, ?_⟩
  intro t ht
  have ht' : t - r ∈ Icc (a - r) (b - r) := by
    constructor <;> linarith [ht.1, ht.2]
  simpa only [γ₀, sub_add_cancel] using heqClosed ht'

end CompatibleCompleteMetric

section DistanceFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Pullback by a smooth ambient diffeomorphism preserves intrinsic total
convexity. Completeness constructs the global source-geodesic extension. -/
theorem surfaceTotallyConvex_preimage_diffeomorph
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (hcomplete : RiemannianMetricComplete g)
    (e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) {S : Set N} (hS : SurfaceTotallyConvex g S) :
    SurfaceTotallyConvex (Diffeomorph.pullbackMetricCross g e) (e ⁻¹' S) := by
  classical
  let I := 𝓘(ℝ, E)
  let h := Diffeomorph.pullbackMetricCross g e
  have hcompleteh : RiemannianMetricComplete h :=
    DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hcomplete e
  let : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I N
  let : T3Space N := inferInstance
  let : T2Space (TangentBundle I N) := inferInstance
  let : RiemannianBundle (fun x : N => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric I N
  let : PseudoEMetricSpace N :=
    (EMetricSpace.ofRiemannianMetric I N).toPseudoEMetricSpace
  let : MetricSpace N := EMetricSpace.toMetricSpace (fun x y => by
    change riemannianEDistOf h x y ≠ (⊤ : ENNReal)
    exact riemannianEDistOf_ne_top h x y)
  let : PseudoEMetricSpace N :=
    (inferInstance : MetricSpace N).toEMetricSpace.toPseudoEMetricSpace
  let : IsRiemannianManifold I N := ⟨fun _ _ => rfl⟩
  let : CompleteSpace N := hcompleteh.complete
  have hmetric : IsMetricNorm h := isMetricNorm_of_riemannianBundle h
  intro γ a b hab hgeo hcont ha hb t ht
  rcases hab.eq_or_lt with rfl | hablt
  · have ht0 : t = a := le_antisymm ht.2 ht.1
    simpa only [ht0] using ha
  obtain ⟨δ, hδ, hδgeo, heq⟩ :=
    exists_global_smooth_geodesic_extension_Icc h hmetric hablt hgeo hcont
  have hmapped : IsGeodesic g (fun s => e (δ s)) :=
    Geodesic.geodesic_mapCross g e δ hδ hδgeo
  have hmapcont : Continuous (fun s => e (δ s)) := e.continuous.comp hδ.continuous
  have hδa : δ a = γ a := (heq (left_mem_Icc.mpr hab)).symm
  have hδb : δ b = γ b := (heq (right_mem_Icc.mpr hab)).symm
  have hinside : e (δ t) ∈ S :=
    hS hab (hmapped.isGeodesicOn (Icc a b)) hmapcont.continuousOn
      (by rw [hδa]; exact ha) (by rw [hδb]; exact hb) ht
  change e (γ t) ∈ S
  rw [heq ht]
  exact hinside

end DistanceFree
end RicciFlow.VolumeDichotomy
