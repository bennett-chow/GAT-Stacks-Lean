/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedCollarScalar
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarCalibration
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedGraphJets

/-!
# Moving-center metric jets in Cartesian coordinates

Spatially smooth compact-open convergence of angular-product Gram matrices gives
all ordinary Cartesian derivatives at any converging centers in the open slab.
Changing the model vector space uses a fixed linear isomorphism. Its Jacobian
acts on both tensor slots.
-/

noncomputable section
open Filter Set Metric Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open BryantLaw
namespace BryantBlueprint.SphericalEnd
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "J" => 𝓘(ℝ, V)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩

/-- Smooth compact-open convergence controls the full jet at a moving center on the
interior of its convergence domain. -/
theorem jetsConverge_of_compact_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} {g : E → F} (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hg : ContDiff ℝ ∞ g)
    (h : MapCInfConvergenceOnCompacts U f g) {p : ℕ → E} {x : E}
    (hp : Tendsto p atTop (𝓝 x)) (hx : x ∈ U) : JetsConverge atTop p x f g := by
  obtain ⟨r,hr,hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hm : Tendsto p atTop (𝓝[closedBall x r] x) := tendsto_nhdsWithin_iff.mpr
    ⟨hp,hp.eventually (closedBall_mem_nhds _ hr)⟩
  refine ⟨.of_forall fun n => (hf n).contDiffAt,hg.contDiffAt,fun k => ?_⟩
  have hu := h.tendstoUniformlyOn_iteratedFDeriv hU (isCompact_closedBall x r) hrU
    (fun n => (hf n).contDiffOn) hg.contDiffOn k
  exact hu.tendsto_comp (hg.continuous_iteratedFDeriv (by simp)).continuousWithinAt hm

private theorem cartProductGram (e : Cart ≃L[ℝ] V) (G : SmoothRiemannianMetric J V)
    (y : Cart) :
    pullbackForm (coordinateInner G (e y), e.toContinuousLinearMap) =
      euclideanGram (localPullMetric G e e.toDiffeomorph.isLocalDiffeomorph) y := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change G.inner (e y) (e v) (e w) =
    (localPullMetric G e e.toDiffeomorph.isLocalDiffeomorph).inner y v w
  erw [localPullMetric_inner G e e.toDiffeomorph.isLocalDiffeomorph y v w]
  rw [mfderiv_eq_fderiv,e.fderiv]
  rfl

/-- Convert a sequence of smooth product-coordinate metrics to Cartesian moving jets
after pullback by any fixed linear isomorphism. -/
theorem cartesian_jets_of_angular_gram (e : Cart ≃L[ℝ] V) (G : ℕ → SmoothRiemannianMetric J V)
    (G₀ : SmoothRiemannianMetric J V) {U : Set V} (hU : IsOpen U)
    (h : ∀ i j, MapCInfConvergenceOnCompacts U (fun n => chartGramOnE (G n) 0 i j)
      (chartGramOnE G₀ 0 i j))
    {z : ℕ → V} {x : V} (hz : Tendsto z atTop (𝓝 x)) (hx : x ∈ U) :
    JetsConverge atTop (fun n => e.symm (z n)) (e.symm x)
      (fun n => euclideanGram (localPullMetric (G n) e e.toDiffeomorph.isLocalDiffeomorph))
      (euclideanGram (localPullMetric G₀ e e.toDiffeomorph.isLocalDiffeomorph)) := by
  let W := e ⁻¹' U
  have hW : IsOpen W := hU.preimage e.continuous
  have hc := (coordinate_metric_fields_converge G G₀ hU h).1
  have smooth (H : SmoothRiemannianMetric J V) := (coordinate_metric_fields_smooth H).1
  have hg := MapCInfConvergenceOnCompacts.precomp (f := ⇑e) hW hU hc e.contDiff.contDiffOn
    (fun _ hz => hz) (fun n => (smooth (G n)).contDiffOn) (smooth G₀).contDiffOn
  have hj := jetsConverge_of_compact_open hW (fun n => (smooth (G n)).comp e.contDiff)
    ((smooth G₀).comp e.contDiff) hg (e.symm.continuous.continuousAt.tendsto.comp hz)
    (show e.symm x ∈ W by simpa [W] using hx)
  let R := fun A : V →L[ℝ] V →L[ℝ] ℝ => pullbackForm (A,e.toContinuousLinearMap)
  have hs : ContDiff ℝ ∞ R := pullbackForm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  exact (hj.postcomp_smooth R hs).congr
    (.of_forall fun n => .of_forall fun y => cartProductGram e (G n) y)
    (.of_forall fun y => cartProductGram e G₀ y)

/-- Recenter ordinary spatial Gram data at arbitrary converging product-coordinate
points and replace the given positive metric scaling by their physical scalar curvature. -/
def pointedScalarCharts_of_product_gram
    {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
    (g : SmoothRiemannianMetric I₄ M) (φ : ℕ → V → M)
    (hφ : ∀ n, IsLocalDiffeomorph J I₄ ∞ (φ n)) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (a : E₃ → RoundLink) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) {k : ℝ} (hk : 0 < k)
    {U : Set V} (hU : IsOpen U) (hg : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (spatialChartMetric g (c n) (hc n) (φ n) (hφ n)) 0 i j)
      (chartGramOnE (roundPatchMetric k hk a ha) 0 i j))
    {z : ℕ → V} {x : V} (hz : Tendsto z atTop (𝓝 x)) (hx : x ∈ U)
    (hpos : ∀ n, 0 < metricScalarAt g (φ n (z n))) :
    PointedScalarCylinderCharts g (fun n => φ n (z n)) := by
  let e : Cart ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [Cart,Module.finrank_prod])
  let G n := spatialChartMetric g (c n) (hc n) (φ n) (hφ n)
  let G₀ := roundPatchMetric k hk a ha
  let B := cylinderMetric (scaleMetric k hk roundLinkMetric)
  let ψ n := φ n ∘ e
  let u := roundPatch a ∘ e
  have hψ (n : ℕ) : IsLocalDiffeomorph I₄ I₄ ∞ (ψ n) := fun y =>
    IsLocalDiffeomorphAt.comp (K := I₄) (M := Cart) (N := V) (P := M)
      (e.toDiffeomorph.isLocalDiffeomorph y) (hφ n (e y))
  have hu : IsLocalDiffeomorph I₄ ((𝓡 3).prod 𝓘(ℝ)) ∞ u := fun y =>
    IsLocalDiffeomorphAt.comp (K := (𝓡 3).prod 𝓘(ℝ)) (M := Cart) (N := V) (P := RoundLink × ℝ)
      (e.toDiffeomorph.isLocalDiffeomorph y) (roundPatch_local a ha (e y))
  let p n := e.symm (z n)
  have hp (n : ℕ) : ψ n (p n) = φ n (z n) := by simp [ψ,p]
  have he : (fun n => ψ n (p n)) = fun n => φ n (z n) := funext hp
  rw [← he]
  apply pointedScalarCharts_of_cylindrical_jets (fun n => c n ^ 2) (fun n => sq_pos_of_pos (hc n))
    ψ hψ u hu hk (x := e.symm x) (fun i => (hp i).symm ▸ hpos i)
  have hs := cartesian_jets_of_angular_gram e G G₀ hU hg hz hx
  have hsrc (n : ℕ) : localPullMetric (G n) e e.toDiffeomorph.isLocalDiffeomorph =
      localPullMetric (scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g) (ψ n) (hψ n) :=
    localPullMetric_comp _ (φ n) e (hφ n) _ (hψ n)
  have hlim : localPullMetric G₀ e e.toDiffeomorph.isLocalDiffeomorph =
      localPullMetric B u hu := localPullMetric_comp B (roundPatch a) e (roundPatch_local a ha) _ hu
  simp_rw [hsrc,hlim] at hs
  exact hs

end BryantBlueprint.SphericalEnd
