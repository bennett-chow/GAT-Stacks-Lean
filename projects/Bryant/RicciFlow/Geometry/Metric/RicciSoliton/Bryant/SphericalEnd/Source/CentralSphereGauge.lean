/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.CompactReferenceInjectivity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.MarkedGraphMetric
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-! # A compact transverse metric and gauges on the actual steady level spheres -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
local notation "S" => BryantLaw.RoundLink
local notation "I₃" => 𝓡 3
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "JP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ BryantLaw.LinkAmbient = 3 + 1) := ⟨by simp⟩

/-- A finite metric bound and intrinsic curvature-jet control on one fixed inner
sequence of exact spherical levels give a smooth metric on the whole sphere. The
same reparametrized embeddings compare ambient tangent-vector lengths to this
metric with arbitrarily small distortion. The marked angular point stays fixed. -/
theorem exists_central_sphere_gauge {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞) (m : ℕ → ℝ) (u : ℕ → S → ℝ)
    (hu : ∀ i, IsRegularSphericalLevelGraph g f (Φ i) (m i) (u i))
    (d : ℕ → ℝ) (hd : ∀ i, 0 < d i) (p : S) (h₀ : SmoothRiemannianMetric I₃ S)
    (hquad : ∀ᶠ i in atTop, ∀ x (v : TangentSpace I₃ x),
      let G := markedGraphMetric g f (Φ i) (hu i) (d i) (hd i)
      h₀.inner x v v ≤ 4 * G.inner x v v ∧ G.inner x v v ≤ 4 * h₀.inner x v v)
    (hjets : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x,
      curvDerivNorm k (markedGraphMetric g f (Φ i) (hu i) (d i) (hd i)) x ≤ C) :
    ∃ σ : ℕ → ℕ, ∃ α : ℕ → (S ≃ₘ⟮I₃,I₃⟯ S), ∃ h : SmoothRiemannianMetric I₃ S,
      StrictMono σ ∧ (∀ i, α i p = p) ∧
      let j i z := Φ (σ i) (α i z,u (σ i) (α i z))
      (∀ i, ContMDiff I₃ I₄ ∞ (j i)) ∧ (∀ i, Injective (j i)) ∧
      (∀ i z, f (j i z) = m (σ i)) ∧
      ∀ L : ℝ, 1 < L → ∀ᶠ i in atTop, ∀ z (v : TangentSpace I₃ z),
        let W := mfderiv I₃ I₄ (j i) z v
        h.inner z v v ≤ L * ((d (σ i))^2 * g.inner (j i z) W W) ∧
          (d (σ i))^2 * g.inner (j i z) W W ≤ L * h.inner z v v := by
  let G i := markedGraphMetric g f (Φ i) (hu i) (d i) (hd i)
  let j (i : ℕ) (z : S) := Φ i (z,u i z)
  have hj (i : ℕ) : IsSmoothEmbedding I₃ I₄ ∞ (j i) := (hu i).2.2.1
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp : 1 <
      Module.finrank ℝ BryantLaw.LinkAmbient)) 0 zero_le_one)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨by simp⟩
  obtain ⟨σ,hσ,h,α,hp,hconv⟩ := exists_global_gauge_of_compact_reference h₀ G p hquad hjets
  refine ⟨σ,α,h,hσ,hp,fun i => (hj (σ i)).isImmersion.contMDiff.comp (α i).contMDiff,
    fun i => (hj (σ i)).isEmbedding.injective.comp (α i).injective,
    fun i z => (hu (σ i)).2.2.2.1 (α i z),?_⟩
  intro L hL
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hε : 0 < 1 - 1/L := sub_pos.mpr ((div_lt_one hL₀).mpr hL)
  have hlo : L * (1-(1-1/L)) = 1 := by field_simp; ring
  have hhi : 1+(1-1/L) ≤ L := by
    have he := sq_nonneg (L-1)
    apply (le_of_mul_le_mul_left _ hL₀)
    field_simp
    nlinarith
  filter_upwards [hconv.eventually_quadratic_bounds isCompact_univ hε] with i hi z v
  have hquad' := hi z (mem_univ z) v
  let a := α i
  have hv : mfderiv I₃ I₄ ((j (σ i)) ∘ a) z v =
      mfderiv I₃ I₄ (j (σ i)) (a z) (mfderiv I₃ I₃ a z v) :=
    mfderiv_comp_apply _ ((hj (σ i)).isImmersion.contMDiff.mdifferentiable
      (by simp) _) (a.contMDiff.mdifferentiable (by simp) _) _
  have hw : (Diffeomorph.pullbackMetricCross (G (σ i)) a).inner z v v =
      (d (σ i))^2 * g.inner ((j (σ i) ∘ a) z) (mfderiv I₃ I₄ (j (σ i) ∘ a) z v)
        (mfderiv I₃ I₄ (j (σ i) ∘ a) z v) := by
    rw [Diffeomorph.pullbackMetricCross_inner,hv]
    exact (SmoothRiemannianMetric.pullbackOfImmersion_inner _ _ _ _ _ _ _).trans
      (scaleMetric_inner ..)
  have hl := mul_le_mul_of_nonneg_left hquad'.1 hL₀.le
  rw [← mul_assoc,hlo,one_mul] at hl
  exact ⟨hl.trans_eq (congrArg (L * ·) hw),hw.symm.trans_le
    (hquad'.2.trans (mul_le_mul_of_nonneg_right hhi (metric_inner_self_nonneg h z v)))⟩

end BryantBlueprint.SphericalEnd
