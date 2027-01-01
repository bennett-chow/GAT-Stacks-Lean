/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedIntrinsicWindows
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainMetric
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapter
import DifferentialGeometry.Geometry.Metric.CylinderAxial
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal

/-!
# Canonical pointed Cheeger–Gromov convergence supplies the marked cylinder

On each finite window use Qin's exact identity for the covariant metric norm on
a fixed subdomain under a diffeomorphic marking of the pointed limit. The input
metrics are the actual scalar multiples of the original physical metric.
-/
noncomputable section
open Set Filter Manifold Function Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open BryantLaw
namespace BryantBlueprint.SphericalEnd

local notation "JP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp⟩
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Physical centers and rescaled metrics as an ordinary sequence of pointed manifolds. -/
abbrev pointedSpatialRescalings (g : SmoothRiemannianMetric I₄ M) (z : ℕ → M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) : PointedRiemannianSeq.{u} I₄ :=
  RicciFlow.Geometry.LocalFlowLimitAdapter.pointedSeq
    (fun n => scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g) z

/-- An ordinary canonical pointed limit identified isometrically with the product
round cylinder yields marked metric convergence on every window with the original
physical centers and length scales. -/
theorem exists_marked_round_of_pointed_convergence (g : SmoothRiemannianMetric I₄ M)
    (z : ℕ → M) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) {σ : ℕ → ℕ}
    (hc₀ : Tendsto (c ∘ σ) atTop (𝓝 0)) (L : PointedRiemannianManifold.{u} I₄)
    (F : PointedRiemannianConvergenceMaps (pointedSpatialRescalings g z c hc) L σ)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (e : (RoundLink × ℝ) ≃ₘ⟮JP, I₄⟯ L.M) {k : ℝ} (hk : 0 < k)
    (he : Diffeomorph.pullbackMetricCross L.metric e =
      cylinderMetric (scaleMetric k hk roundLinkMetric)) :
    ∃ D : MarkedRoundCylinderConvergence g, D.linkScale = k ∧
      (∀ n, D.chart n (D.angle, 0) = z (σ n)) ∧ (∀ n, D.scale n = c (σ n)) ∧
      ∀ W : ℝ, 0 < W → D.GramOn W := by
  let w := e.symm L.basepoint
  let q := w.1
  let e₀ := cylinderAxialDiffeomorph (I := 𝓡 3) (M := RoundLink) w.2 1 (by norm_num)
  let d := e₀.trans e
  have hq : d (q, 0) = L.basepoint := by
    change e (q,w.2 + 1*0) = L.basepoint
    simp only [mul_zero,add_zero]
    exact e.apply_symm_apply L.basepoint
  have hiso : Diffeomorph.pullbackMetricCross L.metric d =
      cylinderMetric (scaleMetric k hk roundLinkMetric) := by
    rw [← Diffeomorph.pullbackMetricCross_trans,he,
      Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    exact pullback_cylinderMetric_cylinderAxialDiffeomorph _ _ _ _
  let Φ := fun n => d.toPartialDiffeomorph.trans (F.partialDiffeomorph n)
  have hsrc (n : ℕ) (x : RoundLink × ℝ) : x ∈ (Φ n).source ↔ d x ∈ F.source n :=
    ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩
  have hslab (W : ℝ) : ∀ᶠ n in atTop, univ ×ˢ Icc (-W) W ⊆ (Φ n).source := by
    let K : Set (RoundLink × ℝ) := univ ×ˢ Icc (-W) W
    have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
    obtain ⟨N,hN⟩ := F.source_subset (hK.image d.continuous)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    exact (hsrc n x).mpr (hN n hn (mem_image_of_mem _ hx))
  have hm (W : ℝ) (hW : 0 < W) (a : EuclideanSpace ℝ (Fin 3) → RoundLink)
      (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) (i j) :
      MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-W) W)
        (fun n => markedProductGram g (Φ n) (c (σ n)) a i j)
        (chartGramOnE (roundPatchMetric k hk a ha) 0 i j) := by
    let B := cylinderWindow W
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hslab W)
    have hs (n : ℕ) : (B : Set (RoundLink × ℝ)) ⊆ (Φ (n+N)).source :=
      fun y hy => hN _ (by omega) ⟨hy.1,Ioo_subset_Icc_self hy.2⟩
    have hds (n : ℕ) : d '' (B : Set (RoundLink × ℝ)) ⊆ F.source (n+N) := by
      rintro _ ⟨y,hy,rfl⟩
      exact (hsrc (n+N) y).mp (hs n hy)
    let G := fun n => markedWindowMetric g (c (σ (n+N))) (hc _) (Φ (n+N)) W (hs n)
    have heq (n : ℕ) : G n = immersionInducedMetric
        ((pointedSpatialRescalings g z c hc).obj (σ (n+N))).metric
        (pointedMaps_restrict_isSmoothEmbedding F d B (n+N) (hds n)).isImmersion := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [immersionInducedMetric_inner]
      rfl
    have hconv : MetricCInfConvergenceOnCompacts G
        ((cylinderMetric (scaleMetric k hk roundLinkMetric)).restrictOpen B)
        ((cylinderMetric (scaleMetric k hk roundLinkMetric)).restrictOpen B) := by
      rw [← hiso]
      intro K hK p ε hε
      have hK' : IsCompact (d '' ((Subtype.val : B → RoundLink × ℝ) '' K)) :=
        (hK.image continuous_subtype_val).image d.continuous
      obtain ⟨n,hn⟩ := C.converges _ hK' p ε hε
      refine ⟨n,fun i hi => ?_⟩
      rw [heq i,canonicalSource_fixedDomain_sup_eq F d B (i+N) (hds i),← hcanonical]
      exact (hn (i+N) (by omega)).2
    exact markedProductGram_of_metric_window g Φ (c ∘ σ) (fun n => hc (σ n))
      hk hW N hs hconv a ha i j
  let D : MarkedRoundCylinderConvergence g :=
    { chart := Φ
      contains_slabs := fun W _ => hslab W
      scale := c ∘ σ
      scale_pos := fun n => hc (σ n)
      scale_zero := hc₀
      angle := q
      linkScale := k
      linkScale_pos := hk
      gram := hm 3 (by norm_num) }
  refine ⟨D,rfl,fun n => ?_,fun _ => rfl,fun W hW => hm W hW⟩
  change F.map n (d (q,0)) = z (σ n)
  rw [hq]
  exact F.basepoint_map n

/-- A distance identification with the round slice gives its smooth Riemannian
marking by the local Myers–Steenrod theorem, in both directions. -/
theorem exists_round_marking_of_slice_edist (L : PointedRiemannianManifold.{u} I₄)
    (s : Iio (0 : ℝ)) (e : L.M ≃ RoundCylinder)
    (he : ∀ x y, riemannianEDistOf L.metric x y = cylinderSliceEDist s (e x) (e y)) :
    ∃ d : RoundCylinder ≃ₘ⟮JP, I₄⟯ L.M,
      Diffeomorph.pullbackMetricCross L.metric d = cylinderSliceMetric s := by
  let h := cylinderSliceMetric s
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) := ⟨by simp⟩
  obtain ⟨hf,_⟩ := RicciFlow.Geometry.contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq
    (f := e) L.metric h isOpen_univ (fun x _ y _ => (he x y).symm)
  obtain ⟨hg,hmetric⟩ := RicciFlow.Geometry.contMDiffOn_and_inner_mfderiv_eq_of_riemannianEDistOf_eq
    (f := e.symm) h L.metric isOpen_univ (fun x _ y _ => by
      change _ = cylinderSliceEDist s x y
      simpa using he (e.symm x) (e.symm y))
  let d : RoundCylinder ≃ₘ⟮JP, I₄⟯ L.M := ⟨e.symm,contMDiffOn_univ.mp hg,contMDiffOn_univ.mp hf⟩
  refine ⟨d,SmoothRiemannianMetric.ext_inner ?_⟩
  intro x v w
  exact (Diffeomorph.pullbackMetricCross_inner L.metric d x v w).trans (hmetric x (mem_univ _) v w)

/-- Subsequence-wise canonical pointed convergence at the centers gives the
marked center hypothesis of spatial localization. The limiting manifolds need
only be identified by distance with the chosen round shrinking-cylinder slice. -/
theorem _root_.BryantBlueprint.MarkedCenterLimits.of_pointed_spatial_limits
    (g : SmoothRiemannianMetric I₄ M) (z : ℝ → M) (c : ℝ → ℝ) (hc : ∀ t, 0 < c t)
    (hc₀ : Tendsto c atTop (𝓝 0)) (s : Iio (0 : ℝ))
    (h : ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (L : PointedRiemannianManifold.{u} I₄)
        (F : PointedRiemannianConvergenceMaps
          (pointedSpatialRescalings g (z ∘ u) (c ∘ u) (fun n => hc (u n))) L σ)
        (C : MetricConvergenceData F),
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        ∃ e : L.M ≃ RoundCylinder,
          ∀ x y, riemannianEDistOf L.metric x y = cylinderSliceEDist s (e x) (e y)) :
    MarkedCenterLimits g z c (-4 * (s : ℝ)) := by
  have hk : 0 < -4 * (s : ℝ) := by linarith [show (s : ℝ) < 0 from s.property]
  refine ⟨hk,?_⟩
  intro u hu
  obtain ⟨σ,hσ,L,F,C,hcan,e,he⟩ := h u hu
  obtain ⟨d,hd⟩ := exists_round_marking_of_slice_edist L s e he
  exact ⟨σ,hσ,exists_marked_round_of_pointed_convergence g (z ∘ u) (c ∘ u) (fun n => hc (u n))
    (hc₀.comp (hu.comp hσ.tendsto_atTop)) L F C hcan d hk hd⟩

end BryantBlueprint.SphericalEnd
