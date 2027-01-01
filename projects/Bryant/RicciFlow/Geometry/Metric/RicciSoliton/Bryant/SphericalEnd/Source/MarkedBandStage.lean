/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandWindowMap
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph

/-! # One expanding, exactly centered original steady chart with explicit jet bounds -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- A finite order, finite radius chart centered at the original manifold point.
Every smaller fixed cylinder has the same control of its intrinsic metric jets. -/
structure MarkedBandStage (g : SmoothRiemannianMetric I₄ M) (x : M) (c : ℝ) (hc : 0 < c)
    (t : Iio (0 : ℝ)) (q : RoundLink) (n : ℕ) where
  chart : PartialDiffeomorph Ic I₄ RoundCylinder M ∞
  source : chart.source = (cylinderWindow ((n : ℝ) + 1) : Set RoundCylinder)
  center : chart (q,0) = x
  jets : ∀ W : ℝ, W ≤ (n : ℝ) + 1 →
    ∀ hW : (cylinderWindow W : Set RoundCylinder) ⊆ chart.source, ∀ j ≤ n, ∀ z : cylinderWindow W,
    let L := (cylinderSliceMetric t).restrictOpen (cylinderWindow W)
    metricDerivNorm j (markedWindowMetric g c hc chart W hW) L L z ≤ 1 / ((n : ℝ) + 1)


/-- Recenter one accurate polar sheet by its exact marked preimage. A larger
compact polar sub-band controls the derivatives on every smaller source window. -/
theorem nonempty_markedBandStage_of_polar (g : SmoothRiemannianMetric I₄ M) (x : M)
    (c : ℝ) (hc : 0 < c) (t : Iio (0 : ℝ)) (q : RoundLink) (n : ℕ) {A b : ℝ}
    (hfit : b + ((n : ℝ) + 1) < A) (Φ : roundBandOpen (-A) A → M)
    (hf : IsLocalDiffeomorph I₄ I₄ ∞ Φ) (hi : Injective Φ)
    (y : roundBandOpen (-A) A) (hy : y.val ∈ roundBandOpen (-b) b) (hx : Φ y = x)
    (hjet : ∀ j ≤ n, ∀ z : roundBandOpen (-A) A,
      z.val ∈ roundPolarMap '' ((univ : Set RoundLink) ×ˢ
        Icc (-(b + ((n : ℝ) + 1))) (b + ((n : ℝ) + 1))) →
      metricDerivNorm j (localPullMetric (scaleMetric (c ^ 2) (sq_pos_of_pos hc) g) Φ hf)
        (roundBandMetric t (-A) A) (roundBandMetric t (-A) A) z ≤ 1 / ((n : ℝ) + 1)) :
    Nonempty (MarkedBandStage g x c hc t q n) := by
  obtain ⟨w,hw,hwy⟩ := hy
  obtain ⟨e,_,he⟩ := exists_sphereDiffeo_det_one (n := 3) (by decide) q w.1
  let R : ℝ := (n : ℝ) + 1
  have ha : |w.2| < b := abs_lt.mpr hw.2
  have hfit₀ : |w.2| + R ≤ A := by dsimp [R]; linarith
  let f := Φ ∘ markedBandCoordinate e w.2 hfit₀
  have hs := isLocalDiffeomorph_comp hf (markedBandCoordinate_local e w.2 hfit₀)
  have hi' : Injective f := by
    intro z z' h
    exact Subtype.ext ((roundCylinderDiffeomorph (n := 3) e w.2).injective
      (roundPolarMap_injective (congrArg Subtype.val (hi h))))
  have hr : 0 < R := by dsimp [R]; positivity
  let z₀ : cylinderWindow R := ⟨(q,0),⟨mem_univ _,neg_lt_zero.mpr hr,hr⟩⟩
  let : Nonempty (cylinderWindow R) := ⟨z₀⟩
  let i := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph Ic (cylinderWindow R) ⟨z₀⟩
  let d := i.symm.trans (partialDiffeomorphOfInjectiveLocalDiffeomorph f hs hi')
  have hsrc : d.source = (cylinderWindow R : Set RoundCylinder) := by
    ext z
    change (z ∈ i.target ∧ i.symm z ∈ univ) ↔ _
    simp only [i,DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target,
      mem_univ, and_true]
  have happ (z : cylinderWindow R) : d z.val = f z := by
    change f (i.symm z.val) = f z
    rw [show i.symm z.val = z from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply Ic _ _ z.2]
  refine ⟨⟨d,hsrc,?_,?_⟩⟩
  · refine (happ z₀).trans ((congrArg Φ ?_).trans hx)
    apply Subtype.ext
    change roundPolarMap (roundCylinderDiffeomorph (n := 3) e w.2 (q,0)) = y.val
    simpa only [roundCylinderDiffeomorph_apply,he,add_zero,Prod.eta] using hwy
  · intro W hW hsub j hj z
    let hfit' : |w.2|+W ≤ A := by dsimp [R] at hfit₀; linarith
    let T := markedBandCoordinate e w.2 hfit'
    have hT := markedBandCoordinate_local e w.2 hfit'
    have hcoord : (fun z : cylinderWindow W => d z.val) = Φ ∘ T := by
      funext z
      have hz : z.val ∈ cylinderWindow R :=
        ⟨mem_univ _,by linarith [z.2.2.1],by linarith [z.2.2.2]⟩
      exact happ ⟨z.val,hz⟩
    let G := scaleMetric (c ^ 2) (sq_pos_of_pos hc) g
    have hmetric : markedWindowMetric g c hc d W hsub = localPullMetric (localPullMetric G Φ hf)
        T hT := by
      unfold markedWindowMetric
      rw [localPullMetric_comp G Φ T hf hT (isLocalDiffeomorph_comp hf hT)]
      congr 1
    dsimp only
    rw [hmetric,metricDerivNorm_markedBandCoordinate e w.2 hfit' t]
    apply hjet j hj
    refine ⟨roundCylinderDiffeomorph (n := 3) e w.2 z.val,⟨mem_univ _,?_⟩,rfl⟩
    rw [roundCylinderDiffeomorph_apply]
    exact ⟨by linarith [hw.2.1,z.2.2.1],by linarith [hw.2.2,z.2.2.2]⟩

end BryantBlueprint.SphericalEnd
