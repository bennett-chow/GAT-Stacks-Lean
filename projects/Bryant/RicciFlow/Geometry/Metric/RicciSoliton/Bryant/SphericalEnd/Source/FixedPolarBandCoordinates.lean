/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedBandStage

/-! # The actual cylindrical marking and its Gram jets on a fixed physical polar band -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- A single sequence of strong polar-band embeddings gives genuine partial
diffeomorphisms on the whole prescribed cylinder window. On every member the
marking is exactly the original map evaluated on the logarithmic polar point. -/
theorem exists_fixed_polar_markings (g : SmoothRiemannianMetric I₄ M)
    (t : Iio (0 : ℝ)) (q : RoundLink) {A : ℝ} (hA : 3 < A)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (Φ : ℕ → roundBandOpen (-A) A → M)
    (hf : ∀ n, IsLocalDiffeomorph I₄ I₄ ∞ (Φ n)) (hi : ∀ n, Injective (Φ n))
    (hm : MetricCInfConvergenceOnCompacts
      (fun n => localPullMetric (scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g) (Φ n) (hf n))
      (roundBandMetric t (-A) A) (roundBandMetric t (-A) A)) :
    ∃ ψ : ℕ → PartialDiffeomorph Ic I₄ RoundCylinder M ∞,
      (∀ n, (ψ n).source = (cylinderWindow A : Set RoundCylinder)) ∧
      (∀ n (z : cylinderWindow A), ψ n z.val = Φ n ⟨roundPolarMap z.val, mem_image_of_mem _ z.2⟩) ∧
      ∀ (a : Euc 3 → RoundLink) (ha : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a) i j,
        MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
          (fun n => markedProductGram g (ψ n) (c n) a i j)
          (chartGramOnE (roundPatchMetric (-4 * (t : ℝ))
            (by linarith [show (t : ℝ) < 0 from t.2]) a ha) 0 i j) := by
  let e := LinearIsometryEquiv.refl ℝ (Euc 4)
  have fit : |(0 : ℝ)| + A ≤ A := by simp
  let F := markedBandCoordinate e 0 fit
  have hF := markedBandCoordinate_local e 0 fit
  have hp (z : cylinderWindow A) : (F z).val = roundPolarMap z.val := by
    change roundPolarMap (roundCylinderDiffeomorph (n := 3) e 0 z.val) = _
    congr 1
    ext
    · rfl
    · simp [roundCylinderDiffeomorph_apply]
  have hFi : Injective F := fun x y h => Subtype.ext (roundPolarMap_injective
    ((hp x).symm.trans ((congrArg Subtype.val h).trans (hp y))))
  let z₀ : cylinderWindow A := ⟨(q,0), ⟨mem_univ _, by constructor <;> linarith⟩⟩
  let : Nonempty (cylinderWindow A) := ⟨z₀⟩
  let i := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph Ic (cylinderWindow A) ⟨z₀⟩
  let ψ (n : ℕ) := i.symm.trans (partialDiffeomorphOfInjectiveLocalDiffeomorph (Φ n ∘ F)
    (isLocalDiffeomorph_comp (hf n) hF) ((hi n).comp hFi))
  have hsrc (n : ℕ) : (ψ n).source = (cylinderWindow A : Set RoundCylinder) := by
    ext z
    change (z ∈ i.target ∧ i.symm z ∈ univ) ↔ _
    simp only [i, DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target,
      mem_univ, and_true]
  have happ (n : ℕ) (z : cylinderWindow A) : ψ n z.val = Φ n (F z) := by
    change Φ n (F (i.symm z.val)) = _
    rw [show i.symm z.val = z from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply Ic _ _ z.2]
  refine ⟨ψ, hsrc, fun n z => (happ n z).trans (congrArg (Φ n) (Subtype.ext (hp z))), ?_⟩
  intro a ha u v
  have hpos : 0 < -4 * (t : ℝ) := by linarith [show (t : ℝ) < 0 from t.2]
  have hwin : (cylinderWindow 3 : Set RoundCylinder) ⊆ cylinderWindow A := fun z hz =>
    ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hs n : (cylinderWindow 3 : Set RoundCylinder) ⊆ (ψ (n + 0)).source := by
    rw [hsrc]
    exact hwin
  apply markedProductGram_of_metric_window g ψ c hc hpos (by norm_num) 0 hs _ a ha u v
  have fit' : |(0 : ℝ)| + 3 ≤ A := by simpa using hA.le
  let T := markedBandCoordinate e 0 fit'
  have hT := markedBandCoordinate_local e 0 fit'
  have hcoord (n : ℕ) : (fun z : cylinderWindow 3 => ψ n z.val) = Φ n ∘ T :=
    funext fun z => happ n ⟨z.val, hwin z.2⟩
  have heq (n : ℕ) : markedWindowMetric g (c n) (hc n) (ψ n) 3 (hs n) =
      localPullMetric (localPullMetric (scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g)
        (Φ n) (hf n)) T hT := by
    unfold markedWindowMetric
    rw [localPullMetric_comp _ (Φ n) T (hf n) hT (isLocalDiffeomorph_comp (hf n) hT)]
    congr 1
    exact hcoord n
  intro ref refWindow L hL p ε hε
  obtain ⟨N, hN⟩ := hm (T '' L) (hL.image hT.contMDiff.continuous) p (ε/2) (by positivity)
  refine ⟨N, fun n hn => (metricDerivNormSupOn_le_of_forall _ _ _ _ _
    (ε/2) (by positivity) ?_).trans_lt (half_lt_self hε)⟩
  intro j hj z hz
  change metricDerivNorm j (markedWindowMetric g (c n) (hc n) (ψ n) 3 (hs n))
    refWindow refWindow z ≤ ε / 2
  rw [heq n]
  exact (metricDerivNorm_markedBandCoordinate e 0 fit' t _ j z).le.trans
    ((derivNorm_le_sup (hL.image hT.contMDiff.continuous) hj _ _ _ (mem_image_of_mem T hz)).trans
      (hN n hn).le)

end BryantBlueprint.SphericalEnd
