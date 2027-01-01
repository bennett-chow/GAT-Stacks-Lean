/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedIntrinsicWindows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCylinderContinuation
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # Bounded ambient images of fixed compact subsets of the initial cylinder -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : ConnectedSpace RoundLink := Subtype.connectedSpace
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
private local instance : NeZero (Module.finrank ℝ (Euc 3 × ℝ)) := ⟨by simp [Euc]⟩
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- The actual metric pulled back on a single fixed marked window. -/
def cylinderChartMetric (g : SmoothRiemannianMetric I₄ M)
    (Φ : PartialDiffeomorph J I₄ RoundCylinder M ∞) (U : TopologicalSpace.Opens RoundCylinder)
    (hU : (U : Set RoundCylinder) ⊆ Φ.source) : SmoothRiemannianMetric J U :=
  localPullMetric g ((Φ : RoundCylinder → M) ∘ (Subtype.val : U → RoundCylinder)) (fun x =>
    IsLocalDiffeomorphAt.comp (K := I₄) (M := U) (N := RoundCylinder) (P := M)
      (isLocalDiffeomorph_subtype_val U x) (Φ.isLocalDiffeomorphAt J I₄ ∞ (hU x.2)))

/-- Pointing plus local smooth convergence on a fixed domain bounds the
distance of every compact set from the physical basepoint, in the ambient
metric of the entire manifold. -/
theorem compact_images_of_round_initial_windows (g : ℕ → SmoothRiemannianMetric I₄ M)
    (Φ : ℕ → PartialDiffeomorph J I₄ RoundCylinder M ∞)
    (p : ℕ → M) (o : RoundCylinder) (hpoint : ∀ n, Φ n o = p n)
    (R : SmoothRiemannianMetric J RoundCylinder)
    (hc : DifferentialGeometry.RiemannianMetricComplete R)
    (hwin : ∀ k : ℕ, let U := cylinderWindow ((k : ℝ) + 1)
      ∃ N : ℕ, ∃ hU : ∀ i, (U : Set RoundCylinder) ⊆ (Φ (i+N)).source,
        MetricCInfConvergenceOnCompacts
          (fun i => cylinderChartMetric (g (i+N)) (Φ (i+N)) U (hU i)) (R.restrictOpen U)
          (R.restrictOpen U)) (K : Set RoundCylinder) (hK : IsCompact K) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ y ∈ K,
      Φ n y ∈ riemannianClosedBallOf (g n) (p n) D := by
  have hcont : Continuous (fun x => (riemannianEDistOf R o x).toReal) :=
    continuous_iff_continuousAt.mpr (fun x => (ENNReal.continuousAt_toReal
      (riemannianEDistOf_ne_top R o x)).comp
      (Riemannian.continuous_riemannianEDist R o).continuousAt)
  obtain ⟨r₀,hkr⟩ := hK.bddAbove_image hcont.continuousOn
  let r := max r₀ 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right ..)
  let L := riemannianClosedBallOf R o (r+1)
  have hL : IsCompact L := hc.closedEBall_isCompact _ _
  obtain ⟨T,hT⟩ := hL.bddAbove_image (continuous_snd.norm.continuousOn)
  obtain ⟨k,hk⟩ := exists_nat_gt T
  let U := cylinderWindow ((k:ℝ)+1)
  have hLU : L ⊆ U := by
    intro y hy
    have h := hT (mem_image_of_mem _ hy)
    change |y.2| ≤ T at h
    exact ⟨mem_univ _,by constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]⟩
  obtain ⟨N,hdom,hlim⟩ := hwin k
  let K' : Set U := Subtype.val ⁻¹' L
  have hK' : IsCompact K' := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' K' = L := by
      ext x
      exact ⟨fun ⟨z,hz,he⟩ => he ▸ hz,fun hx => ⟨⟨x,hLU hx⟩,hx,rfl⟩⟩
    rwa [he]
  have hctrl := hlim.eventually_quadratic_bounds hK' (show 0 < (1 : ℝ) by norm_num)
  refine ⟨2*r,by positivity,?_⟩
  rw [eventually_atTop] at hctrl ⊢
  obtain ⟨n₀,hn₀⟩ := hctrl
  refine ⟨n₀ + N, fun n hn y hy => ?_⟩
  let i := n-N
  have hi : n = i+N := by dsimp [i]; omega
  have hh := hn₀ i (by dsimp [i]; omega)
  have hd : riemannianEDistOf R o y ≤ ENNReal.ofReal r := by
    have hv := (hkr (mem_image_of_mem _ hy)).trans (le_max_left r₀ 1)
    exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top R o y)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hv)
  rw [hi,← hpoint]
  have hcmp := edistOf_map_le_of_metric_upper_on_ball R (g (i+N)) (Φ (i+N)) o y
    (show 0 < r+1 by linarith) (show 0 < (2:ℝ) by norm_num) (hLU.trans (hdom i))
    (fun x hx v => ?_)
    (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr (lt_add_one r)))
  · exact (hcmp.trans (mul_le_mul_right hd _)).trans_eq
      (ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)).symm
  · let z : U := ⟨x,hLU hx⟩
    have hv := (hh z hx v).2
    have he := mfderiv_comp_apply z
      (((Φ (i+N)).isLocalDiffeomorphAt J I₄ ∞ (hdom i z.2)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val U z).mdifferentiableAt (by simp)) v
    have he' : mfderiv J I₄ ((Φ (i+N)) ∘ (Subtype.val : U → RoundCylinder)) z v =
        mfderiv J I₄ (Φ (i+N)) x v := he.trans (congrArg (mfderiv J I₄ (Φ (i+N)) x)
          (mfderiv_subtype_val_apply (I := J) U z v))
    change (g (i+N)).inner _ (mfderiv J I₄ ((Φ (i+N)) ∘ Subtype.val) z v)
      (mfderiv J I₄ ((Φ (i+N)) ∘ Subtype.val) z v) ≤ (1+1)*(R.inner x v v) at hv
    rw [he'] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (metric_inner_self_nonneg R _ _))

end BryantBlueprint.SphericalEnd
