/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.GoodQuotientScale
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform

/-! Connected original collars at a uniformly positive scale in a prescribed small ball. -/
noncomputable section
open Set Manifold MeasureTheory Metric Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Geometry.Curvature
  Integral.Measure Tensor0SBundle
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩

/-- A closed polar band is connected, including for varying nontrivial deck groups. -/
theorem isPreconnected_roundShell (Q : RoundSphereQuotient V₄ 3) {a b : ℝ} (ha : 0 < a) :
    IsPreconnected (roundShell Q a b) := by
  let : PreconnectedSpace (sphere (0:V₄) 1) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ _)
  let : PreconnectedSpace Q.Q := preconnectedSpace_iff_univ.mpr
    (Q.proj_surjective.range_eq ▸ isPreconnected_range Q.proj_smooth.continuous)
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f (t : Icc a b × Q.Q) : positiveRadius × Q.Q := (⟨t.1.val,ha.trans_le t.1.property.1⟩,t.2)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
    continuous_snd
  have he : range f = roundShell Q a b := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact t.1.property
    · intro hz
      exact ⟨(⟨z.1.val,hz⟩,z.2),rfl⟩
  exact he ▸ isPreconnected_range hf

variable {M : Type} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]

/-- A connected set in the original punctured ball contains the entire middle annulus
and stays in a fixed enlarged annulus at the same physical scale. -/
theorem exists_connected_collar_of_scaled_mark {Q : RoundSphereQuotient V₄ 3}
    (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) {s : ℝ} (hs : 0 < s)
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    (H : IsMarkedRoundShellApproximation Q
      (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g) p (1 / 2) 2 (1 / 16) e) :
    let d (y : M) := (riemannianEDistOf g y p).toReal
    ∃ K : Set M, IsConnected K ∧ {y | 7 * s / 8 ≤ d y ∧ d y ≤ 9 * s / 8} ⊆ K ∧
      K ⊆ {y | s / 4 ≤ d y ∧ d y ≤ 3 * s} := by
  let d (y : M) := (riemannianEDistOf g y p).toReal
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  have hd (y : M) : (riemannianEDistOf G y p).toReal = d y / s := by
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_pos.mpr hs).le,div_eq_inv_mul]
  let T := roundShell Q (1 / 2) 2
  refine ⟨e '' T,⟨(roundShell_nonempty Q (by norm_num : (0:ℝ)<1/2) (by norm_num)).image _,
    (isPreconnected_roundShell Q (by norm_num : (0 : ℝ)<1 / 2)).image _
    (e.contMDiffOn_toFun.continuousOn.mono H.source)⟩,?_,?_⟩
  · intro x hx
    have h₁ : 7 / 8 ≤ d x / s := (le_div_iff₀ hs).mpr (by linarith [hx.1])
    have h₂ : d x / s ≤ 9 / 8 := (div_le_iff₀ hs).mpr (by linarith [hx.2])
    obtain ⟨hE,hx'⟩ := H.capture x (by rw [hd]; linarith) (by rw [hd]; linarith)
    rw [hd] at hx'
    exact ⟨e.symm x,⟨by linarith [(abs_lt.mp hx').1],by linarith [(abs_lt.mp hx').2]⟩,
      e.right_inv hE⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hh := H.forward z hz
    rw [hd] at hh
    have h₁ : 1 / 4 ≤ d (e z) / s := by linarith [(abs_lt.mp hh).1,hz.1]
    have h₂ : d (e z) / s ≤ 3 := by linarith [(abs_lt.mp hh).2,hz.2]
    exact ⟨by linarith [(le_div_iff₀ hs).mp h₁],(div_le_iff₀ hs).mp h₂⟩

end DifferentialGeometry.FourManifold
