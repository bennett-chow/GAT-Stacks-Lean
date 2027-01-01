/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Intrinsic point selection using the actual original curvature radius

This is the radius-selection part of Bamler III arXiv:2009.03243v2,
`Cl_r_pp_point_picking` in `RF-30-arxiv-2.tex`, Section 17. The comparison
ball is centered at the SELECTED point, as in the iteration and in
`Lem_improve_rrm_10`. A uniform positive radius comes from the original
closed source, even when the supplied intrinsic manifold is noncompact.
No fiber, potential oscillation estimate, or slicing theorem is constructed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Regularity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {F G Fiber : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Fiber] [ChartedSpace G Fiber] [IsManifold J ∞ Fiber]

/-- Select on the supplied intrinsic manifold (in particular, on an actual
smooth fiber) while measuring curvature radius on the FULL original source.
The selected radius does not increase, and all points in its intrinsic
D-radius ball have at least half that radius. No compactness of the intrinsic
manifold or continuity of its radius pullback is required. -/
theorem exists_intrinsic_curvature_radius_half_selection
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.carrier) (gFiber : SmoothRiemannianMetric J Fiber) (ι : Fiber → M)
    (p : Fiber) {A : ℝ} (hA : 0 < A) (hf : curvatureRadius S (ι p) t ≠ ⊤) :
    ∃ q : Fiber,
      riemannianEDistOf gFiber p q <
        ENNReal.ofReal (2 * A * (curvatureRadius S (ι p) t).toReal) ∧
      0 < curvatureRadius S (ι q) t ∧
      curvatureRadius S (ι q) t ≤ curvatureRadius S (ι p) t ∧
      ∀ z : Fiber, riemannianEDistOf gFiber q z <
          ENNReal.ofReal (A * (curvatureRadius S (ι q) t).toReal) →
        ENNReal.ofReal ((curvatureRadius S (ι q) t).toReal / 2) ≤
          curvatureRadius S (ι z) t := by
  let R : Fiber → ℝ≥0∞ := fun z => curvatureRadius S (ι z) t
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_curvatureRadius S hS
    (isCompact_singleton (x := t)) (by simpa only [singleton_subset_iff] using ht)
  have hR (z : Fiber) : ENNReal.ofReal δ ≤ R z := (hbound t (mem_singleton t) (ι z)).le_radius
  let r₀ := (R p).toReal
  have hr₀ : 0 < r₀ := hδ.trans_le ((ENNReal.ofReal_le_iff_le_toReal hf).mp (hR p))
  let B (r : ℝ) := 2 * A * (r₀ - r)
  let P : Set Fiber := {z | R z ≠ ⊤ ∧ (R z).toReal ≤ r₀ ∧
    riemannianEDistOf gFiber p z ≤ ENNReal.ofReal (B (R z).toReal)}
  have hp : p ∈ P := by
    refine ⟨hf, le_rfl, ?_⟩
    simp only [riemannianEDistOf_self, B, r₀, sub_self, mul_zero, ENNReal.ofReal_zero, le_refl]
  let V : Set ℝ := (fun z => (R z).toReal) '' P
  have hV : V.Nonempty := ⟨r₀, p, hp, rfl⟩
  have hlow : ∀ r ∈ V, δ ≤ r := by
    rintro r ⟨z, hz, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hz.1).mp (hR z)
  have hinf : 0 < sInf V := hδ.trans_le (le_csInf hV hlow)
  obtain ⟨r, ⟨q, hq, rfl⟩, hqinf⟩ := exists_lt_of_csInf_lt hV
    (show sInf V < 2 * sInf V by linarith)
  have hqpos : 0 < (R q).toReal := hδ.trans_le
    ((ENNReal.ofReal_le_iff_le_toReal hq.1).mp (hR q))
  have hqr : R q ≤ R p := (ENNReal.toReal_le_toReal hq.1 hf).mp hq.2.1
  have houter : riemannianEDistOf gFiber p q < ENNReal.ofReal (2 * A * r₀) := by
    apply hq.2.2.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * A * r₀)).mpr
    dsimp only [B]
    nlinarith only [mul_pos hA hqpos]
  refine ⟨q, houter, (ENNReal.ofReal_pos.mpr hδ).trans_le (hR q), hqr, ?_⟩
  intro z hz
  by_contra hbad
  have hlt : R z < ENNReal.ofReal ((R q).toReal / 2) := lt_of_not_ge hbad
  have hzf : R z ≠ ⊤ := ne_top_of_lt hlt
  have hzr : (R z).toReal < (R q).toReal / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hzf).mp hlt
  have hzpos : 0 < (R z).toReal := hδ.trans_le
    ((ENNReal.ofReal_le_iff_le_toReal hzf).mp (hR z))
  have hzle : (R z).toReal ≤ r₀ := by linarith only [hzr, hq.2.1, hqpos]
  have hBq : 0 ≤ B (R q).toReal := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hq.2.1)
  have hsum : B (R q).toReal + A * (R q).toReal ≤ B (R z).toReal := by
    dsimp only [B]
    nlinarith only [mul_lt_mul_of_pos_left hzr hA]
  have hzP : z ∈ P := by
    refine ⟨hzf, hzle, ?_⟩
    calc
      riemannianEDistOf gFiber p z ≤
          riemannianEDistOf gFiber p q + riemannianEDistOf gFiber q z :=
        riemannianEDistOf_triangle gFiber p q z
      _ ≤ ENNReal.ofReal (B (R q).toReal) + ENNReal.ofReal (A * (R q).toReal) :=
        add_le_add hq.2.2 hz.le
      _ = ENNReal.ofReal (B (R q).toReal + A * (R q).toReal) :=
        (ENNReal.ofReal_add hBq (mul_nonneg hA.le hqpos.le)).symm
      _ ≤ ENNReal.ofReal (B (R z).toReal) := ENNReal.ofReal_le_ofReal hsum
  have hzinf : sInf V ≤ (R z).toReal := csInf_le ⟨δ, hlow⟩ ⟨z, hzP, rfl⟩
  linarith only [hzr, hzinf, hqinf]

end RicciFlow.Bamler.Regularity
