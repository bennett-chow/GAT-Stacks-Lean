/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ClassWidth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BackgroundBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Compact

/-!
# Which two-spheres of loops have positive disk width?

A family of constant loops can move its base point. Excluding precisely these
classes gives a common positive lower bound for a fixed closed three-manifold
with a fixed smooth metric. We start a short flow and work strictly inside it.
-/

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

namespace RicciFlow.Poincare.WidthGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

-- BEGIN READER width_constant_loops
/-- The centre of a constant loop may depend on the sphere parameter. -/
theorem width_constant_loops (g : SmoothRiemannianMetric I M) (f : C(Sphere 2, M)) :
    classWidth g (FreeHomotopyClass.mk (constantContractibleLoops.comp f)) = 0 := by
  obtain ⟨_, ⟨e⟩⟩ := smoothLoopEmbedding_exists (I := I) (Q := M)
  obtain ⟨S, h, _, hfix⟩ :=
    exists_regular_contractible_representative e (constantContractibleLoops.comp f)
  have hs (z : Sphere 2) : S z = constantContractibleRegularLoop (I := I) (f z) := by
    apply Subtype.ext
    apply RegularLoop.toContinuousLoop_injective
    have hz := hfix z (f z) rfl 1
    rw [h.apply_one] at hz
    exact congrArg Subtype.val hz
  have heq : contractibleRegularLoopInclusion.comp S = constantContractibleLoops.comp f := by
    ext z : 1
    rw [ContinuousMap.comp_apply, hs]
    rfl
  refine le_antisymm ?_ (classWidth_nonneg g _)
  refine (classWidth_le_familyMaximum g _ ⟨S, congrArg FreeHomotopyClass.mk heq⟩).trans ?_
  obtain ⟨z, hz⟩ := familyMaximum_attained g S
  exact (hz.trans ((congrArg (regularLeastArea g) (hs z)).trans
    (regularLeastArea_constant g (f z)))).le
-- END READER width_constant_loops

-- BEGIN READER uniform_width_lower
/-- One positive area works simultaneously for all essential classes. -/
theorem uniform_width_lower (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : FreeContractibleSphereClass M,
      IsEssentialFamilyClass ξ → c ≤ classWidth g ξ := by
  by_cases hex : ∃ ξ : FreeContractibleSphereClass M, IsEssentialFamilyClass ξ
  swap
  · exact ⟨1, one_pos, fun ξ hξ ↦ (hex ⟨ξ, hξ⟩).elim⟩
  obtain ⟨ξ₀, hξ₀⟩ := hex
  obtain ⟨d, hd, Q, hzero, _⟩ := exists_completeBoundedCurvatureSolutionOn_of_compact g
  let D := RealTimeInterval.closedOpen 0 d hd
  let G := Q.solution.base.metric
  let z : D.carrier := ⟨0, le_rfl, hd⟩
  have near := eventually_uniform_relative_metric_bound D G Q.isSolution.smoothMetric z
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp near
  obtain ⟨s, hs, hsmall⟩ := exists_between (lt_min hd hδ)
  obtain ⟨hsd, hsδ⟩ := lt_min_iff.mp hsmall
  let p : D.carrier := ⟨s, hs.le, hsd⟩
  have hdist : dist p z < δ := by
    change dist s 0 < δ
    rwa [Real.dist_eq, sub_zero, abs_of_pos hs]
  have hquad := hnear hdist
  obtain ⟨v, hsv, hv⟩ := exists_between hsd
  have hreg : Icc s v ⊆ D.regular :=
    fun _ ht ↦ ⟨hs.trans_le ht.1, ht.2.trans_lt hv⟩
  obtain ⟨B, hB, _⟩ :=
    CurveShortening.rfs_csf_background Q.solution Q.isSolution hsv hreg
  have loss (ξ : FreeContractibleSphereClass M) (hξ : IsEssentialFamilyClass ξ) :=
    (rfs_smooth_class_width B hdim ξ hξ).2.2 s ⟨le_rfl, hsv.le⟩ v ⟨hsv, le_rfl⟩
  refine ⟨_, div_pos (loss ξ₀ hξ₀).1 (by norm_num : (0 : ℝ) < 3 / 2), ?_⟩
  intro ξ hξ
  have hbound := (loss ξ hξ).2
  have hcomp := classWidth_relative_metric_bound (G 0) (G s) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hquad ξ
  have hinit : G 0 = g := hzero
  rw [hinit] at hcomp
  have hslice : B.family.metric s = G s := by rw [hB]
  rw [hslice] at hbound
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)).mpr
  linarith [(abs_le.mp hcomp).2]
-- END READER uniform_width_lower

-- BEGIN READER width_pos_iff
/-- The obstruction is deformation to a sphere of constant loops. -/
theorem width_pos_iff (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (ξ : FreeContractibleSphereClass M) :
    0 < classWidth g ξ ↔ IsEssentialFamilyClass ξ := by
  constructor
  · intro h f hf
    rw [← hf, width_constant_loops] at h
    exact lt_irrefl _ h
  · intro hξ
    obtain ⟨_, hc, h⟩ := uniform_width_lower g hdim
    exact hc.trans_le (h ξ hξ)
-- END READER width_pos_iff

-- BEGIN READER long_near_maximum
/-- Even the loops within a factor two of the largest filling area have
a common positive lower length bound, independent of class and family. -/
theorem long_near_maximum (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ : FreeContractibleSphereClass M, IsEssentialFamilyClass ξ →
      ∀ (Γ : RegularRepresentative (I := I) ξ) (z : Sphere 2),
        familyMaximum g Γ.1 / 2 ≤ regularLeastArea g (Γ.1 z) →
          r ≤ loopLength g (Γ.1 z).1.toContinuousLoop := by
  obtain ⟨c, hc, lower⟩ := uniform_width_lower g hdim
  obtain ⟨σ, K, hσ, hK, _, cone⟩ := rfs_essential_short_family g
  obtain ⟨r, hr, hsmall⟩ :=
    exists_between (lt_min hσ (lt_min one_pos (div_pos (half_pos hc) (by positivity : 0 < K + 1))))
  obtain ⟨hrσ, h⟩ := lt_min_iff.mp hsmall
  obtain ⟨hr1, hrK⟩ := lt_min_iff.mp h
  have ht : K * r ^ 2 < c / 2 := by
    calc
      K * r ^ 2 ≤ K * r := mul_le_mul_of_nonneg_left (by nlinarith) hK
      _ ≤ r * (K + 1) := by linarith
      _ < c / 2 := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hrK
  refine ⟨r, hr, ?_⟩
  intro ξ hξ Γ z hz
  by_contra! hshort
  have harea := cone (Γ.1 z) r hr hrσ.le hshort
  have hmax := (lower ξ hξ).trans (classWidth_le_familyMaximum g ξ Γ)
  linarith
-- END READER long_near_maximum

end RicciFlow.Poincare.WidthGap
