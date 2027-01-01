/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Geometry.Geodesic.RadialPath
import RicciFlow.Geometry.Metric.ExplicitPathLength

/-!
# Compact closed ordinary cylinders and approximation from smaller scales
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff
namespace RicciFlow.Bamler.Transport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
/-- Closed ordinary cylinders with spatial scale rho and parabolic time scale rho squared,
always intersected with the given ambient slab. -/
def closedScaledOrdinaryCylinder {a b : ℝ}
    (g : SmoothRiemannianMetric I M) (p : SlabPoint M a b) (R U V ρ : ℝ) :
    Set (SlabPoint M a b) :=
  {q | p.2.1-U*ρ^2 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1+V*ρ^2 ∧
    riemannianEDistOf g p.1 q.1 ≤ ENNReal.ofReal (R*ρ)}
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The closed cylinder family has compact graph over a compact scale interval. -/
theorem isCompact_closedScaledOrdinaryCylinder_graph {a b : ℝ}
    (g : SmoothRiemannianMetric I M) (p : SlabPoint M a b) (R U V : ℝ) :
    IsCompact {z : ℝ × SlabPoint M a b | z.1 ∈ Icc (0:ℝ) 1 ∧
      z.2 ∈ closedScaledOrdinaryCylinder g p R U V z.1} := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hc : IsClosed {z : ℝ × SlabPoint M a b |
      z.2 ∈ closedScaledOrdinaryCylinder g p R U V z.1} := by
    change IsClosed ({z : ℝ × SlabPoint M a b | p.2.1-U*z.1^2 ≤ z.2.2.1} ∩
      ({z | z.2.2.1 ≤ p.2.1+V*z.1^2} ∩
       {z | riemannianEDistOf g p.1 z.2.1 ≤ ENNReal.ofReal (R*z.1)}))
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · apply IsClosed.inter
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_le ((continuous_riemannianEDistOf g p.1).comp (by fun_prop))
          (ENNReal.continuous_ofReal.comp (by fun_prop))
  have hc' := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_univ (X := SlabPoint M a b)) |>.inter_right hc
  convert hc' using 1
  ext z
  simp only [mem_inter_iff,mem_prod,mem_ofPred_eq,mem_univ,and_true]
/-- Every positive closed cylinder is approximated from strictly smaller scales,
including either or both zero time durations and clipped ambient endpoints. -/
theorem closedScaledOrdinaryCylinder_subset_closure_smaller {a b : ℝ}
    (g : SmoothRiemannianMetric I M) (p : SlabPoint M a b) {R U V ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) :
    closedScaledOrdinaryCylinder g p R U V ρ ⊆
      closure (⋃ σ ∈ Ioo (0:ℝ) ρ, closedScaledOrdinaryCylinder g p R U V σ) := by
  intro q hq
  obtain ⟨γ,hγ,_,hγ1,hγbound⟩ := exists_radial_path_of_finite_edist g p.1 q.1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2.2)
  let s : ℝ → ℝ := fun η => p.2.1+η^2*(q.2.1-p.2.1)
  let z : ℝ → SlabPoint M a b := fun η =>
    (γ η,Set.projIcc a b (p.2.2.1.trans p.2.2.2) (s η))
  have hz : Continuous z := hγ.prodMk (continuous_projIcc.comp (by dsimp only [s]; fun_prop))
  have hz1 : z 1 = q := by
    have hs1 : s 1 = q.2.1 := by dsimp only [s]; ring
    dsimp only [z]
    rw [hγ1,hs1,Set.projIcc_of_mem _ q.2.2]
  rw [←hz1]
  apply hz.continuousWithinAt.mem_closure (s := Ioo (0:ℝ) 1)
    (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; exact ⟨by norm_num,le_rfl⟩)
  intro η hη
  have hηsq : η^2 ≤ 1 := by nlinarith [hη.1,hη.2]
  have hst : s η ∈ Icc a b := by
    dsimp only [s]
    constructor
    · have h1 := mul_nonneg (sub_nonneg.mpr hηsq) (p.2.2.1 |> sub_nonneg.mpr)
      have h2 := mul_nonneg (sq_nonneg η) (q.2.2.1 |> sub_nonneg.mpr)
      nlinarith
    · have h1 := mul_nonneg (sub_nonneg.mpr hηsq) (p.2.2.2 |> sub_nonneg.mpr)
      have h2 := mul_nonneg (sq_nonneg η) (q.2.2.2 |> sub_nonneg.mpr)
      nlinarith
  refine mem_iUnion.mpr ⟨η*ρ,mem_iUnion.mpr ⟨⟨mul_pos hη.1 hρ,?_⟩,?_⟩⟩
  · nlinarith [mul_pos (sub_pos.mpr hη.2) hρ]
  · change p.2.1-U*(η*ρ)^2 ≤ (Set.projIcc a b (p.2.2.1.trans p.2.2.2) (s η)).1 ∧
      (Set.projIcc a b (p.2.2.1.trans p.2.2.2) (s η)).1 ≤ p.2.1+V*(η*ρ)^2 ∧
      riemannianEDistOf g p.1 (γ η) ≤ ENNReal.ofReal (R*(η*ρ))
    rw [Set.projIcc_of_mem _ hst]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · have h := mul_le_mul_of_nonneg_left hq.1 (sq_nonneg η)
      dsimp only [s]; nlinarith
    · have h := mul_le_mul_of_nonneg_left hq.2.1 (sq_nonneg η)
      dsimp only [s]; nlinarith
    · have hqr : (riemannianEDistOf g p.1 q.1).toReal ≤ R*ρ :=
        (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2.2)
          ENNReal.ofReal_ne_top).mpr hq.2.2
          |>.trans_eq (ENNReal.toReal_ofReal (mul_pos hR hρ).le)
      apply (hγbound η ⟨hη.1.le,hη.2.le⟩).trans
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_left hqr hη.1.le]
end RicciFlow.Bamler.Transport
