/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.Neighborhoods

/-!
# Positive scale selection in actual transport neighborhoods

A uniform positive lower bound rules out a smaller bad scale. The proof uses
an approximate infimum and a shrinking-radius containment invariant; no
continuity or attainment of the radius function is required. Infinite radius
values remain allowed at comparison points. The kernel is explicit throughout.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold
open scoped Topology ENNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Transport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [I.Boundaryless]

/-- Positive scale selection inside an actual backward transport ball. -/
theorem exists_transport_scale_selection
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun u => (g u).inner x v v) t)
    (R : SlabPoint M a b → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ q, ENNReal.ofReal δ ≤ R q) (p : SlabPoint M a b)
    {A : ℝ} (hA : 0 < A) (hf : R p ≠ ⊤)
    (ha : a ≤ p.2.1 - (2 * A * (R p).toReal) ^ 2) :
    ∃ q ∈ transportBackwardBall g K hK p (2 * A * (R p).toReal),
      0 < R q ∧ R q ≤ R p ∧
      ∀ z ∈ transportBackwardBall g K hK q (A * (R q).toReal),
        ENNReal.ofReal ((R q).toReal / 10) ≤ R z := by
  let r₀ := (R p).toReal
  let L := 2 * A * r₀
  let B : ℝ → ℝ := fun r => L - (3 / 2) * A * r
  have hr₀ : 0 < r₀ := hδ.trans_le ((ENNReal.ofReal_le_iff_le_toReal hf).mp (hR p))
  have hL : 0 < L := by dsimp [L]; positivity
  have hB {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) : 0 < B r ∧ B r ≤ L := by
    dsimp [B, L]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hrr hA.le, mul_pos hA hr₀]
    · nlinarith [mul_pos hA hr]
  have hbase {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) :
      a ≤ p.2.1 - (B r) ^ 2 := by
    have hb := hB hr hrr
    have hsq := (sq_le_sq₀ hb.1.le hL.le).mpr hb.2
    change a ≤ p.2.1 - L ^ 2 at ha
    linarith
  let F : Set (SlabPoint M a b) := {q | R q ≠ ⊤ ∧ (R q).toReal ≤ r₀ ∧
    q ∈ transportBackwardBall g K hK p (B (R q).toReal)}
  have hp : p ∈ F := by
    refine ⟨hf, le_rfl, ?_⟩
    exact mem_transportNeighborhood_self g K hK p (hB hr₀ le_rfl).1
      (sq_nonneg _) le_rfl (hbase hr₀ le_rfl)
  let V : Set ℝ := (fun q => (R q).toReal) '' F
  have hV : V.Nonempty := ⟨r₀, p, hp, rfl⟩
  have hlow : ∀ r ∈ V, δ ≤ r := by
    rintro r ⟨q, hq, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hq.1).mp (hR q)
  have hinf : 0 < sInf V := hδ.trans_le (le_csInf hV hlow)
  obtain ⟨r, ⟨q, hq, rfl⟩, hqinf⟩ := exists_lt_of_csInf_lt hV
    (show sInf V < 2 * sInf V by linarith)
  have hqδ : δ ≤ (R q).toReal := hlow _ ⟨q, hq, rfl⟩
  have hqr : 0 < (R q).toReal := hδ.trans_le hqδ
  have hqR : R q ≤ R p := (ENNReal.toReal_le_toReal hq.1 hf).mp hq.2.1
  have houter : q ∈ transportBackwardBall g K hK p L := by
    exact transportNeighborhood_mono g K hK hg hSR p (hB hqr hq.2.1).2
      ((sq_le_sq₀ (hB hqr hq.2.1).1.le hL.le).mpr (hB hqr hq.2.1).2)
      le_rfl ha hq.2.2
  refine ⟨q, houter, (ENNReal.ofReal_pos.mpr hδ).trans_le (hR q), hqR, ?_⟩
  intro z hz
  by_contra hzR
  have hlt : R z < ENNReal.ofReal ((R q).toReal / 10) := lt_of_not_ge hzR
  have hzf : R z ≠ ⊤ := ne_top_of_lt hlt
  have hzr : (R z).toReal < (R q).toReal / 10 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hzf).mp hlt
  have hzpos : 0 < (R z).toReal :=
    hδ.trans_le ((ENNReal.ofReal_le_iff_le_toReal hzf).mp (hR z))
  have hzle : (R z).toReal ≤ r₀ := by linarith [hq.2.1]
  have hsum0 : 0 ≤ A * (R q).toReal + B (R q).toReal :=
    add_nonneg (mul_nonneg hA.le hqr.le) (hB hqr hq.2.1).1.le
  have hsumL : A * (R q).toReal + B (R q).toReal ≤ L := by
    dsimp [B]; nlinarith [mul_pos hA hqr]
  have hasum : a ≤ p.2.1 - (A * (R q).toReal + B (R q).toReal) ^ 2 := by
    have hs := (sq_le_sq₀ hsum0 hL.le).mpr hsumL
    change a ≤ p.2.1 - L ^ 2 at ha
    linarith
  have hzsum := transportBackwardBall_subset_add g K hK hg hSR q p
    (mul_nonneg hA.le hqr.le) (hB hqr hq.2.1).1.le hq.2.2 hasum hz
  have hsumB : A * (R q).toReal + B (R q).toReal ≤ B (R z).toReal := by
    dsimp [B]
    nlinarith [mul_lt_mul_of_pos_left hzr hA]
  have hzF : z ∈ F := by
    refine ⟨hzf, hzle, ?_⟩
    exact transportNeighborhood_mono g K hK hg hSR p hsumB
      ((sq_le_sq₀ hsum0 (hB hzpos hzle).1.le).mpr hsumB) le_rfl
      (hbase hzpos hzle) hzsum
  have hzinf : sInf V ≤ (R z).toReal := csInf_le ⟨δ, hlow⟩ ⟨z, hzF, rfl⟩
  linarith

end RicciFlow.Bamler.Transport
