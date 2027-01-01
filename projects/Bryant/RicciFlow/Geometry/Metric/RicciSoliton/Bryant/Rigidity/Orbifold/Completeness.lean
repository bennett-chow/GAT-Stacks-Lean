/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Distance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Conformal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Comparison

/-! # Completeness of the conformally modified orbifold

The intrinsic chart-chain distance induces the original quotient topology. A lower
bound by a positive multiple of the original metric sends each Cauchy sequence
to an original Cauchy sequence, whose limit is therefore also a limit for the new metric.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold
namespace RiemannianMetric

variable {X : Type*} [MetricSpace X] {A : Atlas X}

/-- When the old distance is controlled by the new one, the new length balls form
a neighborhood basis for the original topology. -/
theorem lengthEDist_nhdsBasis (h : RiemannianMetric A) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hdom : ∀ x y, edist x y ≤ K * h.lengthEDist x y) (x : X) :
    (𝓝 x).HasBasis (fun ε : ℝ≥0∞ => 0 < ε) (fun ε => {y | h.lengthEDist x y < ε}) := by
  constructor
  intro s
  constructor
  · intro hs
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_eball.mem_iff.mp hs
    refine ⟨ε / K, ENNReal.div_pos hε.ne' hK, fun y hy => hsub ?_⟩
    change edist y x < ε
    rw [edist_comm]
    exact (hdom x y).trans_lt (ENNReal.mul_lt_of_lt_div' hy)
  · rintro ⟨ε, hε, hsub⟩
    exact mem_of_superset (h.lengthEDist_lt_mem_nhds x hε) hsub

/-- The metric associated to the new tensor. Its topology is definitionally the
original quotient topology, including along the singular set. -/
abbrev dominatedMetric [PreconnectedSpace X] (h : RiemannianMetric A)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hdom : ∀ x y, edist x y ≤ K * h.lengthEDist x y) :
    MetricSpace X := by
  letI : PseudoEMetricSpace X := .ofEDistOfTopology h.lengthEDist h.lengthEDist_self
    h.lengthEDist_comm h.lengthEDist_triangle (h.lengthEDist_nhdsBasis hK hdom)
  letI : EMetricSpace X := EMetricSpace.ofT0PseudoEMetricSpace X
  apply EMetricSpace.toMetricSpace
  intro x y
  have hcl : IsClopen (Metric.eball y ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have hall := hcl.eq_univ ⟨y, Metric.mem_eball_self ENNReal.zero_lt_top⟩
  exact (show x ∈ Metric.eball y ⊤ from hall.symm ▸ mem_univ x).ne

/-- The intrinsic new metric is complete when the old metric is complete. -/
theorem complete_dominatedMetric [PreconnectedSpace X] [CompleteSpace X] (h : RiemannianMetric A)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hdom : ∀ x y, edist x y ≤ K * h.lengthEDist x y) :
    let _ := h.dominatedMetric hK hdom
    CompleteSpace X := by
  have hlim (u : ℕ → X) (hu : ∀ ε > (0 : ℝ≥0∞), ∃ n, ∀ i ≥ n, ∀ j ≥ n,
      h.lengthEDist (u i) (u j) < ε) : ∃ p, Tendsto u atTop (𝓝 p) := by
    apply cauchySeq_tendsto_of_complete
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := hu (ε / K) (ENNReal.div_pos hε.ne' hK)
    exact ⟨n, fun i hi j hj => (hdom _ _).trans_lt (ENNReal.mul_lt_of_lt_div' (hn i hi j hj))⟩
  let _ := h.dominatedMetric hK hdom
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  exact hlim u (EMetric.cauchySeq_iff.mp hu)

end RiemannianMetric

variable {X : Type*} [MetricSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The uniform lower bound for the conformal factor gives the distance comparison
needed to use the complete new metric in the mass theorem. -/
theorem SolitonEquations.edist_le_shifted_lengthEDist (hs : SolitonEquations g f)
    (hd : ∀ x y, edist x y = g.lengthEDist x y) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hmono : MonotoneOn φ (Ici 0)) {c : ℝ} (hc : 0 ≤ c) (x y : X) :
    let h := g.conformal (f.profile (fun z => φ (z + c)) (hφ.comp (contDiff_id.add contDiff_const)))
    edist x y ≤ ENNReal.ofReal (Real.sqrt (Real.exp (-(2 * φ c)))) * h.lengthEDist x y := by
  rw [hd]
  apply g.lengthEDist_le_of_quad _ (Real.exp_pos _)
  intro p z v
  rw [RiemannianMetric.conformal_inner, ← mul_assoc, ← Real.exp_add]
  change (g.lift p).inner z v v ≤
    Real.exp (-(2 * φ c) + 2 * φ (f ((A.chart p).project z) + c)) * (g.lift p).inner z v v
  apply le_mul_of_one_le_left (metric_inner_self_nonneg _ _ _)
  apply Real.one_le_exp_iff.mpr
  have hf := hs.potential_nonneg ((A.chart p).project z)
  have hle := hmono hc (add_nonneg hf hc) (le_add_of_nonneg_left hf)
  linarith only [hle]

end BryantOrbifold
