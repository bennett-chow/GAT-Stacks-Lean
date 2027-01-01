/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.UnitRegularSlab

/-! # The tenfold radius from vanishing entropy at expanding scales

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of the tenfold
improvement in `Lem_curv_bound_slice` (blow-down step near line 7150): once the
expanding scales satisfy `R_i / r_i → ∞` and the pointed Nash entropy at
scale `R_i` tends to zero, Bamler I's entropy ε-regularity gives curvature
bounds on the whole `10 r_i` cylinder on late rows. The rows are original
closed sources whose basepoint is the picked point; the cylinder is tested
only at times of the supplied regular slab.

Producing such entropy scales from splitting, staticity and the intrinsic
half-radius floor (weak backward pseudolocality) is the remaining
substantive implication; see the project notes,
"From the picked point to the tenfold radius".
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Vanishing pointed Nash entropy at scales `R i` with `R i / r i → ∞`
gives, on late rows, the curvature bound at every radius up to `10 r i`
on the original slab, for the original supplied kernel and metric. -/
theorem eventually_tenfold_curvature_of_vanishing_entropy_scales
    (hdim : Module.finrank ℝ E = 4)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (l u τ r R : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, 0 < R i)
    (hratio : Tendsto (fun i => R i / r i) atTop atTop)
    (hreg : ∀ i, Icc (l i) (u i) ⊆ (X i).domain.regular)
    (hl : ∀ i, l i ≤ τ i - R i ^ 2) (hu : ∀ i, τ i ≤ u i)
    (htime : ∀ i, τ i ≤ (X i).time)
    (hkernel : ∀ i, (X i).kernelStart ≤ τ i - R i ^ 2)
    (hentropy : Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric
      (X i).kernel (τ i - R i ^ 2) (τ i) (X i).data.basepoint) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ ρ ∈ Ioc 0 (10 * r i), ∀ s ∈ Icc (l i) (u i),
      s ∈ Icc (τ i - ρ ^ 2) (τ i + ρ ^ 2) →
      ∀ y ∈ riemannianBallOf ((X i).data.S.base.metric (τ i)) (X i).data.basepoint ρ,
        Real.sqrt (Tensor0SBundle.normSq0S ((X i).data.S.base.metric s) y 4
          (metricRm04At ((X i).data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨ε, hε, hreg1⟩ := exists_entropy_regularity_on_original_regular_slabs.{u} hdim (E := E)
  have hN : ∀ᶠ i in atTop, -ε ≤ pointedNashEntropy (X i).data.S.base.metric
      (X i).kernel (τ i - R i ^ 2) (τ i) (X i).data.basepoint :=
    (hentropy.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))).mono fun _ hi => (mem_Ioi.mp hi).le
  have hbig : ∀ᶠ i in atTop, 10 / ε < R i / r i := hratio.eventually_gt_atTop _
  filter_upwards [hN, hbig] with i hNi hbigi
  intro ρ hρ s hs hst y hy
  have hlt : 10 * r i < ε * R i := by
    have h1 : 10 / ε * r i < R i := (lt_div_iff₀ (hr i)).mp hbigi
    have h2 : 10 * r i = ε * (10 / ε * r i) := by field_simp
    rw [h2]
    exact mul_lt_mul_of_pos_left h1 hε
  exact hreg1 (X i) (l i) (u i) (τ i) (R i) (hR i) (hreg i) (hl i) (hu i) (htime i)
    (hkernel i) hNi ρ ⟨hρ.1, hρ.2.trans_lt hlt⟩ s hs hst y hy

end RicciFlow.Bamler.Structure
