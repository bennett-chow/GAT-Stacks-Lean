/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Level

/-! A radial tangent with unit derivative and compact smooth sublevels of the native observable. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient E 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {u : M → ℝ}

/-- On the entire middle strip the original radial coordinate has nonzero differential,
with an explicit tangent direction on which the derivative is one. -/
theorem IsBoundaryRadius.exists_unit_derivative (H : IsBoundaryRadius Q g p e u)
    (he : roundShell Q (1 / 2) 2 ⊆ e.source) (x : M) (hx : u x ∈ Ioo (11 / 8 : ℝ) (13 / 8)) :
    ∃ v : TangentSpace (𝓡 4) x, mfderiv (𝓡 4) 𝓘(ℝ) u x v = 1 := by
  let r : positiveRadius := ⟨u x,show 0 < u x by linarith [hx.1]⟩
  have hx' : x ∈ {z | u z = r.val} := rfl
  rw [H.level_eq (r := r) hx] at hx'
  obtain ⟨z,hz⟩ := hx'
  let c (t : positiveRadius) := e (t,z)
  have hc : c r = x := hz
  have hS : (r,z) ∈ roundShell Q (1/2) 2 := ⟨by change _ ≤ u x; linarith [hx.1],
    by change u x ≤ _; linarith [hx.2]⟩
  have hdiff : ContMDiffAt 𝓘(ℝ) (𝓡 4) ∞ c r :=
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds (he hS))).comp r
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hnear : u ∘ c =ᶠ[𝓝 r] (Subtype.val : positiveRadius → ℝ) := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hx.1 hx.2)] with t ht
    change (11/8:ℝ) < t.val ∧ t.val < 13/8 at ht
    have hs : (t,z) ∈ roundShell Q (1/2) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (H.model _ hs).trans (collarRadiusProfile_middle ⟨ht.1.le,ht.2.le⟩)
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
    (hnear.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)))
  rw [mfderiv_comp r (H.smooth.mdifferentiableAt (by simp)) (hdiff.mdifferentiableAt (by simp)),
    mfderiv_subtype_val] at h
  rw [← hc]
  exact ⟨mfderiv 𝓘(ℝ) (𝓡 4) c r (1:ℝ),h⟩

/-- Compactness of the actual closed sublevel follows from completeness and the outer
radial mark. -/
theorem IsBoundaryRadius.isCompact_sublevel [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (H : IsBoundaryRadius Q g p e u) (hg : RiemannianMetricComplete g) {r : ℝ} (hr : r < 7 / 4) :
    IsCompact {x | u x ≤ r} := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := hg.properSpace_toPseudoMetricSpace
  apply (isCompact_closedBall p 2).of_isClosed_subset
    (isClosed_le H.smooth.continuous continuous_const)
  intro x hx
  change dist x p ≤ 2
  by_contra! h
  have ho := H.outside x (by change 15/8 ≤ dist x p; linarith)
  exact hr.not_ge (ho ▸ (show u x ≤ r from hx))

end DifferentialGeometry.FourManifold
