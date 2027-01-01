import Continuation.KirbySiebenmannE8BoundaryCollar.All

/-! The same global collar contains the branch-seam point and a true inward path from it. -/
noncomputable section
open Set Topology Smoothability.EightPlumbing

example :
    ∃ c : exposedFaces × CollarDepth → Plumbing, IsOpenEmbedding c ∧
      ∃ q : exposedFaces, c (q, ⟨0, by norm_num⟩) = branchSeamPoint ∧
        c (q, ⟨1/2, by norm_num⟩) ∉ exposedFaces := by
  obtain ⟨c, hc, hzero, hface⟩ := exists_global_boundary_collar
  let q : exposedFaces := ⟨branchSeamPoint, branchSeamPoint_mem_exposedFaces⟩
  refine ⟨c, hc, q, hzero q, fun h => ?_⟩
  have hh : (1 / 2 : ℝ) = 0 := (hface _).mp h
  norm_num at hh
