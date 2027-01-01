/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Topology
public import Smoothability.Topology.CapCoverSupport
public import IndexTheory.Donaldson.IntersectionSymmetry

/-! # Orthogonality of the actual connected-sum cohomology summands -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The two actual singular cohomology summands are orthogonal for evaluation on
any degree-four class of the chosen sum. -/
theorem intersectionForm_cross_eq_zero
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (a : IntegralH2 M) (b : IntegralH2 N) :
    intersectionForm u ((integralH2Equiv f hf g hg).symm (a, 0))
      ((integralH2Equiv f hf g hg).symm (0, b)) = 0 := by
  apply intersectionForm_eq_zero_of_embedding_cover
    (left f hf g hg) (isOpenEmbedding_left f hf g hg)
    (right f hf g hg) (isOpenEmbedding_right f hf g hg)
    (range_left_union_range_right f hf g hg)
  · rw [← integralH2Equiv_right, LinearEquiv.apply_symm_apply]
    exact map_zero _
  · rw [← integralH2Equiv_left, LinearEquiv.apply_symm_apply]
    exact map_zero _

/-- The actual pairing splits into its two diagonal blocks. Identifying each block
with a prescribed input orientation is a separate fundamental-class comparison. -/
theorem intersectionForm_split
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (a c : IntegralH2 M) (b d : IntegralH2 N) :
    intersectionForm u ((integralH2Equiv f hf g hg).symm (a, b))
        ((integralH2Equiv f hf g hg).symm (c, d)) =
      intersectionForm u ((integralH2Equiv f hf g hg).symm (a, 0))
          ((integralH2Equiv f hf g hg).symm (c, 0)) +
        intersectionForm u ((integralH2Equiv f hf g hg).symm (0, b))
          ((integralH2Equiv f hf g hg).symm (0, d)) := by
  let E := integralH2Equiv f hf g hg
  have hab : E.symm (a, b) = E.symm (a, 0) + E.symm (0, b) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hcd : E.symm (c, d) = E.symm (c, 0) + E.symm (0, d) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  change intersectionForm u (E.symm (a, b)) (E.symm (c, d)) = _
  simp only [hab, hcd, map_add, LinearMap.add_apply]
  have hbc : intersectionForm u (E.symm (0, b)) (E.symm (c, 0)) = 0 := by
    rw [(intersectionForm_isSymm u).eq]
    exact intersectionForm_cross_eq_zero f hf g hg u c b
  rw [intersectionForm_cross_eq_zero f hf g hg u a d, hbc, add_zero, zero_add]

end Smoothability.ChartConnectedSum
