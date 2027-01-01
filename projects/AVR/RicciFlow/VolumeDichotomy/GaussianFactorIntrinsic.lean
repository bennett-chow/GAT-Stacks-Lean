/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLimitIntrinsic

/-! # Intrinsicness of the specific ancient factor at every strict-past time -/
noncomputable section
open Set Bamler Bamler.MetricFlow
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- Projection of an approximate midpoint, after placing both endpoints
at height zero, gives an approximate midpoint in the actual metric factor. -/
theorem InteriorGaussianSplit.factor_intrinsic {h : ℝ} {F : MetricFlow.{u} (Iio h)}
    (L : InteriorGaussianSplit F) (hintr : F.IsIntrinsic) : L.factor.IsIntrinsic := by
  intro t
  apply isLengthSpace_iff_hasApproxMidpoints.mpr
  intro x y ε hε
  let i := fun x : L.factor.Slice t => WithLp.toLp 2 (x,(0:ℝ))
  have hxy : edist (i x) (i y) = edist x y := by
    rw [WithLp.prod_edist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [i,WithLp.fst,WithLp.snd,edist_self,ENNReal.toReal_ofNat,
      ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2:ℝ)),add_zero,← ENNReal.rpow_mul]
    norm_num
  have hprod := (L.identify t).isLengthSpace_iff.mpr (hintr t)
  obtain ⟨z,hz⟩ := hprod.hasApproxMidpoints (i x) (i y) ε hε
  refine ⟨z.fst,?_⟩
  rw [hxy] at hz
  exact (max_le_max (WithLp.edist_fst_le (i x) z) (WithLp.edist_fst_le z (i y))).trans hz

/-- All slices of the actual ancient factor are path connected as soon as
the ambient slices are inhabited and intrinsic. Completeness is part of
the metric-flow structure. -/
theorem InteriorGaussianSplit.factor_pathConnected {h : ℝ} {F : MetricFlow.{u} (Iio h)}
    (L : InteriorGaussianSplit F) (hintr : F.IsIntrinsic) (t : Iio h) (p : F.Slice t) :
    PathConnectedSpace (L.factor.Slice t) where
  nonempty := ⟨((L.identify t).symm p).fst⟩
  joined x y := by
    obtain ⟨γ,-⟩ := (L.factor_intrinsic hintr t).exists_eLength_lt
      (lt_top_iff_ne_top.mpr (edist_ne_top x y))
    exact ⟨γ⟩

end RicciFlow.VolumeDichotomy
