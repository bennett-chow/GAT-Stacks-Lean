import IndexTheory.Index.UniformSupportedMorrey
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.OrderedThirdMorrey
open MeasureTheory Set
open scoped ContDiff ENNReal
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem directional_smooth {u : E → F} (hu : ContDiff ℝ ∞ u) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ u x v) :=
  (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem derivative_apply {u : E → F →L[ℝ] G}
    (hu : ContDiff ℝ ∞ u) (v : F) (w x : E) :
    fderiv ℝ (fun y => u y v) x w = fderiv ℝ u x w v := by
  exact congrArg (fun A : E →L[ℝ] G => A w)
    (((ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x
      (hu.differentiable (by simp) x).hasFDerivAt).fderiv)

/-- Evaluating the genuine third operator derivative recovers the exact
ordered third directional coordinate, with v innermost. No derivative
permutation or weak mixed-partial identity is used. -/
theorem third_operator_apply {u : E → F} (hu : ContDiff ℝ ∞ u) (v w t x : E) :
    (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) x t) v =
      fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z v) y w) x t := by
  have hdu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have he : (fun y => fderiv ℝ (fun z => fderiv ℝ u z v) y w) =
      (fun y => (fderiv ℝ (fderiv ℝ u) y w) v) :=
    funext (derivative_apply hdu v w)
  rw [he]
  exact (derivative_apply (directional_smooth hdu w) v t x).symm

/-- The ordinary L2 operator norm is bounded by the unaveraged finite sum
of its actual coordinate L2 norms. -/
theorem operator_L2_norm_le_sum {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hA : MemLp A 2 volume)
    (hi : ∀ i : Fin n, MemLp (fun x => A x (EuclideanSpace.single i (1 : ℝ))) 2 volume) :
    ‖hA.toLp A‖ ≤ ∑ i : Fin n, ‖(hi i).toLp _‖ := by
  have hcoord : eLpNorm A 2 volume ≤
      ∑ i : Fin n, eLpNorm (fun x => A x (EuclideanSpace.single i (1 : ℝ))) 2 volume := by
    calc
      _ ≤ eLpNorm (fun x => ∑ i : Fin n, ‖A x (EuclideanSpace.single i (1 : ℝ))‖) 2 volume :=
        eLpNorm_mono_real hA.aestronglyMeasurable fun x =>
          EuclideanSobolevFour.norm_le_sum_coordinate (A x)
      _ ≤ ∑ i : Fin n, eLpNorm (fun x => ‖A x (EuclideanSpace.single i (1 : ℝ))‖) 2 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
            (f := fun i : Fin n => fun x => ‖A x (EuclideanSpace.single i (1 : ℝ))‖)
            (s := Finset.univ) (by norm_num))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact eLpNorm_norm _ (hi i).aestronglyMeasurable
  have h := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun i _ => (hi i).ne) hcoord
  simpa [Lp.norm_toLp, ENNReal.toReal_sum fun i _ => (hi i).ne] using h

/-- One compact-support constant controls actual pointwise values by all
ordered third coordinate L2 norms in dimension four. All 64 terms retain
their inherited order. The supplied memberships are only those of the actual
smooth derivatives; no elliptic estimate or bundle realization is a premise. -/
theorem exists_uniform_sup_le_ordered_third_L2
    {d : ℕ} (hd : d = 4) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → F),
      ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∀ hthird : ∀ i j k : Fin d, MemLp
        (fun x => fderiv ℝ (fun y => fderiv ℝ
          (fun z => fderiv ℝ u z (EuclideanSpace.single k (1 : ℝ)))
          y (EuclideanSpace.single i (1 : ℝ))) x (EuclideanSpace.single j (1 : ℝ))) 2 volume,
        ∀ x, ‖u x‖ ≤ C * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          ‖(hthird i j k).toLp _‖ := by
  obtain ⟨C,hC,hAll⟩ := UniformSupportedMorrey.exists_uniform_sup_le_third_operator_L2 hd K hK F
  refine ⟨C,hC,?_⟩
  intro u hu huK hthird x
  obtain ⟨hOp,hBound⟩ := hAll u hu huK
  have hcoord (i j : Fin d) : ‖(hOp i j).toLp _‖ ≤ ∑ k : Fin d, ‖(hthird i j k).toLp _‖ := by
    let A := fun x => fderiv ℝ
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ)))
      x (EuclideanSpace.single j (1 : ℝ))
    have he (k : Fin d) : (fun x => A x (EuclideanSpace.single k (1 : ℝ))) =
        (fun x => fderiv ℝ (fun y => fderiv ℝ
          (fun z => fderiv ℝ u z (EuclideanSpace.single k (1 : ℝ)))
          y (EuclideanSpace.single i (1 : ℝ))) x (EuclideanSpace.single j (1 : ℝ))) :=
      funext (third_operator_apply hu _ _ _)
    have hi (k : Fin d) : MemLp (fun x => A x (EuclideanSpace.single k (1 : ℝ))) 2 volume := by
      rw [he]; exact hthird i j k
    have hh := operator_L2_norm_le_sum (hOp i j) hi
    have hs : (∑ k : Fin d, ‖(hi k).toLp _‖) = ∑ k : Fin d, ‖(hthird i j k).toLp _‖ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Lp.norm_toLp]
      exact congrArg (fun f => (eLpNorm f 2 volume).toReal) (he k)
    exact hh.trans_eq hs
  exact (hBound x).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcoord i j) hC)

end IndexTheory.Index.OrderedThirdMorrey
#lint- only unusedArguments simpNF synTaut
