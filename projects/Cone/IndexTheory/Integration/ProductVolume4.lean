import Mathlib.Geometry.Manifold.Instances.Real
import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Integration.TopFormPositiveOrientation
import IndexTheory.Algebra.OneThreeWedge
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # The time-first orientation on a three-manifold cylinder -/

noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The actual smooth form dt ∧ π₁*α on M × ℝ. -/
def timeFirstForm (α : DifferentialForm (𝓡 3) M 3) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (M × ℝ) 4 :=
  DifferentialForm.wedge
    (DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunction Prod.snd contMDiff_snd))
    (DifferentialForm.pullback Prod.fst contMDiff_fst α)

theorem timeFirstForm_apply (α : DifferentialForm (𝓡 3) M 3) (p : M × ℝ)
    (v : Fin 4 → TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    timeFirstForm α p v =
      (v 0).2 * α p.1 ![(v 1).1,(v 2).1,(v 3).1] -
      (v 1).2 * α p.1 ![(v 0).1,(v 2).1,(v 3).1] +
      (v 2).2 * α p.1 ![(v 0).1,(v 1).1,(v 3).1] -
      (v 3).2 * α p.1 ![(v 0).1,(v 1).1,(v 2).1] := by
  change ContinuousAlternatingMap.wedgeProduct (m := 1) (n := 3) _ _ _ v = _
  rw [wedge_one_three_apply]
  have hd (w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
      DifferentialForm.exteriorDerivative
        (DifferentialForm.ofFunction (Prod.snd : M × ℝ → ℝ) contMDiff_snd) p ![w] = w.2 := by
    rw [show (![w] : Fin 1 → TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) = fun _ => w by
      funext i; fin_cases i; rfl]
    have h := DifferentialForm.exteriorDerivative_ofFunction_apply
      (Prod.snd : M × ℝ → ℝ) contMDiff_snd p w
    have h' := congrArg (fun L => (L w : ℝ))
      (mfderiv_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (x := p))
    exact h.trans h'
  have hp (a b c : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
      DifferentialForm.pullback Prod.fst contMDiff_fst α p ![a,b,c] =
        α p.1 ![a.1,b.1,c.1] := by
    rw [DifferentialForm.pullback_apply, mfderiv_fst]
    change α p.1 (fun i => (![a,b,c] i).1) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [hd, hp]

/-- All spatial time-components vanish, so only the first normal slot contributes. -/
theorem timeFirstForm_apply_cons_spatial (α : DifferentialForm (𝓡 3) M 3)
    (p : M × ℝ) (w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p)
    (v : Fin 3 → TangentSpace (𝓡 3) p.1) :
    timeFirstForm α p (Fin.cons w (fun i => (v i,0))) = w.2 * α p.1 v := by
  rw [timeFirstForm_apply]
  change w.2 * α p.1 ![v 0,v 1,v 2] - 0 * _ + 0 * _ - 0 * _ = _
  simp only [zero_mul, sub_zero, add_zero]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- Evaluation on the positive time vector followed by spatial vectors. -/
theorem timeFirstForm_apply_time_cons (α : DifferentialForm (𝓡 3) M 3)
    (p : M × ℝ) (v : Fin 3 → TangentSpace (𝓡 3) p.1) :
    timeFirstForm α p (Fin.cons (0,1) (fun i => (v i,0))) = α p.1 v := by
  exact (timeFirstForm_apply_cons_spatial α p (0,1) v).trans (one_mul _)

private theorem timeFirstForm_metricVolume_ne_zero
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3)
    (p : M × ℝ) : timeFirstForm (metricVolumeForm g o) p ≠ 0 := by
  intro hzero
  obtain ⟨b,hb,hbo⟩ := exists_pos_metricOrthonormalBasis g o p.1 (by decide)
  have he := timeFirstForm_apply_time_cons (metricVolumeForm g o) p b
  rw [hzero, metricVolumeForm_apply,
    metricVolumeFormAt_apply_basis g o p.1 b hb hbo] at he
  exact zero_ne_one he

/-- Canonical product orientation with time placed before the spatial frame. -/
def timeFirstOrientation (g : SmoothRiemannianMetric (𝓡 3) M)
    (o : ManifoldOrientation (𝓡 3) M 3) :
    ManifoldOrientation ((𝓡 3).prod 𝓘(ℝ, ℝ)) (M × ℝ) 4 :=
  (timeFirstForm (metricVolumeForm g o)).orientation (by
    change finrank ℝ ((EuclideanSpace ℝ (Fin 3)) × ℝ) = 4
    simp [Module.finrank_prod]) (timeFirstForm_metricVolume_ne_zero g o)

/-- The time-first form has positive density for any metric on the product. -/
theorem topFormDensity_timeFirst_pos
    (q : SmoothRiemannianMetric ((𝓡 3).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3)
    (p : M × ℝ) :
    0 < topFormDensity q (timeFirstOrientation g o)
      (timeFirstForm (metricVolumeForm g o)) p := by
  unfold timeFirstOrientation
  exact topFormDensity_orientation_pos q _ _ _ p

end IndexTheory
