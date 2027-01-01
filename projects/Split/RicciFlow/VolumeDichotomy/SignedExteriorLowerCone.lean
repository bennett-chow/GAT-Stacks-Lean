/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformSectionalSign
import RicciFlow.VolumeDichotomy.SectionalFrameTransport
import RicciFlow.VolumeDichotomy.SectionalMinimumInFactor
import RicciFlow.VolumeDichotomy.ScalarScaleRadius

/-! # Uniform lower-cone estimates in the original signed principal frame -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
open DifferentialGeometry.Analysis.Convex
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In every adapted principal frame in the original metric, the lower trace b is
asymptotically nonnegative and the lower gap c satisfies c ≤ b + η. The one exterior
threshold works for all centers and all frame choices, at each prescribed tolerance. -/
theorem original_signed_lower_cone_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {η : ℝ} (hη : 0 < η) :
    ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        b 0 = potentialUnitNormal g f x →
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ →
        (∀ j, -η / 2 < μ j) ∧ -η < μ 1 + μ 2 ∧ μ 2 - μ 1 < μ 1 + μ 2 + η := by
  obtain ⟨F,hF,r,hr,hmin⟩ := uniform_lower_horizontal_sectional_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol (show 0 < η/10 by positivity)
  obtain ⟨m,hm,hfloor⟩ :=
    scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max 11 (max F (5/r)),le_max_left _ _,?_⟩
  intro x hx hS b μ hnrm hON hdiag
  let S := metricScalarAt g x
  have hpos : 0 < S := hm.trans_le (hfloor x)
  let L := LinearEquiv.smulOfNeZero ℝ (TangentSpace 𝓘(ℝ, E) x) (Real.sqrt S)⁻¹
    (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  let B := b.map L
  have he (j : Fin 4) : B j = (Real.sqrt S)⁻¹ • b j := rfl
  let v : ScalarSectionalFrame g f := {
    center := x
    scalar_pos := hpos
    basis := B
    orthonormal := by
      intro i j
      rw [he,he]
      exact (scaleMetric_inner_inv_sqrt_smul _ hpos _ _ _ _).trans (hON i j)
    normal := by rw [he,hnrm,potentialUnitNormal_scaleMetric] }
  have hfx : 0 < f x := hF.trans_le (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hlim := hmin v (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    ((div_le_iff₀ hfx).mpr (by
      have hfr : 5/r ≤ f x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
      linarith only [hS,(div_le_iff₀ hr).mp hfr,mul_comm (f x) r]))
  have hv : v.matrix = S⁻¹ • Matrix.diagonal μ := by
    change pointwiseHorizontalHodgeMatrix (scaleMetric S hpos g) x
      (fun i => (Real.sqrt S)⁻¹ • b i.succ) = _
    rw [pointwiseHorizontalHodgeMatrix_normalize,hdiag]
  rw [hv,minimumRayleighQuotient3_smul_nonneg (inv_nonneg.mpr hpos.le)] at hlim
  have hj (j : Fin 3) : -η/2 < μ j := by
    have hmj := mul_le_mul_of_nonneg_left (minimumRayleighQuotient3_diagonal_le μ j)
      (inv_nonneg.mpr hpos.le)
    have hvj := hlim.trans_le hmj
    rw [← div_eq_inv_mul] at hvj
    have hs := (lt_div_iff₀ hpos).mp hvj
    have hs' := mul_le_mul_of_nonneg_left (show S ≤ 5 from hS) hη.le
    nlinarith only [hs,hs']
  exact ⟨hj,by linarith only [hj 1,hj 2],by linarith only [hj 1]⟩

end RicciFlow.VolumeDichotomy
