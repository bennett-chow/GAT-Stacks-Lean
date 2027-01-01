/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarTailIntegratedError
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import RicciFlow.VolumeDichotomy.HighPowerQuotients
import RicciFlow.VolumeDichotomy.ScalarSectionalFramesAtInfinity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth

/-! # Uniform scalar quotients wherever the glued cutoff is active -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The three scalar-scale quotients are uniformly bounded on the full cutoff support and
also throughout the low band S ≤ 4. The compact core is handled with the original metric. -/
theorem scalar_quotients_on_tail_support_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ metricScalarAt g x) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨
      metricScalarAt g x ≤ 4 →
      |scalarLaplacianRatio g x| ≤ A ∧ |scalarGradientRatio g x| ≤ A ∧
        |scalarRicciRatio g x| ≤ A := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := metricScalarAt g
  let Ss : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨S, metricScalar_smooth g⟩
  have hpos (x : M) : 0 < S x := hm.trans_le (hlower x)
  have hS : Continuous S := (metricScalar_smooth g).continuous
  have hRic (x : M) : scalarRicciRatio g x = (S x - weightedLaplacian g f Ss x) / S x ^ 2 := by
    rw [gradientRicciSoliton_weightedLaplacian_scalar hn.2.1]
    dsimp only [S, Ss, scalarRicciRatio]
    ring
  have hR : Continuous (scalarRicciRatio g) := by
    simp_rw [funext hRic]
    exact (hS.sub (weightedLaplacian_contMDiff g f Ss).continuous).div (hS.pow 2)
      (fun x => pow_ne_zero _ (hpos x).ne')
  have hL : Continuous (scalarLaplacianRatio g) :=
    (contMDiff_laplacian_leviCivita g (metricScalar_smooth g)).continuous.div (hS.pow 2)
      (fun x => pow_ne_zero _ (hpos x).ne')
  have hG : Continuous (scalarGradientRatio g) :=
    (normGradSqFun_continuous g (metricScalar_smooth g)).div (hS.pow 3)
      (fun x => pow_ne_zero _ (hpos x).ne')
  let Q := fun x => max |scalarLaplacianRatio g x|
    (max |scalarGradientRatio g x| |scalarRicciRatio g x|)
  have hc : Continuous Q := hL.abs.max (hG.abs.max hR.abs)
  obtain ⟨B, hB, hquot⟩ := uniform_scalar_quotient_bounds_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  let X := {x : M // S x ≤ 2 * Real.sqrt (1 + f x) ∧ S x < f x}
  let F := fun z : X => f z.val
  let l := comap F atTop
  have hf : Tendsto F l atTop := tendsto_comap
  have hratio : Tendsto (fun z : X => S z.val / F z) l (𝓝 0) :=
    scalar_ratio_tendsto_zero_of_sqrt_range hf (.of_forall fun z => (hpos z.val).le)
      (.of_forall fun z => z.property.1)
  have framed (z : X) : ∃ a : ScalarSectionalFrame g f, a.center = z.val := by
    apply exists_scalar_sectional_frame_at_regular_point g f hdim z.val (hpos z.val)
    have hh := hn.2.2 z.val
    have hlt := z.property.2
    change 0 < normGradSqFun g f z.val
    linarith
  choose v hv using framed
  have hframes : Tendsto v l (scalarScaleEnd (fun a : ScalarSectionalFrame g f => f a.center)
      (fun a => S a.center)) := by
    apply tendsto_scalarScaleEnd_iff.mpr
    simpa only [hv] using And.intro hf hratio
  have hev : ∀ᶠ z in l, Q z.val ≤ B := by
    filter_upwards [hframes.eventually hquot] with z hz
    rw [hv] at hz
    exact max_le hz.1 (max_le hz.2.1 hz.2.2)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_comap.mp hev)
  let R := max b 128
  let K := (f : M → ℝ) ⁻¹' Icc 0 R
  have hcpt : IsCompact K :=
    (normalizedGradientRicciSoliton_potential_isProperMap hn).isCompact_preimage isCompact_Icc
  obtain ⟨D, hD⟩ := hcpt.bddAbove_image hc.continuousOn
  refine ⟨max D B, hB.trans_le (le_max_right _ _), ?_⟩
  intro x hx
  have hQ : Q x ≤ max D B := by
    by_cases hfx : R ≤ f x
    · have hlarge : 128 ≤ f x := (le_max_right b 128).trans hfx
      have hhi : S x ≤ 2 * Real.sqrt (1 + f x) := by
        rcases hx with h | h
        · exact h
        · have hs : 2 ≤ Real.sqrt (1 + f x) := Real.le_sqrt_of_sq_le (by linarith)
          linarith
      have hrat := scalar_ratio_le_of_sqrt_range (S := S x) (by norm_num : (0 : ℝ) < 1/2)
        (by norm_num; linarith : max 1 (32/(1/2 : ℝ)^2) ≤ f x) hhi
      have hlt : S x < f x := (div_lt_one (by linarith : 0 < f x)).mp (by linarith)
      let z : X := ⟨x, hhi, hlt⟩
      exact (hb (f x) ((le_max_left b 128).trans hfx) z rfl).trans (le_max_right _ _)
    · exact (hD (mem_image_of_mem Q ⟨normalizedGradientRicciSoliton_potential_nonneg hn x,
        (lt_of_not_ge hfx).le⟩)).trans (le_max_left _ _)
  exact ⟨(le_max_left _ _).trans hQ, (le_max_left _ _).trans ((le_max_right _ _).trans hQ),
    (le_max_right _ _).trans ((le_max_right _ _).trans hQ)⟩

end RicciFlow.VolumeDichotomy
