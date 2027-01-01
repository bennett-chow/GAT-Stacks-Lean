/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationPoint
import RicciFlow.Bamler.Entropy.KernelPotentialDensityComparison
import RicciFlow.MeasureTheory.Integral.GoodSet

/-! # Integrated errors force mass overlap at a separation time

The good set is constructed from the actual scalar and gradient errors.
This is the spatial selection step in Bamler III `Cl_nabzizj_geq_la2`;
the preceding selection of the time and transfer of the errors to the
restricted measure are separate inputs to its application.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A low-potential set retains enough mass for comparison after discarding
the two scalar defects and the normalized gradient error. All integrability
and the measurable good set are derived. The comparison coefficient is
independent of the small scale and the size of the integrated errors. -/
theorem kernel_mass_overlap_of_integrated_separation_errors
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s U V r ρ Y Z B q₀ : ℝ} {A : Set M}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hUb : U ≤ b) (p q : M)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hτj : ρ ≤ V - s) (horder : V ≤ U)
    (hτi : U - s ≤ 2 * ρ) (hA : MeasurableSet A)
    (hR : ∀ x ∈ A, -1 ≤ metricScalarAt (g s) x)
    (hWi : -Y ≤ pointedNashEntropy g K (U - r ^ 2) U p)
    (hWj : pointedNashEntropy g K (V - r ^ 2) V q ≤ 0)
    (hflo : ∀ x ∈ A, -B ≤ kernelPotential g K s U p x)
    (hfhi : ∀ x ∈ A, kernelPotential g K s U p x ≤ Z) (hq : q₀ ≤ 2 * ρ) :
    let fi := kernelPotential g K s U p
    let fj := kernelPotential g K s V q
    let ei := fun x => |-(U - s) * (normGradSqFun (g s) fi x + metricScalarAt (g s) x) +
      fi x - pointedNashEntropy g K (U - r ^ 2) U p|
    let ej := fun x => |-(V - s) * (normGradSqFun (g s) fj x + metricScalarAt (g s) x) +
      fj x - pointedNashEntropy g K (V - r ^ 2) V q|
    let eg := fun x => |normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y) x - q₀|
    (conjugateKernelMeasure g K U p s).real A -
      (∫ x in A, ei x + ej x + eg x / ρ ∂conjugateKernelMeasure g K U p s) ≤
        Real.exp (22 * (1 + |Y| + |Z|) + B) * (conjugateKernelMeasure g K V q s).real A := by
  dsimp only
  let fi := kernelPotential g K s U p
  let fj := kernelPotential g K s V q
  let ei := fun x => |-(U - s) * (normGradSqFun (g s) fi x + metricScalarAt (g s) x) +
    fi x - pointedNashEntropy g K (U - r ^ 2) U p|
  let ej := fun x => |-(V - s) * (normGradSqFun (g s) fj x + metricScalarAt (g s) x) +
    fj x - pointedNashEntropy g K (V - r ^ 2) V q|
  let eg := fun x => |normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y) x - q₀|
  let F := fun x => ei x + ej x + eg x / ρ
  let μ := conjugateKernelMeasure g K U p s
  let ν := conjugateKernelMeasure g K V q s
  let C := 22 * (1 + |Y| + |Z|) + B
  have hsV : s < V := sub_pos.mp (hρ.1.trans_le hτj)
  have hsU : s < U := hsV.trans_le horder
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hsU.le hUb p
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsV.le (horder.trans hUb) q
  have hfi := kernelPotential_contMDiff hK has hsU hUb p
  have hfj := kernelPotential_contMDiff hK has hsV (horder.trans hUb) q
  have hRc := (metricScalar_smooth (g s)).continuous
  have heic : Continuous ei :=
    (((continuous_const.mul ((normGradSqFun_contMDiff (g s) hfi).continuous.add hRc)).add
      hfi.continuous).sub continuous_const).abs
  have hejc : Continuous ej :=
    (((continuous_const.mul ((normGradSqFun_contMDiff (g s) hfj).continuous.add hRc)).add
      hfj.continuous).sub continuous_const).abs
  have hd : ContMDiff I 𝓘(ℝ) ∞ (fun y => (U - s) * fi y - (V - s) * fj y) :=
    (contMDiff_const.mul hfi).sub (contMDiff_const.mul hfj)
  have hegc : Continuous eg := ((normGradSqFun_contMDiff (g s) hd).continuous.sub
    continuous_const).abs
  have hFc : Continuous F := (heic.add hejc).add (hegc.div_const ρ)
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (div_nonneg (abs_nonneg _) hρ.1.le)
  have hFi : Integrable F μ :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G := A ∩ {x | F x ≤ 1}
  have hG : MeasurableSet G := hA.inter (measurableSet_le hFc.measurable measurable_const)
  have hmass := measureReal_inter_sublevel_ge_of_integrableOn hFc.measurable hF0
    (hFi.integrableOn (s := A)) (by norm_num : (0 : ℝ) < 1)
  rw [div_one] at hmass
  have hpot (x : M) (hx : x ∈ G) : fj x - fi x ≤ C := by
    have hni : 0 ≤ ei x := abs_nonneg _
    have hnj : 0 ≤ ej x := abs_nonneg _
    have hng : 0 ≤ eg x / ρ := div_nonneg (abs_nonneg _) hρ.1.le
    have hsum : ei x + ej x + eg x / ρ ≤ 1 := hx.2
    have hi : ei x ≤ 1 := by linarith only [hsum, hnj, hng]
    have hj : ej x ≤ 1 := by linarith only [hsum, hni, hng]
    have hgerr : eg x ≤ ρ := (div_le_one hρ.1).mp (by linarith only [hsum, hni, hnj])
    have hgrad : normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y) x ≤
        3 * ρ := by
      have hh := (abs_le.mp hgerr).2
      linarith only [hh, hq]
    have hf := kernelPotential_le_of_separation_good_point hK has hUb p q x hρ hτj horder
      hτi (hR x hx.1) hWi hWj (hfhi x hx.1) hi hj hgrad
    have hlo := hflo x hx.1
    change fj x ≤ 22 * (1 + |Y| + |Z|) at hf
    change -B ≤ fi x at hlo
    dsimp only [C]
    linarith only [hf, hlo]
  have hmeasure := conjugateKernelMeasure_restrict_le_of_potential_sub_le
    hK has hsV horder hUb p q hG hpot
  have hmG : μ.real G ≤ Real.exp C * ν.real G := by
    have hh := (Measure.le_iff.mp hmeasure) univ MeasurableSet.univ
    simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at hh
    have ht := ENNReal.toReal_mono (by finiteness) hh
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos C).le,
      measureReal_def] using ht
  have hmono : ν.real G ≤ ν.real A := measureReal_mono inter_subset_left (measure_ne_top _ _)
  exact hmass.trans (hmG.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos C).le))

end RicciFlow.Bamler.Structure
