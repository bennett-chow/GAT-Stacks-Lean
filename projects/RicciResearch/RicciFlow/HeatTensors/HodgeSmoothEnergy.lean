/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeTargetForm
import RicciFlow.HeatTensors.HodgeSharpCoefficient

/-! The Hodge energy is the actual weighted Gram form of smooth target
covectors. Its sharp smooth-data coefficient is attained by the normalized
target form, with the zero-energy case included. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)
  {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

/-- The actual Hodge energy form is the weighted Gram pairing of the
constructed smooth target covectors. -/
theorem hodgeHeatEnergyForm_eq_integral_target (x : M) (v w : TangentSpace I x) :
    hodgeHeatEnergyForm g hst hg hflow hK x v w =
      ∫ y, inner0S (g s) y 1 (oneFormHeatTargetForm g hst hg hflow hK x v y)
        (oneFormHeatTargetForm g hst hg hflow hK x w y)
        ∂conjugateKernelMeasure g K t x s := by
  rw [hodgeHeatEnergyForm_apply, ← oneFormHeatTargetForm_weighted,
    ← oneFormHeatTargetForm_weighted, kernelWeightedCovectorToL2_inner]

/-- The diagonal coefficient is exactly the kinetic energy of its smooth
target covector, measured with the conjugate heat probability. -/
theorem hodgeHeatEnergyForm_eq_target_energy (x : M) (v : TangentSpace I x) :
    hodgeHeatEnergyForm g hst hg hflow hK x v v =
      ∫ y, normSq0S (g s) y 1 (oneFormHeatTargetForm g hst hg hflow hK x v y)
        ∂conjugateKernelMeasure g K t x s := by
  simpa only [normSq0S_eq_inner] using
    hodgeHeatEnergyForm_eq_integral_target g hst hg hflow hK x v v

/-- Zero directional energy is equivalent to vanishing of the actual
smooth target covector field at every point. -/
theorem hodgeHeatEnergyForm_eq_zero_iff_target_eq_zero (x : M) (v : TangentSpace I x) :
    hodgeHeatEnergyForm g hst hg hflow hK x v v = 0 ↔
      oneFormHeatTargetForm g hst hg hflow hK x v = 0 := by
  have he : hodgeHeatEnergyForm g hst hg hflow hK x v v =
      ‖kernelWeightedCovectorToL2 hK le_rfl hst le_rfl x
        (oneFormHeatTargetForm g hst hg hflow hK x v)‖ ^ 2 := by
    rw [oneFormHeatTargetForm_weighted, hodgeHeatEnergyForm_apply, real_inner_self_eq_norm_sq]
  constructor
  · intro h
    apply kernelWeightedCovectorToL2_injective hK le_rfl hst le_rfl x
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (he.symm.trans h))
  · intro h
    rw [he, h, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- For positive directional energy, the explicitly normalized smooth
target form has unit energy and attains the sharp directional coefficient. -/
theorem normalized_target_attains_hodgeHeatEnergyForm (x : M) (v : TangentSpace I x)
    (hA : 0 < hodgeHeatEnergyForm g hst hg hflow hK x v v) :
    let η := (Real.sqrt (hodgeHeatEnergyForm g hst hg hflow hK x v v))⁻¹ •
      oneFormHeatTargetForm g hst hg hflow hK x v
    (∫ y, normSq0S (g s) y 1 (η y) ∂conjugateKernelMeasure g K t x s) = 1 ∧
      (oneFormHeatMap g hst hg hflow η x (fun _ => v)) ^ 2 =
        hodgeHeatEnergyForm g hst hg hflow hK x v v := by
  let A := hodgeHeatEnergyForm g hst hg hflow hK x v v
  let c := (Real.sqrt A)⁻¹
  have hs : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA.le
  have hn : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have henergy : (∫ y, normSq0S (g s) y 1
      ((c • oneFormHeatTargetForm g hst hg hflow hK x v) y)
      ∂conjugateKernelMeasure g K t x s) = c ^ 2 * A := by
    rw [← kernelWeightedCovectorToL2_norm_sq hK le_rfl hst le_rfl x,
      map_smul, oneFormHeatTargetForm_weighted, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    change c ^ 2 * ‖oneFormHeatNormalizedL2Row g hst hg hflow hK x v‖ ^ 2 =
      c ^ 2 * ⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v,
        oneFormHeatNormalizedL2Row g hst hg hflow hK x v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
  have hself : oneFormHeatMap g hst hg hflow
      (oneFormHeatTargetForm g hst hg hflow hK x v) x (fun _ => v) = A :=
    (oneFormHeatTargetForm_pairing g hst hg hflow hK x v _).symm.trans
      (hodgeHeatEnergyForm_eq_integral_target g hst hg hflow hK x v v).symm
  constructor
  · change (∫ y, normSq0S (g s) y 1
      ((c • oneFormHeatTargetForm g hst hg hflow hK x v) y)
      ∂conjugateKernelMeasure g K t x s) = 1
    rw [henergy]
    dsimp only [c]
    field_simp
    exact hs.symm
  · rw [map_smul]
    change (c * oneFormHeatMap g hst hg hflow
      (oneFormHeatTargetForm g hst hg hflow hK x v) x (fun _ => v)) ^ 2 = A
    rw [hself]
    dsimp only [c]
    field_simp
    nlinarith

/-- The sharp coefficient is a greatest value over actual smooth one-form
data. Thus the earlier supremum is attained, including at zero energy. -/
theorem hodgeHeatEnergyForm_isGreatest_smooth_unit_energy (x : M) (v : TangentSpace I x) :
    IsGreatest {r : ℝ | ∃ η : Tensor0SField (I := I) (M := M) ∞ 1,
      (∫ y, normSq0S (g s) y 1 (η y) ∂conjugateKernelMeasure g K t x s) ≤ 1 ∧
        r = (oneFormHeatMap g hst hg hflow η x (fun _ => v)) ^ 2}
      (hodgeHeatEnergyForm g hst hg hflow hK x v v) := by
  refine ⟨?_, (hodgeHeatEnergyForm_isLUB_smooth_unit_energy g hst hg hflow hK x v).1⟩
  by_cases hzero : hodgeHeatEnergyForm g hst hg hflow hK x v v = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [← kernelWeightedCovectorToL2_norm_sq hK le_rfl hst le_rfl x, map_zero, norm_zero]
      norm_num
    · simp [hzero]
  · have hp : 0 < hodgeHeatEnergyForm g hst hg hflow hK x v v :=
      lt_of_le_of_ne (hodgeHeatEnergyForm_bounds g hst hg hflow hK x v).1 (Ne.symm hzero)
    obtain ⟨he, hv⟩ := normalized_target_attains_hodgeHeatEnergyForm g hst hg hflow hK x v hp
    exact ⟨_, he.le, hv.symm⟩

end RicciFlow.HeatTensors
