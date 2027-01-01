/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Perelman
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.Analysis.Heat.Evolving.RicciConjugate

/-! # Canonical pointed specialization of the Perelman identities

The same K is used by kernelPotential, pointedNashEntropy and the density
functionals. Pole times include the terminal endpoint. Derivatives are at
strictly positive scales whose earlier times are regular interior flow times.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
omit [I.Boundaryless] in
/-- Both entropy APIs use exactly the same normalized logarithmic potential. -/
theorem perelmanPotential_eq_kernelPotential
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    perelmanPotential (Module.finrank ℝ E) (t - s) (fun y => K x t y s) =
      kernelPotential g K s t x := by
  funext y
  unfold perelmanPotential kernelPotential
  rw [Real.log_div (hK.positive s t has hst htb x y).ne'
    (prefactor_pos (Module.finrank ℝ E) (sub_pos.mpr hst)).ne',
    log_prefactor (Module.finrank ℝ E) (sub_pos.mpr hst)]
  ring

omit [I.Boundaryless] in
/-- The general density entropy specializes to the existing pointed Nash entropy. -/
theorem densityNashEntropy_eq_pointedNashEntropy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    densityNashEntropy (g s) (t - s) (fun y => K x t y s) =
      pointedNashEntropy g K s t x := by
  rw [pointedNashEntropy_eq_integral_potential hK has hst htb]
  unfold densityNashEntropy
  rw [perelmanPotential_eq_kernelPotential hK has hst htb x]
  congr 1
  have hk : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt g K hst,
    integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb x _).le, smul_eq_mul]
  rfl
end RicciFlow.Bamler.Entropy
namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The pointed Nash derivative uses the same kernel as the existing source-variable
entropy API. The pole may be the terminal slab endpoint. -/
theorem pointedNashEntropy_hasDerivAt_scale
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K) (hTb : T ≤ b)
    (htau : tau ∈ Ioo 0 (T - a)) (hTtau : T - tau ∈ D.regular) (x : M) :
    HasDerivAt (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
      (densityPerelmanEnergy (S.family.metric (T - tau)) tau
        (fun y => K x T y (T - tau)) - (Module.finrank ℝ E : ℝ) / (2 * tau)) tau := by
  let U : Set ℝ := Ioo 0 (T - a) ∩ {r | T - r ∈ D.regular}
  have hU : IsOpen U := isOpen_Ioo.inter
    (D.regular_isOpen.preimage (continuous_const.sub continuous_id))
  have hmem : tau ∈ U := ⟨htau, hTtau⟩
  let Dr : RealTimeInterval :=
    { carrier := U, regular := U, initial := tau, initial_mem := hmem,
      regular_subset := Subset.rfl, regular_isOpen := hU,
      regular_mem_nhds := fun hr => hU.mem_nhds hr }
  have hu := hK.isHeatPotOn_reverse S hS (Dr := Dr) hTb x
    (fun _ hr => ⟨hr.1.1, hr.1.2.le⟩) (fun _ hr => hr.1) (fun _ hr => hr.2)
  have hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ y, 0 < K x T y (T - r) := by
    intro r hr y
    exact hK.positive (T - r) T (by linarith [hr.1.1.2])
      (by linarith [hr.1.1.1]) hTb x y
  have hm := hK.mass (T - tau) T (by linarith [htau.2])
    (by linarith [htau.1]) hTb x
  have hd := densityNashEntropy_hasDerivAt S hS T (fun r y => K x T y (T - r))
    hu hpos hmem htau.1 hTtau hm
  apply hd.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hmem] with r hr
  have he := densityNashEntropy_eq_pointedNashEntropy hK
    (show a ≤ T - r by linarith [hr.1.2])
    (show T - r < T by linarith [hr.1.1]) hTb x
  simpa only [sub_sub_cancel, reverseFamily, flowG, SolutionOn.family] using he.symm

/-- Scale times the existing pointed Nash entropy differentiates to actual W. -/
theorem scale_pointedNashEntropy_hasDerivAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K) (hTb : T ≤ b)
    (htau : tau ∈ Ioo 0 (T - a)) (hTtau : T - tau ∈ D.regular) (x : M) :
    HasDerivAt (fun r => r * pointedNashEntropy S.family.metric K (T - r) T x)
      (densityWEntropy (S.family.metric (T - tau)) tau
        (fun y => K x T y (T - tau))) tau := by
  have has : a ≤ T - tau := by linarith [htau.2]
  have hst : T - tau < T := by linarith [htau.1]
  have hk : ContMDiff I 𝓘(ℝ) ∞ (fun y => K x T y (T - tau)) :=
    (hK.smooth.contMDiff_spatial has hst hTb).comp
    (contMDiff_const.prodMk contMDiff_id (I := I))
  have he := densityWEntropy_eq (S.family.metric (T - tau)) htau.1 hk
    (hK.positive (T - tau) T has hst hTb x) (hK.mass (T - tau) T has hst hTb x)
  have hn := densityNashEntropy_eq_pointedNashEntropy hK has hst hTb x
  simp only [sub_sub_cancel] at hn
  rw [hn] at he
  apply ((hasDerivAt_id tau).mul
    (pointedNashEntropy_hasDerivAt_scale S hS hK hTb htau hTtau x)).congr_deriv
  rw [he]
  dsimp only [id]
  field_simp [htau.1.ne']
  ring
end RicciFlow.Bamler.Entropy
