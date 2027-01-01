/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Harnack
import RicciFlow.MeasureTheory.Information.LogJensen
/-!
# Sharp logarithmic Harnack inequality

EntropyRevision iteration136 cor:log-harnack. The same supplied K is used
in both expectations. Genuine Jensen plus power Harnack for every real p>1
gives the exact limiting cost. The earlier measure and later endpoint t=b
are unchanged; no new existence or pseudolocality input is used.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The sharp logarithmic Harnack inequality for the same supplied kernel. -/
theorem kernelEvolution_log_harnack
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x y : M) :
    kernelEvolution g K s (fun z => Real.log (ψ z)) t x ≤
      Real.log (kernelEvolution g K s ψ t y) +
        (riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s)) := by
  let C := (riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s))
  apply Real.le_add_of_forall_power_cost (C := C) (by dsimp [C]; positivity)
  intro p hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  let φ := fun z => ψ z ^ (1/p)
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ :=
    (contMDiff_rpow_parameter ψ hψ hpos).comp (contMDiff_const.prodMk contMDiff_id)
  have hφpos (z : M) : 0 < φ z := Real.rpow_pos_of_pos (hpos z) _
  have hpow : (fun z => (φ z) ^ p) = ψ := by
    funext z
    dsimp [φ]
    rw [← Real.rpow_mul (hpos z).le,one_div_mul_cancel hp0.ne',Real.rpow_one]
  have hh := kernelEvolution_power_harnack hK hg has hst htb φ hφ hφpos hSR hp x y
  rw [hpow] at hh
  have hleft : 0 < kernelEvolution g K s φ t x := by
    simpa only [Real.rpow_one] using kernelPowerMoment_pos hK has hst htb φ hφ hφpos 1 x
  have hright : 0 < kernelEvolution g K s ψ t y := by
    simpa only [Real.rpow_one] using kernelPowerMoment_pos hK has hst htb ψ hψ hpos 1 y
  have hhlog := Real.log_le_log (Real.rpow_pos_of_pos hleft p) hh
  rw [Real.log_rpow hleft,Real.log_mul hright.ne' (Real.exp_pos _).ne',Real.log_exp] at hhlog
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hj := integral_log_le_log_integral_of_positive (μ := conjugateKernelMeasure g K t x s)
    φ hφ.continuous hφpos
  simp only [φ,Real.log_rpow (hpos _)] at hj
  rw [integral_const_mul,
    ← hK.kernelEvolution_eq_integral has hst.le htb x (fun z => Real.log (ψ z)),
    ← hK.kernelEvolution_eq_integral has hst.le htb x φ] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hp0.le
  have he : p * ((1/p) * kernelEvolution g K s (fun z => Real.log (ψ z)) t x) =
      kernelEvolution g K s (fun z => Real.log (ψ z)) t x := by field_simp
  rw [he] at hmul
  refine hmul.trans (hhlog.trans_eq ?_)
  dsimp [C]
  field_simp
end RicciFlow.Analysis.Heat.Evolving
