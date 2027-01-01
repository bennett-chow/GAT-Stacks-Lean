/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Integration.L2Convergence
import RicciFlow.MeasureTheory.Measure.FiniteLipschitzConvergence
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-! Actual joint spatial-scalar laws are stable under vanishing scalar L2
perturbations. In particular, the same measured approximation maps recover
graph laws of continuous targets, and L2 approximation on the limit measure
recovers graph laws of measurable limit representatives. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

/-- Vanishing scalar L2 perturbations preserve the actual joint spatial-scalar
law. The reference graph law and all source measures remain unchanged. -/
theorem tendsto_graph_of_scalar_L2_perturbation
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (u v : ∀ n, X n → ℝ)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : ∀ n, MemLp (u n) 2 (σ n : Measure (X n)))
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n)))
    (τ : FiniteMeasure (Y × ℝ))
    (hbase : Tendsto (fun n => (σ n).map (fun x => (F n x, u n x))) atTop (𝓝 τ))
    (herr : Tendsto (fun n => ∫ x, (v n x - u n x) ^ 2 ∂(σ n : Measure (X n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (σ n).map (fun x => (F n x, v n x))) atTop (𝓝 τ) := by
  have hmass : Tendsto (fun n => (σ n).mass) atTop (𝓝 τ.mass) := by
    simpa only [FiniteMeasure.mass,
      FiniteMeasure.map_apply _ ((hF _).prodMk (hum _)) MeasurableSet.univ,
      preimage_univ] using hbase.mass
  have hmassR : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (τ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto τ.mass).comp hmass
  have hd (n : ℕ) : MemLp (fun x => v n x - u n x) 2 (σ n : Measure (X n)) :=
    (hv n).sub (hu n)
  apply FiniteMeasure.tendsto_of_mass_and_lipschitz_tests
  · simpa only [FiniteMeasure.mass,
      FiniteMeasure.map_apply _ ((hF _).prodMk (hvm _)) MeasurableSet.univ,
      preimage_univ] using hmass
  · intro ψ hψ
    obtain ⟨K, hK⟩ := hψ
    have hAi (n : ℕ) : Integrable (fun x => ψ (F n x, v n x)) (σ n : Measure (X n)) :=
      (ψ.integrable ((σ n).map (fun x => (F n x, v n x)) : Measure (Y × ℝ))).comp_measurable
        ((hF n).prodMk (hvm n))
    have hBi (n : ℕ) : Integrable (fun x => ψ (F n x, u n x)) (σ n : Measure (X n)) :=
      (ψ.integrable ((σ n).map (fun x => (F n x, u n x)) : Measure (Y × ℝ))).comp_measurable
        ((hF n).prodMk (hum n))
    have hbound (n : ℕ) :
        ‖(∫ x, ψ (F n x, v n x) ∂(σ n : Measure (X n))) -
          ∫ x, ψ (F n x, u n x) ∂(σ n : Measure (X n))‖ ≤
        (K : ℝ) * Real.sqrt (∫ x, (v n x - u n x) ^ 2 ∂(σ n : Measure (X n))) *
          Real.sqrt ((σ n).mass : ℝ) := by
      rw [← integral_sub (hAi n) (hBi n)]
      have hdi : Integrable (fun x => |v n x - u n x|) (σ n : Measure (X n)) :=
        ((hd n).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs
      calc
        _ ≤ ∫ x, |ψ (F n x, v n x) - ψ (F n x, u n x)|
            ∂(σ n : Measure (X n)) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun x => ψ (F n x, v n x) - ψ (F n x, u n x))
        _ ≤ ∫ x, (K : ℝ) * |v n x - u n x| ∂(σ n : Measure (X n)) := by
          apply integral_mono ((hAi n).sub (hBi n)).abs (hdi.const_mul K)
          intro x
          simpa only [Pi.sub_apply, Prod.dist_eq, dist_self, Real.dist_eq,
            max_eq_right (abs_nonneg (v n x - u n x))] using
            hK.dist_le_mul (F n x, v n x) (F n x, u n x)
        _ = (K : ℝ) * ∫ x, |v n x - u n x| ∂(σ n : Measure (X n)) := integral_const_mul _ _
        _ ≤ _ := by
          have hc := integral_abs_mul_le_sqrt_integral_sq (hd n)
            (memLp_const (1 : ℝ) (p := 2) (μ := (σ n : Measure (X n))))
          simp only [mul_one, one_pow, integral_const, Measure.real,
            ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, smul_eq_mul] at hc
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc K.coe_nonneg
    have hzero : Tendsto (fun n =>
        (∫ x, ψ (F n x, v n x) ∂(σ n : Measure (X n))) -
          ∫ x, ψ (F n x, u n x) ∂(σ n : Measure (X n))) atTop (𝓝 0) := by
      apply squeeze_zero_norm hbound
      simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul] using
        (((Real.continuous_sqrt.tendsto 0).comp herr).const_mul (K : ℝ)).mul
          ((Real.continuous_sqrt.tendsto _).comp hmassR)
    have hknown := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hbase ψ
    have hmapB (n : ℕ) :
        (∫ y, ψ y ∂((σ n).map (fun x => (F n x, u n x)) : Measure (Y × ℝ))) =
          ∫ x, ψ (F n x, u n x) ∂(σ n : Measure (X n)) :=
      integral_map ((hF n).prodMk (hum n)).aemeasurable ψ.continuous.aestronglyMeasurable
    have hmapA (n : ℕ) :
        (∫ y, ψ y ∂((σ n).map (fun x => (F n x, v n x)) : Measure (Y × ℝ))) =
          ∫ x, ψ (F n x, v n x) ∂(σ n : Measure (X n)) :=
      integral_map ((hF n).prodMk (hvm n)).aemeasurable ψ.continuous.aestronglyMeasurable
    simp only [hmapB] at hknown
    have hresult := hzero.add hknown
    simpa only [sub_add_cancel, zero_add, hmapA] using hresult

/-- Strong scalar error through the same maps gives convergence of the actual
joint spatial-scalar laws. No representative of an abstract limit L2 class is pulled back. -/
theorem tendsto_graph_of_scalar_sq_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (ν : FiniteMeasure Y)
    (hweak : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν))
    (φ : Y →ᵇ ℝ) (v : ∀ n, X n → ℝ) (hvm : ∀ n, Measurable (v n))
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n)))
    (herr : Tendsto (fun n => ∫ x, (v n x - φ (F n x)) ^ 2 ∂(σ n : Measure (X n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (σ n).map (fun x => (F n x, v n x))) atTop
      (𝓝 (ν.map (fun y => (y, φ y)))) := by
  have hcont : Continuous (fun y : Y => (y, φ y)) := continuous_id.prodMk φ.continuous
  have hbase := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hcont
  have heq (n : ℕ) : ((σ n).map (F n)).map (fun y => (y, φ y)) =
      (σ n).map (fun x => (F n x, φ (F n x))) := by
    apply FiniteMeasure.toMeasure_injective
    simp only [FiniteMeasure.toMeasure_map, Measure.map_map hcont.measurable (hF n),
      Function.comp_def]
  simp only [heq] at hbase
  have hφm (n : ℕ) : MemLp (fun x => φ (F n x)) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (φ.continuous.measurable.comp (hF n)).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun x => φ.norm_coe_le_norm _)
  exact tendsto_graph_of_scalar_L2_perturbation σ F hF (fun n x => φ (F n x)) v
    (fun n => φ.continuous.measurable.comp (hF n)) hvm hφm hv _ hbase herr


/-- Scalar L2 convergence on the limit measure gives weak convergence of its
graph laws, including measurable limit representatives that need not be continuous. -/
theorem tendsto_graph_of_eLpNorm_two
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (ν : FiniteMeasure Y) (f : ℕ → Y → ℝ) (u : Y → ℝ)
    (hfm : ∀ n, Measurable (f n)) (hum : Measurable u)
    (hf : ∀ n, MemLp (f n) 2 (ν : Measure Y)) (hu : MemLp u 2 (ν : Measure Y))
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 (ν : Measure Y))
      atTop (𝓝 0)) :
    Tendsto (fun n => ν.map (fun y => (y, f n y))) atTop
      (𝓝 (ν.map (fun y => (y, u y)))) := by
  have herr : Tendsto (fun n => ∫ y, (f n y - u y) ^ 2 ∂(ν : Measure Y))
      atTop (𝓝 (0 : ℝ)) := by
    have he := DifferentialGeometry.Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
      (fun n => (hf n).sub hu)
      (show MemLp (fun _ : Y => (0 : ℝ)) 2 (ν : Measure Y) from MemLp.zero')
      (by simpa only [Pi.sub_apply, sub_zero] using hlim)
    simpa only [Pi.sub_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] using he
  exact tendsto_graph_of_scalar_L2_perturbation (fun _ => ν) (fun _ => id)
    (fun _ => measurable_id) (fun _ => u) f (fun _ => hum) hfm (fun _ => hu) hf
    _ tendsto_const_nhds herr

end RicciFlow.Analysis.Estimates
