/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedKernelLocalIsometries
import RicciFlow.VolumeDichotomy.ClosedLineProductSupportedCutoffVariation

/-! # The three spatial boundary terms of a compact density test

For the profile z G(z) the outer and orbital costs are controlled by the
total mass of the actual heat kernel. Only the inner radius derivative
needs ordinary Riemannian shell volume.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The compact density variation splits into an inner-shell integral, an
outer-cutoff cost and the cost of differentiating the compact flow cutoff.
The kernel can have arbitrarily large values along the later pole curve. -/
theorem closedLine_three_cutoff_profile_variation
    (g : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ) (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u)
    (harm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {J : Set ℝ} (hJ : IsOpen J) (k : ℝ → M → ℝ) (transport : ClosedLineKernelTransport g u J k)
    (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) {B : ℝ} (hB : 0 ≤ B) (test : ∀ z, |G z| ≤ B)
    (ψ χ β : M → ℝ) (sψ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ψ) (compact : HasCompactSupport ψ)
    (sχ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ χ) (sβ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ β)
    (unitψ : ∀ x, ψ x ∈ Icc 0 1) (unitχ : ∀ x, χ x ∈ Icc 0 1) {a : ℝ} (ha : a ∈ J) :
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    let D (f : M → ℝ) (x : M) := g.inner x (gradientFun g u x) (gradientFun g f x)
    let w (q : ℝ) (x : M) := k q x * G (k q x)
    let shell (x : M) := w a x * (ψ x * β x * D χ x)
    (∀ x, 0 ≤ k a x) → Integrable (k a) μ → (∫ x, k a x ∂μ) ≤ 1 →
    ∀ {T O S : ℝ}, 0 ≤ T → 0 ≤ O →
      (∀ x, |χ x * β x * D ψ x| ≤ T) → (∀ x, |D β x| ≤ O) →
      Integrable shell μ → |∫ x, shell x ∂μ| ≤ S →
      ∃ v : ℝ, HasDerivAt (fun q => ∫ x, ψ x * (χ x * (β x * w q x)) ∂μ) v a ∧
        |v| ≤ S + B * O + B * T := by
  intro μ D w shell nonneg integrable mass T O S posT posO orbit outer intShell shellCost
  let C (x : M) := ψ x * (χ x * β x)
  let Φ (z : ℝ) := z * G z
  have sc : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ C := sψ.mul (sχ.mul sβ)
  have hc : HasCompactSupport C := compact.mul_right
  have dif := closedLine_compact_kernel_profile_pairing_hasDerivAt g u hu harm k hJ transport.1
    transport.2.1 transport.2.2.1 transport.2.2.2 Φ (contDiff_id.mul hG) C sc hc ha
  let rem (x : M) := w a x * (χ x * β x * D ψ x + ψ x * χ x * D β x)
  have product (x : M) : w a x * D C x = shell x + rem x := by
    dsimp only [D, C, shell, rem]
    have inner : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun y => χ y * β y) := sχ.mul sβ
    rw [gradientFun_mul g (x := x) (sψ.mdifferentiableAt (by simp))
      (inner.mdifferentiableAt (by simp)), gradientFun_mul g (x := x)
        (sχ.mdifferentiableAt (by simp)) (sβ.mdifferentiableAt (by simp))]
    simp only [map_add,map_smul,smul_eq_mul]
    ring
  have qint (x : M) : |rem x| ≤ k a x * (B * (T+O)) := by
    have unit : |ψ x * χ x| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (unitψ x).1 (unitχ x).1)]
      exact (mul_le_of_le_one_left (unitχ x).1 (unitψ x).2).trans (unitχ x).2
    have rest : |χ x * β x * D ψ x + ψ x * χ x * D β x| ≤ T + O := by
      apply (abs_add_le ..).trans
      apply add_le_add (orbit x)
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul unit (outer x) (abs_nonneg _) zero_le_one
    change |(k a x * G (k a x)) * _| ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg (nonneg x),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (test _) rest (abs_nonneg _) hB) (nonneg x)
  have remCont : Continuous rem := by
    have cs {f : M → ℝ} (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f) : Continuous (D f) :=
      WithBoundary.continuous_g_inner_gradFun_gradFun g hu hf
    have wk : Continuous (w a) := (transport.2.1 a ha).continuous.mul
      (hG.continuous.comp (transport.2.1 a ha).continuous)
    exact wk.mul (((sχ.continuous.mul sβ.continuous).mul (cs sψ)).add
      ((sψ.continuous.mul sχ.continuous).mul (cs sβ)))
  have major := integrable.mul_const (B * (T+O))
  have bound : ∀ᵐ x ∂μ, ‖rem x‖ ≤ k a x * (B*(T+O)) := .of_forall qint
  have ir : Integrable rem μ := major.mono' remCont.aestronglyMeasurable bound
  have cost := norm_integral_le_of_norm_le major bound
  rw [Real.norm_eq_abs, integral_mul_const] at cost
  have paid : |∫ x, rem x ∂μ| ≤ B*(T+O) := cost.trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right mass (mul_nonneg hB (add_nonneg posT posO)))
  have eqFlux : (∫ x in tsupport C, w a x * D C x ∂μ) =
      (∫ x, shell x ∂μ) + ∫ x, rem x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have zero := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
        (notMem_tsupport_iff_eventuallyEq.mp hx)).2
      simp only [D,zero,map_zero,mul_zero]), ← integral_add intShell ir]
    exact integral_congr_ae (.of_forall product)
  refine ⟨_, ?_, (abs_add_le ..).trans ((add_le_add shellCost paid).trans_eq (by ring))⟩
  have eqTest (q : ℝ) : (∫ x, C x * Φ (k q x) ∂μ) =
      ∫ x, ψ x * (χ x * (β x * w q x)) ∂μ := by
    apply integral_congr_ae
    exact .of_forall fun x => by dsimp only [C,Φ,w]; ring
  rw [← funext eqTest]
  exact dif.congr_deriv eqFlux

end RicciFlow.VolumeDichotomy
