/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareSupport
import OriginalFiniteTransferSources

/-! # One compact Picone test with a variable gain -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The radius parameter can be chosen from the support volume
and the a priori moment. The scalar inequality is imposed only
on the compact support. All integrals use the physical volume. -/
def nativeSquarePiconeContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (n γ D A r : ℝ) (V : Set M) (Y z : C^∞⟮I, M; ℝ⟯),
    let b := μ.real V
    let X := ∫ x, z x ^ 2 ∂μ
    0 < n → 0 < γ → 0 ≤ D → 0 ≤ A → 0 < r → IsOpen V →
    0 < b → 0 < X → HasCompactSupport z → tsupport z ⊆ V →
    (∀ x, 1 ≤ Y x) → Integrable (fun x => Y x ^ (2 * n)) μ →
    (∫ x, Y x ^ (2 * n) ∂μ) ≤ A →
    D * r ≤ γ / 4 → 2 * (1 + A) * Real.sqrt b ≤ r ^ n →
    (∀ x ∈ tsupport z, γ * (z x ^ 2 / X) ^ (1 / n) ≤ -ΔG g Y x + D) →
    γ / 2 * X ≤ r * ∫ x, normGradSqFun g z x ∂μ

open DifferentialGeometry.Analysis
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private picone_point from RicciFlow.Geometry.Flow.RicciFlow.NativePicone

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private theorem square_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (V : Set α) (Z P W : α → ℝ) (γ A r : ℝ)
    (hγ : 0 < γ) (hA : 0 ≤ A) (hb : 0 < μ.real V) (hX : 0 < ∫ x, Z x ∂μ)
    (hi : Integrable Z μ) (hj : Integrable P μ) (hk : Integrable W μ)
    (hz : ∀ x ∉ V, Z x = 0) (hp : ∀ x ∉ V, P x = 0)
    (hw : ∀ x, 0 ≤ W x) (hm : (∫ x, W x ∂μ) ≤ A)
    (h : ∀ x, 3 * γ / 4 * Z x ≤ r * P x +
      γ * (∫ x, Z x ∂μ) / (4 * (1 + A)) * (1 / μ.real V + W x)) :
    γ / 2 * (∫ x, Z x ∂μ) ≤ r * ∫ x, P x ∂μ := by
  let : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.mpr (ENNReal.toReal_pos_iff.mp hb).2.ne
  have hc : IntegrableOn (fun _ => 1 / μ.real V) V μ := integrable_const _
  have hi' := integral_mono (hi.integrableOn (s := V) |>.const_mul (3 * γ / 4))
    ((hj.integrableOn.const_mul r).add ((hc.add hk.integrableOn).const_mul
      (γ * (∫ x, Z x ∂μ) / (4 * (1 + A))))) h
  rw [integral_const_mul, integral_add' (hj.integrableOn.const_mul r)
      ((hc.add hk.integrableOn).const_mul _),
    integral_const_mul, integral_const_mul, integral_add' hc hk.integrableOn,
    setIntegral_const, smul_eq_mul, mul_one_div_cancel hb.ne',
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hp] at hi'
  have ht : (∫ x in V, W x ∂μ) ≤ A :=
    (setIntegral_le_integral hk (ae_of_all _ hw)).trans hm
  have hu := mul_le_mul_of_nonneg_left (add_le_add_right ht 1)
    (by positivity : 0 ≤ γ * (∫ x, Z x ∂μ) / (4 * (1 + A)))
  have he : γ * (∫ x, Z x ∂μ) / (4 * (1 + A)) * (1 + A) =
      γ * (∫ x, Z x ∂μ) / 4 := by field_simp
  linarith only [hi', hu, he]

/-- For each compact test a single smooth potential suffices.
The moment uses the physical measure on the full manifold. -/
theorem native_square_picone (g : SmoothRiemannianMetric I M) :
    nativeSquarePiconeContract g := by
  unfold nativeSquarePiconeContract
  intro μ n γ D A r V Y z b X hn hγ hD hA hr _ hb hX hz hzV hY hmom hM hd hc h
  have hL (x) : 0 < Y x := zero_lt_one.trans_le (hY x)
  let f : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => z x / Y x, z.contMDiff.div₀ Y.contMDiff fun x => (hL x).ne'⟩
  have he (x) : z x = Y x * f x := (mul_div_cancel₀ (z x) (hL x).ne').symm
  have hs : HasCompactSupport (z * f : C^∞⟮I, M; ℝ⟯) := hz.mul_right
  obtain ⟨hi, hj, hg⟩ := compact_scalar_green g (gradG g Y) (z * f) hs
  have hez : Integrable (normGradSqFun g z) μ := (compact_scalar_green g (gradG g z) z hz).1
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsq : Integrable (fun x => z x ^ 2) μ :=
    (z.contMDiff.continuous.pow 2).integrable_of_hasCompactSupport (by
      simp only [sq]
      exact hz.mul_right)
  have hP : Integrable (fun x => -(z x * f x * ΔG g Y x)) μ := hj.neg
  have hE : (∫ x, -(z x * f x * ΔG g Y x) ∂μ) ≤ ∫ x, normGradSqFun g z x ∂μ := by
    rw [integral_neg]
    exact hg.ge.trans (integral_mono hi hez (picone_point g Y z f he))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE hr.le)
  refine square_integral μ V _ _ _ γ A r hγ hA hb hX hsq hP hmom ?_ ?_
    (fun x => Real.rpow_nonneg (hL x).le _) hM ?_
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@hzV x) hx)]
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@hzV x) hx)]
  intro x
  have hx : z x ^ 2 ≠ 0 → γ * (z x ^ 2 / X) ^ (1 / n) ≤ -ΔG g Y x + D := by
    intro hx
    apply h x
    by_contra hnz
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hnz])
  have hp : -(z x * f x * ΔG g Y x) = z x ^ 2 / Y x * (-ΔG g Y x) := by
    change -(z x * (z x / Y x) * ΔG g Y x) = _
    ring
  rw [hp]
  exact native_square_support n γ D A b r X _ _ _ hn hγ hD hA hb hr hX
    (sq_nonneg _) (hY x) hd hc hx

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_square_picone))

end DifferentialGeometry.PDE.RicciFlow
end
