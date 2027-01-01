import Continuation.SignatureRadialSection.Reparameterization
import Continuation.SignatureChartTransport.All

/-! Original radial parallel transport commutes with radial rescaling. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

private lemma rescaleNormLt (g : SmoothRiemannianMetric I M) (p : M) {v : TangentSpace I p}
    (hv : @norm E _ v < radialRadius g p) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    @norm E _ (c • v) < radialRadius g p := by
  let w : E := v
  change ‖w‖ < radialRadius g p at hv
  change ‖c • w‖ < radialRadius g p
  have hc1 : |c| ≤ 1 := by rw [abs_le]; exact ⟨hc.1.le, hc.2.le⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact ((mul_le_mul_of_nonneg_right hc1 (norm_nonneg w)).trans_eq (one_mul _)).trans_lt hv

private lemma smul_mem_Icc_neg_one_two {c t : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : c • t ∈ Icc (-1 : ℝ) 2 := by
  change -1 ≤ c * t ∧ c * t ≤ 2
  by_cases hc0 : 0 ≤ c
  · constructor
    · linarith [mul_nonneg hc0 ht.1]
    · have h := mul_le_mul_of_nonneg_left ht.2 hc0
      linarith [hc.2]
  · have hc0' : c ≤ 0 := le_of_not_ge hc0
    constructor
    · have h := mul_le_mul_of_nonpos_left ht.2 hc0'
      linarith [hc.1]
    · linarith [mul_nonpos_of_nonpos_of_nonneg hc0' ht.1]

theorem radialParallelTransportSection_rescale (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p)
    (η₀ : TangentSpace I p) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialParallelTransportSection g p (rescaleNormLt g p hv hc) η₀ t =
      radialParallelTransportSection g p hv η₀ (c • t) := by
  let γ : ℝ → M := fun s => expMap g p (s • v)
  let δ : ℝ → M := fun s => expMap g p (s • (c • v))
  let α : ℝ → ℝ := fun s => c • s
  let Z : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection g p hv η₀
  let W : ∀ s, TangentSpace I (δ s) :=
    radialParallelTransportSection g p (rescaleNormLt g p hv hc) η₀
  have hcurve : δ = γ ∘ α := by
    funext s
    simp only [δ, γ, α, Function.comp_apply, smul_smul, smul_eq_mul, mul_comm]
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 2 :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmaps : MapsTo α (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 2) :=
    fun _ hs => smul_mem_Icc_neg_one_two hc hs
  have hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc (-1 : ℝ) 2) :=
    ((radialCurve_contMDiffOn_two g p v).mono
      (fun _ hs => norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv hs)).of_le
        (by norm_num)
  have hα : ContDiffOn ℝ 1 α (Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 1 (fun s : ℝ => c * s) (Icc (0 : ℝ) 1)
    exact (contDiff_const.mul contDiff_id).contDiffOn
  have hZ := radialParallelTransportSection_mdifferentiableOn g p hv η₀
  have hW := radialParallelTransportSection_mdifferentiableOn g p (rescaleNormLt g p hv hc) η₀
  have hWsmall : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun s => (⟨(γ ∘ α) s, W s⟩ : TangentBundle I M)) (Icc (0 : ℝ) 1) := by
    rw [← hcurve]
    exact hW.mono hsub
  have hWp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (LeviCivita g).derivAlongWithin (γ ∘ α) W (Icc (0 : ℝ) 1) s = 0 := by
    rw [← hcurve]
    exact (LeviCivita g).derivAlongWithin_eq_zero_mono (hW s (hsub hs)) hsub
      (radialParallelTransportSection_native_parallel g p (rescaleNormLt g p hv hc) η₀ (hsub hs))
  have hinit : W 0 = Z (α 0) := by
    change radialParallelTransportSection g p (rescaleNormLt g p hv hc) η₀ 0 =
      radialParallelTransportSection g p hv η₀ (c • (0 : ℝ))
    rw [smul_zero, radialParallelTransportSection_initial, radialParallelTransportSection_initial]
  exact (LeviCivita g).parallel_section_eq_reparameterized_of_local
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g)
    (γ := γ) (α := α) (J := Icc (-1 : ℝ) 2) (K := Icc (0 : ℝ) 1) (Z := Z) (W := W)
    ordConnected_Icc (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, by norm_num⟩)
    hγ hα hmaps hZ hWsmall
    (fun _ hs => radialParallelTransportSection_native_parallel g p hv η₀ hs) hWp hinit t ht

end DifferentialGeometry.Geometry.Riemannian.Variation
