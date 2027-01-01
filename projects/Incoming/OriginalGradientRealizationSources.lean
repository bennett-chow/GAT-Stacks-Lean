/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGradientRealization
import OriginalTerminalTestSources

/-! # Commutation for the completed forward operator on compact scalar differentials -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The square-root weighted gradient of the scalar solution is the forward image.
The unit tests use precisely the same densities in the forward pairing and backward PDE. -/
def nativeCompactCommutationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (c T s K V N M₀ : ℝ), c - T < s → s < c → s ∈ D.regular →
    0 ≤ K → 0 ≤ V → 0 ≤ N → 0 ≤ M₀ →
    ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular → Ioc s c ⊆ U →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (k u : ℝ → C^∞⟮I, M; ℝ⟯),
    ∀ hh : HasCompactSupport h,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (U ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun τ => u τ x) (ΔG (S.family.metric t) (u t) x) t) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let B := fun t y => gradFun (g t) (u t) y
    (∀ t ∈ Ioc s c, (∀ x, 0 < k t x) ∧ (∫ x, k t x ∂μ t) = 1) →
    (∀ t ∈ Ioo s c, ∀ x, -K ≤ metricScalarAt (g t) x) →
    (∀ t ∈ Ioo s c, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    (∀ d : ℝ, 0 < d → s + 2 * d < c →
      ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S (s + d) d L) →
    (∀ t ∈ Ioo s c, ∀ x, |ΔG (g t) h x| ≤ N) →
    (∀ t ∈ Ioo s c, ∀ x, |u t x - h x| ≤ N * (t - s)) →
    (∀ t ∈ Ioo s c, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ Icc t c, ∀ x, normGradSqFun (g r) (u r) x ≤ C ^ 2) →
    (∀ b ∈ Ioo s c, ∀ t ∈ Ioo s b, slabLogLaplacian S t (b - t) ∧
      slabAction S t (b - t) (fun r => frobeniusSqGradVector (g r) (B r))) →
    (∀ x, 0 < k s x) →
    ∀ hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (k s x)),
    let q := g c
    let Test := {Z : (∀ x : M, TangentSpace I x) //
      @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
    ∀ w : Lp ℝ 2 (riemannianVolumeMeasure I M q),
      (w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k c x))) →
      let P := fun Z : Test => (exists_unique_native_weighted_source_map q Z.val
        Z.property.1 Z.property.2).choose w
      ∀ (F : TensorL2 1 0 (g s) →L[ℝ] TensorL2 1 0 q), ‖F‖ ≤ 1 →
      let v := weightedGradientInput (g s) (k s) hs h hh
      (∀ Z : Test, ∃ W : ℝ → ∀ x : M, TangentSpace I x,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) ∧
        nativeExactPairRate g c T W ∧
        let Y := fun t => W (c - t)
        let X := fun t x => (k t x)⁻¹ • Y t x
        (∀ t ∈ Ioo s c, ∀ x, (g t).inner x (X t x) (X t x) ≤ 1) ∧
        nativeLocalCovectorTrace g k c X Z.val ∧
        (∀ t ∈ Ioo s c, ∀ x, (g t).inner x (Y t x) (Y t x) ≤ M₀) ∧
        ⟪P Z, F v⟫_ℝ = ∫ x, k s x * (g s).inner x (X s x) (gradFun (g s) h x) ∂μ s) →
      compactVectorRealization q (F v) (fun x => Real.sqrt (k c x) • B c x) ∧
      Integrable (fun x => k c x * normGradSqFun q (u c) x) (μ c) ∧
      ‖F v‖ ^ 2 = (∫ x, k c x * normGradSqFun q (u c) x ∂μ c) ∧
      (∫ x, k c x * normGradSqFun q (u c) x ∂μ c) ≤
        ∫ x, k s x * normGradSqFun (g s) h x ∂μ s

/-- Commutation as equality of completed fields, with the sharp initial energy bound. -/
theorem native_compact_commutation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeCompactCommutationContract S := by
  intro hS c T s K V N M₀ hcs hsc hreg hk hv hn hm U ho hj hU h k u hh hf hu hd
    g μ B hp hK hV hl hN hF hC hA hps hs q Test w hw P F hnorm v hpair
  obtain ⟨a, ha⟩ := exists_between hsc
  obtain ⟨C, hc, hq⟩ := hC a ha
  have he (Z : Test) :
      let f := fun x => k c x * q.inner x (Z.val x) (B c x)
      Integrable f (μ c) ∧ ⟪P Z, F v⟫_ℝ = ∫ x, f x ∂μ c := by
    intro f
    obtain ⟨W, hW, hr, hx, ht, hM, he⟩ := hpair Z
    obtain ⟨hi, _, eq⟩ := native_compact_transport S hS c T W hW hr s K V N M₀ hcs hsc hreg
      hk hv hn hm U ho hj hU h k u Z.val hh hf hu hd hp hx Z.property.1 Z.property.2 ht
      hK hV hM hl hN hF hC hA
    refine ⟨hi, he.trans (Eq.trans ?_ eq.symm)⟩
    apply integral_congr_ae
    filter_upwards with x
    change k s x * (g s).inner x ((k s x)⁻¹ • W (c - s) x) (gradFun (g s) h x) = _
    rw [map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hps x).ne']
    exact inner_gradFun_right (g s) h x (W (c - s) x)
  obtain ⟨hy, hi, heq⟩ := native_gradient_realization q (k c) (hp c ⟨hsc, le_rfl⟩).1 w hw
    (u c) (F v) C hc (hq c ⟨ha.2.le, le_rfl⟩) he
  refine ⟨hy, hi, heq, ?_⟩
  have hb : ‖F v‖ ≤ ‖v‖ := (F.le_of_opNorm_le hnorm v).trans (one_mul _).le
  rw [← heq]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq]
  unfold v weightedGradientInput
  rw [inner_compactVectorToL2]
  apply integral_congr_ae
  filter_upwards with x
  let H := gradFun (g s) h x
  change (g s).inner x (Real.sqrt (k s x) • H) (Real.sqrt (k s x) • H) =
    k s x * (g s).inner x H H
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sq_sqrt (hps x).le]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_compact_commutation))


end DifferentialGeometry.PDE.RicciFlow
end
