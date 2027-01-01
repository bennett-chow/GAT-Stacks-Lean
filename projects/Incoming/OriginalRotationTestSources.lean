/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRotationTest
import OriginalInteriorEndpointSources

/-! # A single transverse scalar source from the longitudinal heat path -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open DifferentialGeometry.Tensor.Coordinates

/-- For the given bounded longitudinal heat path, obtain one compact
scalar source after selecting two times. Its error only involves the
terminal longitudinal deficit and the action at this fixed pole. -/
def nativeTransverseSourceContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, nativeVarianceGeometry S a T →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    nativeFisherFamily S a T B K₀ d ρ → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    nativeFixedPoleHeat a T ν P →
    (∀ s ∈ Ioo a T, ∀ e ∈ Ioo s T, nativeForcingHeat S s e T P) →
    ∀ r b c : ℝ, a < r → r < b → b < c → c < T →
    ∀ u, nativeInteriorHeat S r T u →
    (∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ N) →
    (∀ t ∈ Ioo r T, ∀ x, normGradSqFun (g t) (u t) x ≤ 1) →
    let Z := fun x => ComplexManifold.canonicalRealTangentJ x (gradFun (g c) (u c) x)
    let m := ∫ x, normGradSqFun (g c) (u c) x ∂ν c
    ∀ l : ℝ, 0 < l → b < T - 3 * l / 4 → T - l / 2 < c →
    let J := Ioc (T - 3 * l / 4) (T - l / 2)
    let H := fun r => nativeSolitonSquare (g r) (ρ r) (T - r)
    let A := fun r => ∫ x, H r x ∂ν r
    let θ := 1 - m + Real.sqrt (l * ∫ t in J, A t)
    (∀ᵐ t ∂volume.restrict J, Integrable (H t) (ν t)) → IntegrableOn A J →
    ∃ s ∈ J, ∃ t ∈ J, T - s ∈ Icc (11 * l / 16) (12 * l / 16) ∧
      T - t ∈ Icc (8 * l / 16) (9 * l / 16) ∧ l / 8 ≤ t - s ∧
      ∀ η : ℝ, 0 < η →
      ∃ (φ : Sc) (f : M →ᵇ ℝ), HasCompactSupport φ ∧ (∀ x, f x = φ x) ∧
        ∃ v : Sc, (∀ x, v x = P s c f x) ∧
          let R := fun x => gradFun (g c) v x - Z x
          let err := fun x => ρ c x * (g c).inner x (R x) (R x)
          Integrable err (μ c) ∧ (∫ x, err x ∂μ c) ≤ 4 * η + 168 * θ

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private lemma rotated_pair {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {a T B K₀ d : ℝ} (hg : nativeVarianceGeometry S a T)
    {ρ : ℝ → Sc} (hf : nativeFisherFamily S a T B K₀ d ρ)
    {r b c : ℝ} (ha : a < r) (hb : r < b) (hbc : b < c) (hc : c < T)
    {u : ℝ → Sc} (hu : nativeInteriorHeat S r T u)
    (hN : ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ N)
    (C : ℝ) (hC : 0 ≤ C)
    (hq : ∀ t ∈ Ioc b c, ∀ x, normGradSqFun (S.family.metric t) (u t) x ≤ C ^ 2)
    {Z : ∀ x : M, TangentSpace II x} {W : ℝ → ∀ x : M, TangentSpace II x}
    (hw : nativeAdjointDynamics S.family.metric ρ b c Z W)
    (hr : nativeExactPairRate S.family.metric c (c - b) W)
    (hz : @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
      (fun x => (⟨x, Z x⟩ : TangentBundle II M)))
    (hn : ∀ᵐ x ∂riemannianVolumeMeasure II M (S.family.metric c),
      (S.family.metric c).inner x (Z x) (Z x) ≤ 1)
    (s : ℝ) (hs : s ∈ Ioo b c) :
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let V := fun t x => ComplexManifold.canonicalRealTangentJ x (gradFun (g t) (u t) x)
    let X := fun x => (ρ s x)⁻¹ • W (c - s) x
    let F := fun x => ρ s x * (g s).inner x (V s x) (X x)
    let G := fun x => ρ c x * (g c).inner x (V c x) (Z x)
    Integrable F (μ s) ∧ Integrable G (μ c) ∧ (∫ x, F x ∂μ s) = ∫ x, G x ∂μ c := by
  intro g μ V X F G
  obtain ⟨e, hce, he⟩ := exists_between hc
  have hkc := (hg.2 b e (ha.trans hb) (hbc.trans hce) he).1.1 c ⟨hbc, hce⟩
  have hks := (hg.2 b c (ha.trans hb) hbc hc).1.1 s hs
  have hp (x) := ((hf.2.1 s ⟨(ha.trans hb).trans hs.1, hs.2.trans hc⟩).2 x).1.1
  let J := fun x : M => ComplexManifold.canonicalRealTangentJ (E := E) x
  let Y := fun t x => J x (W t x)
  obtain ⟨hy, hy', htr, hunit⟩ := native_rotated_adjoint S a T B K₀ d hg ρ hf b c
    (ha.trans hb) hbc hc Z W hw hr
  have hz' : ∀ᵐ x ∂μ c, (g c).inner x (J x (Z x)) (J x (Z x)) ≤ 1 :=
    hn.mono fun x h => (hkc.1 x _ _).le.trans h
  have hh := native_interior_transport S hS a T B K₀ d hg ρ hf r b c ha hb hbc hc u hu hN
    C hC hq Y (fun x => J x (Z x)) hy hy' htr hunit
    ((native_rotation_test (g c) hkc).1 Z hz) hz' s hs
  have h1 : (fun x => mfderiv II 𝓘(ℝ) (u s) x (Y (c - s) x)) = -F := by
    funext x
    change mfderiv II 𝓘(ℝ) (u s) x (J x (W (c - s) x)) =
      -(ρ s x * (g s).inner x (V s x) ((ρ s x)⁻¹ • W (c - s) x))
    rw [((native_rotation_test (g s) hks).2 (u s) x (W (c - s) x)).1,
      map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hp x).ne']
  have h2 : (fun x => ρ c x * (g c).inner x (J x (Z x)) (gradFun (g c) (u c) x)) = -G := by
    funext x
    rw [((native_rotation_test (g c) hkc).2 (u c) x (Z x)).2, mul_neg]
    rfl
  change Integrable (fun x => mfderiv II 𝓘(ℝ) (u s) x (Y (c - s) x)) (μ s) ∧
    Integrable (fun x => ρ c x * (g c).inner x (J x (Z x)) (gradFun (g c) (u c) x)) (μ c) ∧
    (∫ x, mfderiv II 𝓘(ℝ) (u s) x (Y (c - s) x) ∂μ s) =
      ∫ x, ρ c x * (g c).inner x (J x (Z x)) (gradFun (g c) (u c) x) ∂μ c at hh
  rw [h1, h2] at hh
  refine ⟨integrable_neg_iff.mp hh.1, integrable_neg_iff.mp hh.2.1, ?_⟩
  have h : (∫ x, -(F x) ∂μ s) = ∫ x, -(G x) ∂μ c := hh.2.2
  rwa [integral_neg, integral_neg, neg_inj] at h

/-- The terminal longitudinal energy gives the required pairing for the
whole time window. Only the final trial depends on the accuracy. -/
theorem native_transverse_source {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTransverseSourceContract S := by
  intro hS a T B K₀ d hg g μ k ρ P ν hf he hν hP r b c ha hb hbc hc u hu hN hq Z m
  let V := fun t x => ComplexManifold.canonicalRealTangentJ x (gradFun (g t) (u t) x)
  obtain ⟨e, hce, het⟩ := exists_between hc
  have hk := (hg.2 b e (ha.trans hb) (hbc.trans hce) het).1.1
  have hkc := hk c ⟨hbc, hce⟩
  have hz : @Measurable M (TangentBundle II M) (borel M) (borel (TangentBundle II M))
      (fun x => (⟨x, Z x⟩ : TangentBundle II M)) :=
    (native_rotation_test (g c) hkc).1 (gradG (g c) (u c))
      (gradG (g c) (u c)).contMDiff.continuous.measurable
  have hq' (t) (ht : t ∈ Ioc b c) (x) : normGradSqFun (g t) (u t) x ≤ (1 : ℝ) ^ 2 :=
    (hq t ⟨hb.trans ht.1, ht.2.trans_lt hc⟩ x).trans (by norm_num)
  have hV (t) (ht : t ∈ Ioc b c) (x) : (g t).inner x (V t x) (V t x) ≤ 1 :=
    ((hk t ⟨ht.1, ht.2.trans_lt hce⟩).1 x _ _).le.trans
      (hq t ⟨hb.trans ht.1, ht.2.trans_lt hc⟩ x)
  have hn : ∀ᵐ x ∂μ c, (g c).inner x (Z x) (Z x) ≤ 1 :=
    ae_of_all _ (hV c ⟨hbc, le_rfl⟩)
  obtain ⟨W, hw, hr, _, htrial⟩ := native_transverse_source_of_alignment S hS a T B K₀ d hg
    k ρ P hf he hν hP b c (ha.trans hb) hbc hc Z hz hn
  have hm : m = ∫ x, ρ c x * (g c).inner x (Z x) (Z x) ∂μ c := by
    have ht : c ∈ Ioo a T := ⟨(ha.trans hb).trans hbc, hc⟩
    have hp (x) := ((hf.2.1 c ht).2 x).1.1
    refine (fisher_reweight (μ c) (k c) (he c ht) hp (normGradSqFun (g c) (u c))).2.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (ρ c x * ·) (hkc.1 x _ _).symm
  rw [hm]
  intro l hl hbl hlc J H A θ hH hi
  refine htrial l hl hbl hlc hH hi ?_
  intro t ht
  have ht' : t ∈ Ioo b c := ⟨hbl.trans_le ht.1, ht.2.trans_lt hlc⟩
  obtain ⟨hi', _, he'⟩ := rotated_pair S hS hg hf ha hb hbc hc hu hN 1 zero_le_one hq'
    hw hr hz hn t ht'
  exact ⟨V t, hV t (Ioo_subset_Ioc_self ht'), hi', he'.ge⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transverse_source))

end DifferentialGeometry.PDE.RicciFlow
end
