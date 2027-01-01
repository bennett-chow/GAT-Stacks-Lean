/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSharpLocalQuotientEnergy
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing

/-! # Sharp fixed-observation native quotient mass -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Operator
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

/-- Local weighted quotient mass is bounded by the actual finite-carrier row energy. -/
def nativeSharpLocalQuotientMassContract
    (q g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x) (V : TopologicalSpace.Opens M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Aφ : ℝ) (hAφ : 0 ≤ Aφ) (haφ : ∀ x, |φ x| ≤ Aφ) : Prop :=
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let qV := q.restrictOpen V
  let gV := g.restrictOpen V
  let ψ := fun x => χ x / k x
  let hs := hχ.div₀ k.contMDiff (fun x => (hpos x).ne')
  let RV := (exists_unique_native_vector_open_L2_restriction q V).choose
  ∀ (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |ψ x| ≤ A),
    let P := vectorL2Mul q ψ hs A hA ha
    ∀ (U : TopologicalSpace.Opens M) (_hVU : V ≤ U),
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let qU := q.restrictOpen U
      let gU := g.restrictOpen U
      let EU := (exists_unique_native_vector_open_extension q U).choose
      let κ : C^∞⟮I, U; ℝ⟯ :=
        ⟨fun x : U => k (x : M), k.contMDiff.comp contMDiff_subtype_val⟩
      let hi := κ.contMDiff.inv₀ (fun x => (hpos x).ne')
      ∀ {CU CV KU KV : ℝ}
        (hmU : MetricUniformEquivalentOn (univ : Set U) qU gU CU)
        (_hcU : VectorConnectionBound qU gU KU)
        (hmV : MetricUniformEquivalentOn (univ : Set V) qV gV CV)
        (_hcV : VectorConnectionBound qV gV KV)
        (Ai : ℝ) (hAi : 0 ≤ Ai) (hai : ∀ x, |(κ x)⁻¹| ≤ Ai),
        let R := vectorL2Mul qU (fun x => (κ x)⁻¹) hi Ai hAi hai
        let HU := vectorL2MetricEquiv qU gU hmU
        let HV := vectorL2MetricEquiv qV gV hmV
        ∀ u : TensorL2 1 0 qU,
          let y := HV (RV (P (EU u)))
          ⟪vectorL2Mul gV (fun x : V => φ x) (hφ.comp contMDiff_subtype_val)
              Aφ hAφ (fun x => haφ x) y, y⟫_ℝ ≤ ⟪HU (R u), HU u⟫_ℝ

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open private l2_mul_extension from RicciFlow.Analysis.Sobolev.FixedLocalH1Comparison in
private lemma weighted_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (u : TensorL2 1 0 (g.restrictOpen U)) :
    let E := (exists_unique_native_vector_open_extension g U).choose
    ⟪vectorL2Mul g φ hφ A hA ha (E u), E u⟫_ℝ =
      ⟪vectorL2Mul (g.restrictOpen U) (fun x : U => φ x)
        (hφ.comp contMDiff_subtype_val) A hA (fun x => ha x) u, u⟫_ℝ := by
  intro E
  rw [l2_mul_extension g U φ hφ A hA ha]
  exact E.inner_map_map _ _

omit [I.Boundaryless] in
private lemma multiplier_metric (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hm : MetricUniformEquivalentOn (univ : Set M) q g C)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (u : TensorL2 1 0 q) :
    vectorL2MetricEquiv q g hm (vectorL2Mul q φ hφ A hA ha u) =
      vectorL2Mul g φ hφ A hA ha (vectorL2MetricEquiv q g hm u) := by
  refine (denseRange_compactTangentTensorL2 q).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [vectorL2Mul_core, vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent,
    vectorL2Mul_core]

open private restricted_gradient_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFixedLocalQuotientEnergy in
private lemma local_L2_transport
    (q g : SmoothRiemannianMetric I M) (U V : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] [SigmaCompactSpace V] (hVU : V ≤ U)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hcφ : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ (V : Set M))
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) {CU CV KU KV : ℝ}
    (hmU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (g.restrictOpen U) CU)
    (hcU : VectorConnectionBound (q.restrictOpen U) (g.restrictOpen U) KU)
    (hmV : MetricUniformEquivalentOn (univ : Set V) (q.restrictOpen V) (g.restrictOpen V) CV)
    (hcV : VectorConnectionBound (q.restrictOpen V) (g.restrictOpen V) KV) :
    let Eq := (exists_unique_native_vector_open_extension q U).choose
    let RV := (exists_unique_native_vector_open_L2_restriction q V).choose
    let EgU := (exists_unique_native_vector_open_extension g U).choose
    let EgV := (exists_unique_native_vector_open_extension g V).choose
    let HU := vectorL2MetricEquiv (q.restrictOpen U) (g.restrictOpen U) hmU
    let HV := vectorL2MetricEquiv (q.restrictOpen V) (g.restrictOpen V) hmV
    ∀ u : TensorL2 1 0 (q.restrictOpen U),
      EgV (HV (RV (vectorL2Mul q φ hφ A hA ha (Eq u)))) =
        EgU (vectorL2Mul (g.restrictOpen U) (fun x : U => φ x)
          (hφ.comp contMDiff_subtype_val) A hA (fun x => ha x) (HU u)) := by
  intro Eq RV EgU EgV HU HV u
  let qU := q.restrictOpen U
  let qV := q.restrictOpen V
  let gU := g.restrictOpen U
  let gV := g.restrictOpen V
  obtain ⟨_Aq, Bq, _hAq, hBq, _haq, hbq⟩ :=
    exists_vectorMultiplier_bounds_of_compactSupport q φ hφ hcφ
  obtain ⟨_Ag, Bg, _hAg, hBg, _hag, hbg⟩ :=
    exists_vectorMultiplier_bounds_of_compactSupport g φ hφ hcφ
  let hbgU := restricted_gradient_bound g U φ hφ Bg hbg
  let L := (exists_unique_vectorH1_cutoff_localization q V φ hφ A Bq hA hBq
    ha hbq hsupp).choose
  let TU := vectorH1MetricEquiv qU gU hmU hcU
  let TV := vectorH1MetricEquiv qV gV hmV hcV
  let P := vectorH1Mul gU (fun x : U => φ x) (hφ.comp contMDiff_subtype_val)
    A Bg hA hBg (fun x => ha x) hbgU
  have hfq := ((exists_unique_native_vector_open_H1_extension q U).choose_spec.1.2
    Eq (exists_unique_native_vector_open_extension q U).choose_spec.1.1).1
  have hfgU := ((exists_unique_native_vector_open_H1_extension g U).choose_spec.1.2
    EgU (exists_unique_native_vector_open_extension g U).choose_spec.1.1).1
  have hfgV := ((exists_unique_native_vector_open_H1_extension g V).choose_spec.1.2
    EgV (exists_unique_native_vector_open_extension g V).choose_spec.1.1).1
  refine (denseRange_vectorH1ToL2 qU).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  have hl := (exists_unique_vectorH1_cutoff_localization q V φ hφ A Bq hA hBq
    ha hbq hsupp).choose_spec.1.2.1 (vectorOpenH1Isometry q U a)
  have hqa : TensorH1ComplToTensorL2 q 1 0 (vectorOpenH1Isometry q U a) =
      Eq (TensorH1ComplToTensorL2 qU 1 0 a) := hfq a
  rw [hqa] at hl
  have he := (native_fixed_local_H1_comparison q g U V hVU φ hφ A Bq hA hBq
    ha hbq hsupp hmU hcU hmV hcV Bg hBg hbgU a).1
  have htV (v : TensorH1Compl qV 1 0) :=
    DFunLike.congr_fun (vectorH1MetricEquiv_toL2 qV gV hmV hcV) v
  have htU (v : TensorH1Compl qU 1 0) :=
    DFunLike.congr_fun (vectorH1MetricEquiv_toL2 qU gU hmU hcU) v
  have hp (v : TensorH1Compl gU 1 0) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 gU (fun x : U => φ x)
      (hφ.comp contMDiff_subtype_val) A Bg hA hBg (fun x => ha x) hbgU) v
  calc
    EgV (HV (RV (vectorL2Mul q φ hφ A hA ha (Eq (TensorH1ComplToTensorL2 qU 1 0 a))))) =
        EgV (HV (TensorH1ComplToTensorL2 qV 1 0 (L (vectorOpenH1Isometry q U a)))) :=
      congrArg (fun v => EgV (HV v)) hl.symm
    _ = EgV (TensorH1ComplToTensorL2 gV 1 0 (TV (L (vectorOpenH1Isometry q U a)))) :=
      congrArg EgV (htV _).symm
    _ = TensorH1ComplToTensorL2 g 1 0
        (vectorOpenH1Isometry g V (TV (L (vectorOpenH1Isometry q U a)))) := (hfgV _).symm
    _ = TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U (P (TU a))) :=
      congrArg (TensorH1ComplToTensorL2 g 1 0) he
    _ = EgU (TensorH1ComplToTensorL2 gU 1 0 (P (TU a))) := hfgU _
    _ = EgU (vectorL2Mul gU (fun x : U => φ x) (hφ.comp contMDiff_subtype_val)
        A hA (fun x => ha x) (HU (TensorH1ComplToTensorL2 qU 1 0 a))) :=
      congrArg EgU ((hp _).trans (congrArg _ (htU a)))

omit [I.Boundaryless] in
private lemma core_mass_order (g : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Aφ A Ai : ℝ) (hAφ : 0 ≤ Aφ) (hA : 0 ≤ A) (hAi : 0 ≤ Ai)
    (haφ : ∀ x, |φ x| ≤ Aφ) (ha : ∀ x, |χ x / k x| ≤ A)
    (hai : ∀ x, |(k x)⁻¹| ≤ Ai)
    (hnear : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (horder : ∀ x, φ x ≤ k x) (u : TensorL2 1 0 g) :
    let hs := hχ.div₀ k.contMDiff (fun x => (hpos x).ne')
    let hi := k.contMDiff.inv₀ (fun x => (hpos x).ne')
    let v := vectorL2Mul g (fun x => χ x / k x) hs A hA ha u
    ⟪vectorL2Mul g φ hφ Aφ hAφ haφ v, v⟫_ℝ ≤
      ⟪vectorL2Mul g (fun x => (k x)⁻¹) hi Ai hAi hai u, u⟫_ℝ := by
  intro hs hi v
  have hn (x : M) : φ x * (χ x / k x) ^ 2 ≤ (k x)⁻¹ := by
    by_cases hx : φ x = 0
    · simp only [hx, zero_mul]
      exact inv_nonneg.mpr (hpos x).le
    have hc : χ x = 1 := (hnear x (subset_tsupport φ hx)).self_of_nhds
    rw [hc, one_div]
    calc
      φ x * (k x)⁻¹ ^ 2 ≤ k x * (k x)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (horder x) (sq_nonneg _)
      _ = (k x)⁻¹ := by field_simp
  change ⟪vectorL2Mul g φ hφ Aφ hAφ haφ
    (vectorL2Mul g (fun x => χ x / k x) hs A hA ha u),
      vectorL2Mul g (fun x => χ x / k x) hs A hA ha u⟫_ℝ ≤ _
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [vectorL2Mul_core]
  let Y := compactTangentMul (fun x => χ x / k x) hs X
  have hleft := vectorL2Mul_pairing_core g φ hφ Aφ hAφ haφ Y Y
  have hright := vectorL2Mul_pairing_core g (fun x => (k x)⁻¹) hi Ai hAi hai X X
  rw [hleft.2, hright.2]
  apply integral_mono hleft.1 hright.1
  intro x
  change φ x * g.inner x ((χ x / k x) • X.val x) ((χ x / k x) • X.val x) ≤ _
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right (hn x) (metric_inner_self_nonneg g x (X.val x))]

/-- The original local quotient has sharp weighted endpoint mass for every L2 input. -/
theorem native_sharp_local_quotient_mass
    (q g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x) (V : TopologicalSpace.Opens M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V : Set M))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Aφ : ℝ) (hAφ : 0 ≤ Aφ) (haφ : ∀ x, |φ x| ≤ Aφ)
    (hnear : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (horder : ∀ x, φ x ≤ k x) :
    nativeSharpLocalQuotientMassContract q g k hpos V χ hχ φ hφ Aφ hAφ haφ := by
  unfold nativeSharpLocalQuotientMassContract
  intro _σV qV gV ψ hs RV A hA ha P U hVU _σU qU gU EU κ hi
    CU CV KU KV hmU hcU hmV hcV Ai hAi hai R HU HV u y
  have hcψ : HasCompactSupport ψ := by
    dsimp only [ψ]
    simp only [div_eq_mul_inv]
    exact hc.mul_right
  have hsp : tsupport ψ ⊆ (V : Set M) := by
    dsimp only [ψ]
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left.trans hsupp
  let EgV := (exists_unique_native_vector_open_extension g V).choose
  let EgU := (exists_unique_native_vector_open_extension g U).choose
  let ψU := fun x : U => ψ (x : M)
  let hψU : ContMDiff I 𝓘(ℝ) ∞ ψU := hs.comp contMDiff_subtype_val
  let z := vectorL2Mul gU ψU hψU A hA (fun x => ha x) (HU u)
  have he : EgV y = EgU z :=
    local_L2_transport q g U V hVU ψ hs hcψ hsp A hA ha hmU hcU hmV hcV u
  let Q := fun a : TensorL2 1 0 g => ⟪vectorL2Mul g φ hφ Aφ hAφ haφ a, a⟫_ℝ
  have hloc : ⟪vectorL2Mul gV (fun x : V => φ x)
      (hφ.comp contMDiff_subtype_val) Aφ hAφ (fun x => haφ x) y, y⟫_ℝ =
      ⟪vectorL2Mul gU (fun x : U => φ x)
        (hφ.comp contMDiff_subtype_val) Aφ hAφ (fun x => haφ x) z, z⟫_ℝ :=
    (weighted_extension g V φ hφ Aφ hAφ haφ y).symm.trans
      ((congrArg Q he).trans (weighted_extension g U φ hφ Aφ hAφ haφ z))
  have hnU : ∀ x ∈ tsupport (fun x : U => φ x),
      ∀ᶠ y : U in 𝓝 x, χ (y : M) = 1 := by
    intro x hx
    have hh := (continuous_subtype_val : Continuous (Subtype.val : U → M)).closure_preimage_subset
      (Function.support φ)
    exact continuous_subtype_val.continuousAt.eventually (hnear x (hh hx))
  have hle := core_mass_order gU κ (fun x => hpos x)
    (fun x : U => χ x) (hχ.comp contMDiff_subtype_val)
    (fun x : U => φ x) (hφ.comp contMDiff_subtype_val) Aφ A Ai hAφ hA hAi
    (fun x => haφ x) (fun x => ha x) hai hnU (fun x => horder x) (HU u)
  have hm := multiplier_metric qU gU hmU (fun x => (κ x)⁻¹) hi Ai hAi hai u
  exact hloc.le.trans (hle.trans_eq (congrArg (fun z => ⟪z, HU u⟫_ℝ) hm.symm))

end DifferentialGeometry.PDE.RicciFlow
end
