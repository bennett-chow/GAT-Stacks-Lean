/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalizedQuotientEnergy
import RicciFlow.Analysis.Sobolev.FixedLocalH1Comparison

/-! # Fixed-observation native quotient energy -/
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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual cutoff/row local reference field is bounded by quotient energy
and dissipation with only observation-metric and weighted-cutoff constants. -/
def nativeFixedLocalQuotientEnergyContract
    (q g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x) (V : TopologicalSpace.Opens M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ (V : Set M)) : Prop :=
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let ψ := fun x => χ x / k x
  let hs := hχ.div₀ k.contMDiff (fun x => (hpos x).ne')
  let hsp : tsupport ψ ⊆ (V : Set M) := by
    dsimp only [ψ]
    simp only [div_eq_mul_inv]
    exact (tsupport_mul_subset_left (f := χ) (g := fun x => (k x)⁻¹)).trans hsupp
  ∀ (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ψ x| ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ B),
    let L := (exists_unique_vectorH1_cutoff_localization q V ψ hs
      A B hA hB ha hb hsp).choose
    ∀ {CV KV : ℝ}
      (_hmV : MetricUniformEquivalentOn (univ : Set V) (q.restrictOpen V) (g.restrictOpen V) CV)
      (_hcV : VectorConnectionBound (q.restrictOpen V) (g.restrictOpen V) KV)
      (C₀ C₁ : NNReal)
      (_hval : ∀ x, χ x ^ 2 ≤ (C₀ : ℝ) * k x)
      (_hgrad : ∀ x, g.inner x (gradFun g χ x) (gradFun g χ x) ≤ (C₁ : ℝ) * k x),
      let Q := Real.sqrt (CV ^ Module.finrank ℝ E) *
        (CV + 2 * (Module.finrank ℝ E : ℝ) * CV ^ 2 * (1 + KV ^ 2))
      ∀ (U : TopologicalSpace.Opens M) (_hVU : V ≤ U),
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let qU := q.restrictOpen U
      let gU := g.restrictOpen U
      let κ : C^∞⟮I, U; ℝ⟯ :=
        ⟨fun x : U => k (x : M), k.contMDiff.comp contMDiff_subtype_val⟩
      let hi := κ.contMDiff.inv₀ (fun x => (hpos x).ne')
      ∀ {CU KU : ℝ}
        (hmU : MetricUniformEquivalentOn (univ : Set U) qU gU CU)
        (hcU : VectorConnectionBound qU gU KU)
        (Ak Ai Bi : ℝ) (hAk : 0 ≤ Ak) (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
        (hak : ∀ x, |κ x| ≤ Ak) (hai : ∀ x, |(κ x)⁻¹| ≤ Ai)
        (hbi : ∀ x, Real.sqrt (qU.inner x (gradFun qU (fun y => (κ y)⁻¹) x)
          (gradFun qU (fun y => (κ y)⁻¹) x)) ≤ Bi),
        let W := vectorH1Mul qU (fun x => (κ x)⁻¹) hi Ai Bi hAi hBi hai hbi
        let R := vectorL2Mul qU (fun x => (κ x)⁻¹) hi Ai hAi hai
        let H₁ := vectorH1MetricEquiv qU gU hmU hcU
        let H₂ := vectorL2MetricEquiv qU gU hmU
        ∀ a : TensorH1Compl qU 1 0,
          let v := TensorH1ComplToTensorL2 qU 1 0 a
          let z := H₁ (W a)
          let G := tensorCovGradL2Compl gU 1 0 z
          let Energy := ⟪H₂ (R v), H₂ v⟫_ℝ
          let Diss := ⟪tensor11L2Mul gU κ κ.contMDiff Ak hAk hak G, G⟫_ℝ
          ‖L (vectorOpenH1Isometry q U a)‖ ^ 2 ≤
            Q * (((C₀ : ℝ) + 2 * (C₁ : ℝ)) * Energy + 2 * (C₀ : ℝ) * Diss)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma restricted_gradient_bound
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (B : ℝ)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ B) :
    ∀ x : U, Real.sqrt ((g.restrictOpen U).inner x
      (gradFun (g.restrictOpen U) (fun y : U => f y) x)
      (gradFun (g.restrictOpen U) (fun y : U => f y) x)) ≤ B := by
  intro x
  have hh := gradFun_restrictOpen g U f x
    (hf.mdifferentiable (by norm_num)).mdifferentiableAt
  rw [mfderiv_subtype_val_apply] at hh
  rw [SmoothRiemannianMetric.restrictOpen_inner, hh]
  exact hb x

set_option maxHeartbeats 600000 in
-- Elaborates both actual carrier metrics, reciprocal multipliers and fixed-local comparison.
/-- Actual quotient energy controls the fixed-local reference H1 norm without
larger-domain metric or reciprocal constants entering the final factor. -/
theorem native_fixed_local_quotient_energy
    (q g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x) (V : TopologicalSpace.Opens M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V : Set M)) :
    nativeFixedLocalQuotientEnergyContract q g k hpos V χ hχ hsupp := by
  unfold nativeFixedLocalQuotientEnergyContract
  intro _σV ψ hs hsp A B hA hB ha hb L CV KV hmV hcV C₀ C₁ hval hgrad Q
    U hVU _σU qU gU κ hi CU KU hmU hcU Ak Ai Bi hAk hAi hBi hak hai hbi W R H₁ H₂ a
    v z G Energy Diss
  have hψc : HasCompactSupport ψ := by
    dsimp only [ψ]
    simp only [div_eq_mul_inv]
    exact hc.mul_right
  obtain ⟨_Ag, Bg, _hAg, hBg, _hag, hbg⟩ :=
    exists_vectorMultiplier_bounds_of_compactSupport g ψ hs hψc
  obtain ⟨Af, Bf, hAf, hBf, haf, hbf⟩ :=
    exists_vectorMultiplier_bounds_of_compactSupport g χ hχ hc
  let χU := fun x : U => χ (x : M)
  let ψU := fun x : U => ψ (x : M)
  let hsU : ContMDiff I 𝓘(ℝ) ∞ ψU := hs.comp contMDiff_subtype_val
  let hχU : ContMDiff I 𝓘(ℝ) ∞ χU := hχ.comp contMDiff_subtype_val
  have hbgU := restricted_gradient_bound g U ψ hs Bg hbg
  have hbfU := restricted_gradient_bound g U χ hχ Bf hbf
  let Pψ := vectorH1Mul gU ψU hsU A Bg hA hBg (fun x => ha x) hbgU
  let Pχ := vectorH1Mul gU χU hχU Af Bf hAf hBf (fun x => haf x) hbfU
  have hcomp : ‖L (vectorOpenH1Isometry q U a)‖ ^ 2 ≤ Q * ‖Pψ (H₁ a)‖ ^ 2 :=
    (native_fixed_local_H1_comparison q g U V hVU ψ hs A B hA hB ha hb hsp
      hmU hcU hmV hcV Bg hBg hbgU a).2.2
  have hmul (b : TensorL2 1 0 qU) :
      vectorL2Mul gU ψU hsU A hA (fun x => ha x) (H₂ b) =
        vectorL2Mul gU χU hχU Af hAf (fun x => haf x) (H₂ (R b)) := by
    refine (denseRange_compactTangentTensorL2 qU).induction_on b
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro X
    change vectorL2Mul gU ψU hsU A hA (fun x => ha x)
      (vectorL2MetricEquiv qU gU hmU (compactTangentTensorEquiv qU X)) =
      vectorL2Mul gU χU hχU Af hAf (fun x => haf x)
        (vectorL2MetricEquiv qU gU hmU
          (vectorL2Mul qU (fun x => (κ x)⁻¹) hi Ai hAi hai (compactTangentTensorEquiv qU X)))
    rw [vectorL2MetricEquiv_tangent, vectorL2Mul_core, vectorL2Mul_core,
      vectorL2MetricEquiv_tangent, vectorL2Mul_core]
    apply congrArg (fun X => (compactTangentTensorEquiv gU X : TensorL2 1 0 gU))
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    change (χ x / κ x) • X.val x = χ x • ((κ x)⁻¹ • X.val x)
    rw [div_eq_mul_inv, mul_smul]
  have htransport (b : TensorH1Compl qU 1 0) :
      TensorH1ComplToTensorL2 gU 1 0 (H₁ b) =
        H₂ (TensorH1ComplToTensorL2 qU 1 0 b) :=
    DFunLike.congr_fun (vectorH1MetricEquiv_toL2 qU gU hmU hcU) b
  have hψforget (b : TensorH1Compl gU 1 0) :
      TensorH1ComplToTensorL2 gU 1 0 (Pψ b) =
        vectorL2Mul gU ψU hsU A hA (fun x => ha x) (TensorH1ComplToTensorL2 gU 1 0 b) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 gU ψU hsU A Bg hA hBg (fun x => ha x) hbgU) b
  have hχforget (b : TensorH1Compl gU 1 0) :
      TensorH1ComplToTensorL2 gU 1 0 (Pχ b) =
        vectorL2Mul gU χU hχU Af hAf (fun x => haf x) (TensorH1ComplToTensorL2 gU 1 0 b) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 gU χU hχU Af Bf hAf hBf (fun x => haf x) hbfU) b
  have hWforget : TensorH1ComplToTensorL2 qU 1 0 (W a) = R v :=
    DFunLike.congr_fun (vectorH1Mul_toL2 qU (fun x => (κ x)⁻¹)
      hi Ai Bi hAi hBi hai hbi) a
  have hproduct : Pψ (H₁ a) = Pχ z := by
    apply vectorH1ToTensorL2_injective gU
    rw [hψforget, htransport, hχforget]
    change _ = vectorL2Mul gU χU hχU Af hAf (fun x => haf x)
      (TensorH1ComplToTensorL2 gU 1 0 (H₁ (W a)))
    rw [htransport, hWforget]
    exact hmul v
  have hvalU : ∀ x : U, χU x ^ 2 ≤ (C₀ : ℝ) * κ x := fun x => hval x
  have hgradU : ∀ x : U, gU.inner x (gradFun gU χU x) (gradFun gU χU x) ≤
      (C₁ : ℝ) * κ x := by
    intro x
    have hh := gradFun_restrictOpen g U χ x
      (hχ.mdifferentiable (by norm_num)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hh
    dsimp only [gU, χU]
    rw [SmoothRiemannianMetric.restrictOpen_inner, hh]
    exact hgrad x
  have htop : tsupport χU ⊆ ((⊤ : TopologicalSpace.Opens U) : Set U) := subset_univ _
  have he := native_localized_quotient_energy qU gU hmU hcU κ (fun x => hpos x)
    Ak Ai Bi hAk hAi hBi hak hai hbi ⊤ χU hχU Af Bf hAf hBf
    (fun x => haf x) hbfU htop C₀ C₁ hvalU hgradU a
  have hn := (exists_unique_vectorH1_cutoff_localization gU ⊤ χU hχU
    Af Bf hAf hBf (fun x => haf x) hbfU htop).choose_spec.1.2.2 z
  have hbound : ‖Pχ z‖ ^ 2 ≤ ((C₀ : ℝ) + 2 * (C₁ : ℝ)) * Energy +
      2 * (C₀ : ℝ) * Diss := by
    have hbnd := he.2
    change ‖(exists_unique_vectorH1_cutoff_localization gU ⊤ χU hχU
      Af Bf hAf hBf (fun x => haf x) hbfU htop).choose z‖ ^ 2 ≤ _ at hbnd
    rw [hn] at hbnd
    exact hbnd
  have hCV : 0 ≤ CV := zero_le_one.trans hmV.1
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  rw [hproduct] at hcomp
  exact hcomp.trans (mul_le_mul_of_nonneg_left hbound hQ)

end DifferentialGeometry.PDE.RicciFlow
end
