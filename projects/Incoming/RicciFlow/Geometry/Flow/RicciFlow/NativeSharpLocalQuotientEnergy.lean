/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedLocalQuotientEnergy
import RicciFlow.Analysis.Sobolev.VectorWeightedGradientExtension
import RicciFlow.Analysis.Sobolev.VectorWeightedCutoffLocality

/-! # Sharp fixed-observation native quotient energy -/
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

/-- The actual localized quotient's weighted energy is bounded by the original row
energy with coefficient one, independently of comparison and reciprocal constants. -/
def nativeSharpLocalQuotientEnergyContract
    (q g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x) (V : TopologicalSpace.Opens M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ (V : Set M))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Aφ : ℝ) (hAφ : 0 ≤ Aφ) (haφ : ∀ x, |φ x| ≤ Aφ) : Prop :=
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
      (hmV : MetricUniformEquivalentOn (univ : Set V) (q.restrictOpen V) (g.restrictOpen V) CV)
      (hcV : VectorConnectionBound (q.restrictOpen V) (g.restrictOpen V) KV),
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
        let H₁ := vectorH1MetricEquiv qU gU hmU hcU
        let Hᵥ := vectorH1MetricEquiv (q.restrictOpen V) (g.restrictOpen V) hmV hcV
        ∀ a : TensorH1Compl qU 1 0,
          let z := H₁ (W a)
          let G := tensorCovGradL2Compl gU 1 0 z
          let Diss := ⟪tensor11L2Mul gU κ κ.contMDiff Ak hAk hak G, G⟫_ℝ
          let Gᵥ := tensorCovGradL2Compl (g.restrictOpen V) 1 0
            (Hᵥ (L (vectorOpenH1Isometry q U a)))
          ⟪tensor11L2Mul (g.restrictOpen V) (fun x : V => φ x)
            (hφ.comp contMDiff_subtype_val) Aφ hAφ (fun x => haφ x) Gᵥ, Gᵥ⟫_ℝ ≤ Diss

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open private restricted_gradient_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFixedLocalQuotientEnergy in
/-- Fixed-open weighted quotient energy is bounded by the original dissipation. -/
theorem native_sharp_local_quotient_energy
    (q g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < k x) (V : TopologicalSpace.Opens M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V : Set M))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Aφ : ℝ) (hAφ : 0 ≤ Aφ) (haφ : ∀ x, |φ x| ≤ Aφ)
    (hnear : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (horder : ∀ x, φ x ≤ k x) :
    nativeSharpLocalQuotientEnergyContract q g k hpos V χ hχ hsupp φ hφ Aφ hAφ haφ := by
  unfold nativeSharpLocalQuotientEnergyContract
  intro _σV ψ hs hsp A B hA hB ha hb L CV KV hmV hcV
    U hVU _σU qU gU κ hi CU KU hmU hcU Ak Ai Bi hAk hAi hBi hak hai hbi W H₁ Hᵥ a
    z G Diss Gᵥ
  let R := vectorL2Mul qU (fun x => (κ x)⁻¹) hi Ai hAi hai
  let H₂ := vectorL2MetricEquiv qU gU hmU
  let v := TensorH1ComplToTensorL2 qU 1 0 a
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
  have hcomp : vectorOpenH1Isometry g V (Hᵥ (L (vectorOpenH1Isometry q U a))) =
      vectorOpenH1Isometry g U (Pψ (H₁ a)) :=
    (native_fixed_local_H1_comparison q g U V hVU ψ hs A B hA hB ha hb hsp
      hmU hcU hmV hcV Bg hBg hbgU a).1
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
  let φU := fun x : U => φ (x : M)
  let hφU : ContMDiff I 𝓘(ℝ) ∞ φU := hφ.comp contMDiff_subtype_val
  have hnearU : ∀ x ∈ tsupport φU, ∀ᶠ y in 𝓝 x, χU y = 1 := by
    intro x hx
    have hh := (continuous_subtype_val : Continuous (Subtype.val : U → M)).closure_preimage_subset
      (Function.support φ)
    exact continuous_subtype_val.continuousAt.eventually (hnear x (hh hx))
  have hle := (vectorH1Mul_weighted_locality gU φU κ χU hφU κ.contMDiff hχU
    Aφ Ak Af Bf hAφ hAk hAf hBf (fun x => haφ x) hak (fun x => haf x) hbfU
    hnearU (fun x => horder x) z).2
  let Q := fun b : TensorH1Compl g 1 0 =>
    ⟪tensor11L2Mul g φ hφ Aφ hAφ haφ (tensorCovGradL2Compl g 1 0 b),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ
  have heV := vector_open_H1_weighted_gradient g V φ hφ Aφ hAφ haφ
    (Hᵥ (L (vectorOpenH1Isometry q U a)))
  have heU := vector_open_H1_weighted_gradient g U φ hφ Aφ hAφ haφ (Pχ z)
  have he : Q (vectorOpenH1Isometry g V (Hᵥ (L (vectorOpenH1Isometry q U a)))) =
      Q (vectorOpenH1Isometry g U (Pχ z)) :=
    congrArg Q (hcomp.trans (congrArg (vectorOpenH1Isometry g U) hproduct))
  exact heV.symm.le.trans ((he.trans heU).le.trans hle)

end DifferentialGeometry.PDE.RicciFlow
end
